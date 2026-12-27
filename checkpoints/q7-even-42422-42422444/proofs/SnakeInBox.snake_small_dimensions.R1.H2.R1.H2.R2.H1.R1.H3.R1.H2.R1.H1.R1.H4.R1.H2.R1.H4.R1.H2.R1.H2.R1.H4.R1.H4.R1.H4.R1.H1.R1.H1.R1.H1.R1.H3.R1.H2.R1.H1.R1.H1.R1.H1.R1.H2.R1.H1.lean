import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s34555 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15436177510) (lf 8191327237512327004198) (lf 57349)) (node (lf 94569074278532) (lf 105560230330408) (lf 94569074278532) (lf 94569074278532)) (node (lf 6376005711) (lf 12885770304) (lf 6376005711) (lf 6376005711)) (node (lf 1117028512710705334) (lf 16442523718) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1138699) (lf 1026926274868150296) (lf 1138699) (lf 1138699)) (node (lf 1062946280693858444) (lf 7822284272944942678060) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1108004270019068054) (lf 15435874394) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3227941) (lf 8781388844198808289288) (lf 3227941) (lf 3227941))) (node (node (lf 10403111059) (lf 8264916049926136627228) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 1035944469373550644) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504023779) (lf 1130514566540247052) (lf 15504023779) (lf 15504023779)) (node (lf 3440987) (lf 747674508655378444) (lf 3440987) (lf 3440987))) (node (node (lf 1946329101) (lf 8855446047466539712540) (lf 1946329101) (lf 1946329101)) (node (lf 125907840311491) (lf 126456051843126) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129856897071) (lf 1130534359360454692) (lf 62129856897071) (lf 62129856897071)) (node (lf 126450682626059) (lf 999900282413105174) (lf 126450682626059) (lf 126450682626059)))) (node (node (node (lf 1335429) (lf 85769020735512) (lf 8191327243009885143088) (lf 1335429)) (node (lf 1035927981061849222) (lf 117653784674344) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12396716473473078771728) (lf 13691076684) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 137455329968348) (lf 5460866824533992112136) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 81000834017453136398098442) (lf 1035944469373550616) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 62125695639569) (lf 8855464070661142249516) (lf 62125695639569) (lf 62125695639569)) (node (lf 123709622509781) (lf 126459138850916) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211569) (lf 7010555456314998652936) (lf 3211569) (lf 3211569))) (node (node (lf 116558702747794) (lf 1080949679992504348) (lf 116558702747794) (lf 116558702747794)) (node (lf 532539) (lf 1080987063388209204) (lf 532539) (lf 532539)) (node (lf 1099004218327990436) (lf 137998642053140) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3359079) (lf 6125057704176870785044) (lf 3359079) (lf 3359079))) (node (node (lf 1302683) (lf 94561892663336) (lf 1302683) (lf 1302683)) (node (lf 12027736546106338197510) (lf 963886874261880890) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129856716849) (lf 1130511270018580522) (lf 62129856716849) (lf 62129856716849)) (node (lf 117653515960331) (lf 8191210137324945391642) (lf 117653515960331) (lf 117653515960331)))) (node (node (node (lf 2483101701) (lf 963864884028997656) (lf 972888582535184458) (lf 2483101701)) (node (lf 58827026571307) (lf 1117019159478976552) (lf 58827026571307) (lf 58827026571307)) (node (lf 48933972254741) (lf 123159530176596) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293449) (lf 7969660047360073564168) (lf 3293449) (lf 3293449))) (node (node (lf 81605370723245044590002182) (lf 1080987063388209176) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691421747) (lf 105557411708980) (lf 3691421747) (lf 3691421747)) (node (lf 15101304989) (lf 1103472077786349576) (lf 15101304989) (lf 15101304989)) (node (lf 3195205) (lf 8191264170624869285896) (lf 3195205) (lf 3195205))) (node (node (lf 118209782210711) (lf 954848888547131420) (lf 118209782210711) (lf 118209782210711)) (node (lf 11732412989545260630046) (lf 100061598400566) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 135255434215590) (lf 1130525562327777302) (lf 135255434215590) (lf 135255434215590)) (node (lf 3252619) (lf 792714905257377812) (lf 3252619) (lf 3252619))) (node (node (lf 15101075601) (lf 6040223784) (lf 15101075601) (lf 15101075601)) (node (lf 58829979639883) (lf 131948912394298) (lf 58829979639883) (lf 58829979639883)) (node (lf 1666396739890462770) (lf 1130525564072607792) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 116557561364538) (lf 7969786163542802956324) (lf 116557561364538) (lf 116557561364538)))) (node (node (node (lf 13221798021) (lf 7113965592) (lf 118754235842640) (lf 13221798021)) (node (lf 3020251173) (lf 1080958476085526572) (lf 3020251173) (lf 3020251173)) (node (lf 1761367) (lf 1008923971389489238) (lf 1761367) (lf 1761367)) (node (lf 3227925) (lf 6272586614173472079880) (lf 3227925) (lf 3227925))) (node (node (lf 5435957257) (lf 963856087935942684) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503578646) (lf 1035933474257109044) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123160269275294) (lf 137997836943368) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211601) (lf 7453151215494289850380) (lf 3211601) (lf 3211601))) (node (node (lf 50031738724379) (lf 8412670146501176623132) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 112162400469046) (lf 5033730115) (lf 5033730115)) (node (lf 61030076801067) (lf 1130534358689366042) (lf 61030076801067) (lf 61030076801067)) (node (lf 9328607256) (lf 8191048005539336503318) (lf 9328607256) (lf 9328607256))) (node (node (lf 12013854883) (lf 116553870164008) (lf 12013854883) (lf 12013854883)) (node (lf 1495239061920104516) (lf 117660629778496) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 9224480056518695862450) (lf 16845832296) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 112159514902604) (lf 7969786164642314584102) (lf 112159514902604) (lf 112159514902604))))) (node (node (node (node (lf 548869) (lf 16107044871) (lf 792726998274670634) (lf 548869)) (node (lf 1368103) (lf 112156226453544) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 954875278302806092) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161176) (lf 1130525565817438282) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 614411) (lf 12885426200) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 8855301941074556616748) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348821) (lf 16643981402) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227943) (lf 747672309632122888) (lf 3227943) (lf 3227943))) (node (node (lf 7748434236364146507923) (lf 94568469331996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 14227767348) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504007331) (lf 134699570495500) (lf 15504007331) (lf 15504007331)) (node (lf 3277151) (lf 7969786150348663422988) (lf 3277151) (lf 3277151))) (node (node (lf 86322065875085) (lf 9150611967044938924060) (lf 86322065875085) (lf 86322065875085)) (node (lf 13758931077) (lf 105559156588602) (lf 13758931077) (lf 13758931077)) (node (lf 13503521126143666798638) (lf 138001058676774) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 136348770959400) (lf 8191210135125922136086) (lf 136348770959400) (lf 136348770959400)))) (node (node (node (lf 1335431) (lf 94560953106456) (lf 999903583229689918) (lf 1335431)) (node (lf 22542605918217) (lf 136347495645224) (lf 22542605918217) (lf 22542605918217)) (node (lf 5704933395) (lf 963886874530332756) (lf 5704933395) (lf 5704933395)) (node (lf 3227907) (lf 6272523563778688778248) (lf 3227907) (lf 3227907))) (node (node (lf 112711552966797) (lf 14227767320) (lf 112711552966797) (lf 112711552966797)) (node (lf 91882494649641645491159056) (lf 11543593004) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 16711885015) (lf 136354743648356) (lf 16711885015) (lf 16711885015)) (node (lf 3473717) (lf 792708308187611144) (lf 3473717) (lf 3473717))) (node (node (lf 1237015) (lf 7527091322972686172188) (lf 1237015) (lf 1237015)) (node (lf 532533) (lf 15301640244) (lf 532533) (lf 532533)) (node (lf 61029942616135) (lf 1130493676490096662) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342697) (lf 738671707447132180) (lf 3342697) (lf 3342697))) (node (node (lf 10671579287) (lf 1008900880973791272) (lf 10671579287) (lf 10671579287)) (node (lf 14564237449) (lf 117653784674362) (lf 14564237449) (lf 14564237449)) (node (lf 1657386792259289136) (lf 1130525563669954602) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 125353654517812) (lf 7010510435711887654948) (lf 125353654517812) (lf 125353654517812)))) (node (node (node (lf 4630618117) (lf 1116987273641295896) (lf 130854232637520) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 1117024657037197352) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1531272257522401300) (lf 8855473099850629562452) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3244301) (lf 6124994647185017716744) (lf 3244301) (lf 3244301))) (node (node (lf 1695889) (lf 1080990361923141656) (lf 1695889) (lf 1695889)) (node (lf 3691405331) (lf 123151745237044) (lf 3691405331) (lf 3691405331)) (node (lf 1008927826794610844) (lf 1103478674856214536) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3211591) (lf 8781650052977196253192) (lf 3211591) (lf 3211591))) (node (node (lf 963870386419851398) (lf 7822284264148849655836) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12886466718) (lf 12214288438) (lf 12886466718) (lf 12886466718)) (node (lf 66527500755045) (lf 1130494776270176282) (lf 66527500755045) (lf 66527500755045)) (node (lf 3449251) (lf 999900282278887444) (lf 3449251) (lf 3449251))) (node (node (lf 1008911880251736208) (lf 131948911951912) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 99740291233317385855918090) (lf 7822338327135587500096) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007251) (lf 134702926594110) (lf 2007251) (lf 2007251)) (node (lf 125353654517818) (lf 101166076461092) (lf 125353654517818) (lf 125353654517818)))) (node (node (node (lf 581639) (lf 864791188308672536) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 7822239236948668891180) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641470535) (lf 8486529212276024311894) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227927) (lf 693629114774667272) (lf 3227927) (lf 3227927))) (node (node (lf 11879456909) (lf 85769020833820) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091751) (lf 12885426228) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690018385) (lf 1130485979237498892) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391829) (lf 666609717644263436) (lf 3391829) (lf 3391829))) (node (node (lf 85231410240267290920763402) (lf 9150539909450900865052) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161584323) (lf 116560447045686) (lf 14161584323) (lf 14161584323)) (node (lf 1630363545429098538) (lf 1130500274499485732) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 954848892238331932) (lf 7969732112650693017622) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 8338730055520019054755) (lf 126450682773544) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130305886871693) (lf 1080969471202115648) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121147495) (lf 1130514569895690302) (lf 8121147495) (lf 8121147495)) (node (lf 131950724382810) (lf 101166210400294) (lf 131950724382810) (lf 131950724382810))))) (node (node (node (node (lf 286731) (lf 85765396856856) (lf 1071957877793341482) (lf 286731)) (node (lf 56628540203047) (lf 963886874261880872) (lf 56628540203047) (lf 56628540203047)) (node (lf 14966972619) (lf 117661435084876) (lf 14966972619) (lf 14966972619)) (node (lf 136905708437688) (lf 16442523728) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1663115) (lf 1026932871938015256) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 7896161321232462676012) (lf 4228243495) (lf 4228243495)) (node (lf 53332287348761) (lf 126458870415456) (lf 53332287348761) (lf 53332287348761)) (node (lf 3408169) (lf 8781397851398063046664) (lf 3408169) (lf 3408169))) (node (node (lf 46732801155093) (lf 918820090991247388) (lf 46732801155093) (lf 46732801155093)) (node (lf 16644513974) (lf 1035945568885194804) (lf 16644513974) (lf 16644513974)) (node (lf 57731139018789) (lf 1130494775867523092) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440993) (lf 909828289194442764) (lf 3440993) (lf 3440993))) (node (node (lf 990878240020267148) (lf 126454307012636) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377247941) (lf 1080969471201902650) (lf 125908377247941) (lf 125908377247941)) (node (lf 16108085478) (lf 137999850012710) (lf 16108085478) (lf 16108085478)) (node (lf 94567328596012) (lf 8781650060673777647638) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 1597579) (lf 117653515862040) (lf 107764488208452) (lf 1597579)) (node (lf 57727112241161) (lf 123152416636968) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430150867) (lf 9150548947436481200212) (lf 14430150867) (lf 14430150867)) (node (lf 3350935) (lf 7453115184498247565320) (lf 3350935) (lf 3350935))) (node (node (lf 7527046286980976582794) (lf 1035945568885194776) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 132503030833297) (lf 918834384642424884) (lf 132503030833297) (lf 132503030833297)) (node (lf 1117015867454570708) (lf 136354877866086) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3522871) (lf 101164197412872) (lf 3522871) (lf 3522871))) (node (node (lf 47832447000599) (lf 8264961085922410414108) (lf 47832447000599) (lf 47832447000599)) (node (lf 434205) (lf 131948912394292) (lf 434205) (lf 434205)) (node (lf 61029808136231) (lf 134702523662358) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162479) (lf 6494001592850987663380) (lf 3162479) (lf 3162479))) (node (node (lf 14966579351) (lf 1116987273641295912) (lf 14966579351) (lf 14966579351)) (node (lf 14497120392) (lf 7114276922) (lf 14497120392) (lf 14497120392)) (node (lf 132507124990128) (lf 134702523875376) (lf 132507124990128) (lf 132507124990128)) (node (lf 1105972) (lf 6494019616045590200356) (lf 1105972) (lf 1105972)))) (node (node (node (lf 10000343173) (lf 105557411659800) (lf 122058139566174) (lf 10000343173)) (node (lf 94569476931722) (lf 94561892728876) (lf 94569476931722) (lf 94569476931722)) (node (lf 121510599237781) (lf 9150666041026793046100) (lf 121510599237781) (lf 121510599237781)) (node (lf 3162383) (lf 7010438362724686807048) (lf 3162383) (lf 3162383))) (node (node (lf 1695879) (lf 16107044888) (lf 1695879) (lf 1695879)) (node (lf 3557187621) (lf 136347495383092) (lf 3557187621) (lf 3557187621)) (node (lf 12913153249393756520526) (lf 1130507969201946632) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3342663) (lf 6051198665889813790732) (lf 3342663) (lf 3342663))) (node (node (lf 48929945346057) (lf 8486367050803601473564) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362592305) (lf 8412580088802280210486) (lf 4362592305) (lf 4362592305)) (node (lf 66527500754985) (lf 138001058578458) (lf 66527500754985) (lf 66527500754985)) (node (lf 3187075) (lf 81370840432660) (lf 3187075) (lf 3187075))) (node (node (lf 2617548835) (lf 918834384642424872) (lf 2617548835) (lf 2617548835)) (node (lf 113263389532298) (lf 8486457142587358347328) (lf 113263389532298) (lf 113263389532298)) (node (lf 2023635) (lf 16845832262) (lf 2023635) (lf 2023635)) (node (lf 131950724382778) (lf 8191327236412815376420) (lf 131950724382778) (lf 131950724382778)))) (node (node (node (lf 1122313) (lf 1008906378532012056) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 954857684640153644) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511432038939215151126) (lf 14362165334) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3490073) (lf 6493992579054663139336) (lf 3490073) (lf 3490073))) (node (node (lf 1204243) (lf 774704901304713244) (lf 1204243) (lf 1204243)) (node (lf 135802102669463) (lf 1035940071326974004) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101321433) (lf 1130494775330652172) (lf 15101321433) (lf 15101321433)) (node (lf 3539285) (lf 6493929530858903093260) (lf 3539285) (lf 3539285))) (node (node (lf 87421711769747) (lf 8486466129995403804700) (lf 87421711769747) (lf 87421711769747)) (node (lf 1613893) (lf 117659958689846) (lf 1613893) (lf 1613893)) (node (lf 16175177933) (lf 1103489671851704356) (lf 16175177933) (lf 16175177933)) (node (lf 100064886702120) (lf 747680008495218710) (lf 100064886702120) (lf 100064886702120))) (node (node (lf 55528357437477) (lf 475176) (lf 55528357437477) (lf 55528357437477)) (node (lf 990904631520952460) (lf 1008911876761583680) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7986798647) (lf 1130534361105285182) (lf 7986798647) (lf 7986798647)) (node (lf 1035951068926492768) (lf 999900283486847014) (lf 1035951068926492768) (lf 1035951068926492768))))) (node (node (node (node (lf 548899) (lf 963856087935844376) (lf 972878686393663536) (lf 548899)) (node (lf 88859811120685952352403462) (lf 116555346772008) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62128917192781) (lf 8486511192379956658252) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056413) (lf 138003608305758) (lf 2056413) (lf 2056413))) (node (node (lf 42334217805837) (lf 963886874261880856) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189365801) (lf 8265105209906579554348) (lf 26941189365801) (lf 26941189365801)) (node (lf 66526426865689) (lf 136354475212896) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244331) (lf 7453250292487068925960) (lf 3244331) (lf 3244331))) (node (node (lf 117108525670547) (lf 1008892084880834588) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228341787) (lf 136347495645236) (lf 4228341787) (lf 4228341787)) (node (lf 1603338648727093284) (lf 138001058529300) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3391845) (lf 6051207677487115059220) (lf 3391845) (lf 3391845))) (node (node (lf 6375596059) (lf 131951865233436) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172895966150788) (lf 112156226453562) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040902862) (lf 1130500274902138922) (lf 16040902862) (lf 16040902862)) (node (lf 9328607284) (lf 828753601236353050) (lf 9328607284) (lf 9328607284)))) (node (node (node (lf 7158066364012550996100) (lf 131948911853592) (lf 122058139484230) (lf 7158066364012550996100)) (node (lf 57727649128457) (lf 1117018059967332392) (lf 57727649128457) (lf 57727649128457)) (node (lf 14430134419) (lf 8486511196778003169364) (lf 14430134419) (lf 14430134419)) (node (lf 3178761) (lf 6493920521460625080328) (lf 3178761) (lf 3178761))) (node (node (lf 253959) (lf 14362001432) (lf 253959) (lf 253959)) (node (lf 131953275011216) (lf 1026920777309929524) (lf 131953275011216) (lf 131953275011216)) (node (lf 1558297154224275482) (lf 1130480481410842632) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309887) (lf 8191210127429340741640) (lf 3309887) (lf 3309887))) (node (node (lf 84023517546408279781031942) (lf 8855256896282189807644) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638576148527) (lf 16643981364) (lf 34638576148527) (lf 34638576148527)) (node (lf 131407143526567) (lf 137998776188950) (lf 131407143526567) (lf 131407143526567)) (node (lf 3482023) (lf 747678908983590932) (lf 3482023) (lf 3482023))) (node (node (lf 15101075615) (lf 105557411659816) (lf 15101075615) (lf 15101075615)) (node (lf 58829174317131) (lf 15301640250) (lf 58829174317131) (lf 58829174317131)) (node (lf 974931) (lf 138000521019440) (lf 974931) (lf 974931)) (node (lf 1035927979182309430) (lf 828759099465662500) (lf 1035927979182309430) (lf 1035927979182309430)))) (node (node (node (lf 11074117765) (lf 6040223768) (lf 111057654333510) (lf 11074117765)) (node (lf 1417261) (lf 963864884029063212) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834406036) (lf 1080981565830021206) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293455) (lf 7969669054559328321544) (lf 3293455) (lf 3293455))) (node (node (lf 1140957193) (lf 819740897712603164) (lf 1140957193) (lf 1140957193)) (node (lf 34638307680295) (lf 963875879145439284) (lf 34638307680295) (lf 34638307680295)) (node (lf 123710025162911) (lf 134699301863432) (lf 123710025162911) (lf 123710025162911)) (node (lf 3293515) (lf 828743704692031500) (lf 3293515) (lf 3293515))) (node (node (lf 1261056275853246472) (lf 112160655638556) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12953526449) (lf 8265060179407863906358) (lf 12953526449) (lf 12953526449)) (node (lf 66528037642281) (lf 1130514567479771162) (lf 66528037642281) (lf 66528037642281)) (node (lf 9328607239) (lf 8781650059574266019860) (lf 9328607239) (lf 9328607239))) (node (node (lf 11476967587) (lf 1080963973643681832) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921925) (lf 8412679173491640680512) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056371) (lf 134704671424600) (lf 2056371) (lf 2056371)) (node (lf 1138746) (lf 765703200816054310) (lf 1138746) (lf 1138746)))) (node (node (node (lf 9740061023700435124228) (lf 6040272920) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 792728653582860428) (lf 94565114003500) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122609976631447) (lf 123152416637018) (lf 122609976631447) (lf 122609976631447)) (node (lf 3244315) (lf 7453223270889304653832) (lf 3244315) (lf 3244315))) (node (node (lf 10134659219) (lf 7527046286976412385308) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 963886874261880884) (lf 105015642742935) (lf 105015642742935)) (node (lf 6913040483) (lf 138001058463756) (lf 6913040483) (lf 6913040483)) (node (lf 3277145) (lf 828752500785184780) (lf 3277145) (lf 3277145))) (node (node (lf 86871821664394) (lf 85769021243420) (lf 86871821664394) (lf 86871821664394)) (node (lf 11953868503918561476612) (lf 123157516910646) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15906480301) (lf 137999715794980) (lf 15906480301) (lf 15906480301)) (node (lf 105557411561483) (lf 7969786155846221561878) (lf 105557411561483) (lf 105557411561483))) (node (node (lf 88253503491431971867082756) (lf 105559156588584) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1062970472097415308) (lf 125357211287616) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16712130743) (lf 138002265882694) (lf 16712130743) (lf 16712130743)) (node (lf 126453166194790) (lf 91264834388006) (lf 126453166194790) (lf 126453166194790)))))) (node (node (node (node (node (lf 90117) (lf 136348770959466) (lf 972868785957175334) (lf 90117)) (node (lf 125355869642914) (lf 1080969471201902632) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449747535) (lf 8265096220299510841420) (lf 7449747535) (lf 7449747535)) (node (lf 2039929) (lf 138004682096710) (lf 2039929) (lf 2039929))) (node (node (lf 106507) (lf 1035933474257109016) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 7896071249239915102252) (lf 3288719403) (lf 3288719403)) (node (lf 1108007568621101206) (lf 131948912394330) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3309861) (lf 6272640657369000624136) (lf 3309861) (lf 3309861))) (node (node (lf 12013723795) (lf 8412490002516081475612) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 116555346772020) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15369789635) (lf 134699570298892) (lf 15369789635) (lf 15369789635)) (node (lf 3473755) (lf 7453250294686092181516) (lf 3473755) (lf 3473755))) (node (node (lf 10537361557) (lf 123155772080156) (lf 10537361557) (lf 10537361557)) (node (lf 125908377182403) (lf 12214681654) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076833871) (lf 1130496976098770982) (lf 61030076833871) (lf 61030076833871)) (node (lf 126453166161960) (lf 101165136936982) (lf 126453166161960) (lf 126453166161960)))) (node (node (node (lf 1597573) (lf 1080949679992307736) (lf 972874283515314224) (lf 1597573)) (node (lf 126456052375686) (lf 1008923970718318632) (lf 126456052375686) (lf 126456052375686)) (node (lf 1728595) (lf 9150666036628746534988) (lf 1728595) (lf 1728595)) (node (lf 3162371) (lf 5534653800828964536328) (lf 3162371) (lf 3162371))) (node (node (lf 95118293082253) (lf 116555346771992) (lf 95118293082253) (lf 95118293082253)) (node (lf 91880723694654925561987088) (lf 9150611975841031946284) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14564384981) (lf 15301689444) (lf 14564384981) (lf 14564384981)) (node (lf 3244337) (lf 792708305905909768) (lf 3244337) (lf 3244337))) (node (node (lf 116558232961156) (lf 1116978477548339228) (lf 116558232961156) (lf 116558232961156)) (node (lf 483381) (lf 15033172020) (lf 483381) (lf 483381)) (node (lf 9003074083391570215076) (lf 1130525562193559572) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408231) (lf 6493992585651732906004) (lf 3408231) (lf 3408231))) (node (node (lf 1302679) (lf 864785690750451752) (lf 1302679) (lf 1302679)) (node (lf 12027736550504384708614) (lf 116555346772026) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129454063665) (lf 138000118366250) (lf 62129454063665) (lf 62129454063665)) (node (lf 117657073008692) (lf 6272640672762163413028) (lf 117657073008692) (lf 117657073008692)))) (node (node (node (lf 4630585349) (lf 1008900880973791256) (lf 111063023288394) (lf 4630585349)) (node (lf 58827831877675) (lf 15435874344) (lf 58827831877675) (lf 58827831877675)) (node (lf 1531272257522516036) (lf 9150611997831264501844) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3326217) (lf 8191020976244990836744) (lf 3326217) (lf 3326217))) (node (node (lf 1187979) (lf 1117015860944044056) (lf 1187979) (lf 1187979)) (node (lf 3557187619) (lf 112155286782004) (lf 3557187619) (lf 3557187619)) (node (lf 14832804045) (lf 1130493675550572552) (lf 14832804045) (lf 14832804045)) (node (lf 3227973) (lf 74773770665992) (lf 3227973) (lf 3227973))) (node (node (lf 819742003734659206) (lf 85769020981276) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691372703) (lf 1026920777309962294) (lf 106115691372703) (lf 106115691372703)) (node (lf 135255904018598) (lf 137998776467478) (lf 135255904018598) (lf 135255904018598)) (node (lf 3375481) (lf 882806691967041556) (lf 3375481) (lf 3375481))) (node (node (lf 105563720745104) (lf 123151745187880) (lf 105563720745104) (lf 105563720745104)) (node (lf 58829979607107) (lf 868410) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023669) (lf 134701986414640) (lf 2023669) (lf 2023669)) (node (lf 117657073008698) (lf 792723701350400036) (lf 117657073008698) (lf 117657073008698)))) (node (node (node (lf 73735) (lf 131948911951896) (lf 1071975465952673872) (lf 73735)) (node (lf 24741897609229) (lf 1116987273641361452) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232775721031) (lf 8855446079352376918102) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326229) (lf 7010456377123196321800) (lf 3326229) (lf 3326229))) (node (node (lf 5436219409) (lf 1008892084880736284) (lf 5436219409) (lf 5436219409)) (node (lf 11437512780695877238806) (lf 105560230330420) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008928926440472734) (lf 1130534357481406472) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244369) (lf 666609716033650700) (lf 3244369) (lf 3244369))) (node (node (lf 50029859659795) (lf 8486457122796149047324) (lf 50029859659795) (lf 50029859659795)) (node (lf 5033746499) (lf 7896161326730020814902) (lf 5033746499) (lf 5033746499)) (node (lf 61030076604459) (lf 1130494776941264932) (lf 61030076604459) (lf 61030076604459)) (node (lf 116557561364504) (lf 6272631657866327261206) (lf 116557561364504) (lf 116557561364504))) (node (node (lf 15235080355) (lf 117653516009512) (lf 15235080355) (lf 15235080355)) (node (lf 1495237412451287052) (lf 1026926274868363328) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2040053) (lf 138004682702958) (lf 2040053) (lf 2040053)) (node (lf 1035940073810214988) (lf 792724800862027814) (lf 1035940073810214988) (lf 1035940073810214988))))) (node (node (node (node (lf 155655) (lf 16107266160) (lf 7969786166841337839658) (lf 155655)) (node (lf 30239321546787) (lf 1035940071326973992) (lf 30239321546787) (lf 30239321546787)) (node (lf 6375989319) (lf 8855392030659290234956) (lf 6375989319) (lf 6375989319)) (node (lf 206716307046488) (lf 134703731245130) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1155211) (lf 954875276826345496) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 105564659515436) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882133) (lf 8855464099248444571744) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260711) (lf 7453232278088559411208) (lf 3260711) (lf 3260711))) (node (node (lf 1220629) (lf 819740897712701468) (lf 1220629) (lf 1220629)) (node (lf 12886417590) (lf 117653784674356) (lf 12886417590) (lf 12886417590)) (node (lf 1035953273856082082) (lf 1130534357749841932) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3318163) (lf 792710507210866700) (lf 3318163) (lf 3318163))) (node (node (lf 10537312397) (lf 125354795368476) (lf 10537312397) (lf 10537312397)) (node (lf 15369674949) (lf 1008911876090232890) (lf 15369674949) (lf 15369674949)) (node (lf 13503521126143398363182) (lf 1130507971215212582) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 1138728) (lf 82470352060438) (lf 1138728) (lf 1138728)))) (node (node (node (lf 1597575) (lf 3489988632) (lf 104465953521726) (lf 1597575)) (node (lf 57727112241189) (lf 737320) (lf 57727112241189) (lf 57727112241189)) (node (lf 6107619411) (lf 8265105231896812109908) (lf 6107619411) (lf 6107619411)) (node (lf 3252619) (lf 6493884492663606050824) (lf 3252619) (lf 3252619))) (node (node (lf 6346382602072256233604) (lf 117653784674328) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91882494649641645356941328) (lf 131952938975276) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 15101272277) (lf 1080990361923174502) (lf 15101272277) (lf 15101272277)) (node (lf 3506485) (lf 101164197134344) (lf 3506485) (lf 3506485))) (node (node (lf 30238247673875) (lf 7822239228152575868956) (lf 30238247673875) (lf 30238247673875)) (node (lf 532525) (lf 126450951569460) (lf 532525) (lf 532525)) (node (lf 61029942616103) (lf 1130494776001740822) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391851) (lf 7969732111551181389844) (lf 3391851) (lf 3391851))) (node (node (lf 12819095707) (lf 1026915279751708712) (lf 12819095707) (lf 12819095707)) (node (lf 1769668) (lf 14362001466) (lf 1769668) (lf 1769668)) (node (lf 132507192107185) (lf 134701583761450) (lf 132507192107185) (lf 132507192107185)) (node (lf 9329000500) (lf 7969741127546529169444) (lf 9329000500) (lf 9329000500)))) (node (node (node (lf 4630683653) (lf 11543085080) (lf 999917876880851032) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 16107044904) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311307530437) (lf 126458065109076) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260685) (lf 6272568599774962565128) (lf 3260685) (lf 3260685))) (node (node (lf 1302667) (lf 15435874328) (lf 1302667) (lf 1302667)) (node (lf 12282388643) (lf 126450682773556) (lf 12282388643) (lf 12282388643)) (node (lf 1826911) (lf 1130500272620437512) (lf 1826911) (lf 1826911)) (node (lf 3227975) (lf 1071931485487693832) (lf 3227975) (lf 3227975))) (node (node (lf 7896026205551422750854) (lf 7896071240443822080028) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105565935550622) (lf 7822284278442500816950) (lf 105565935550622) (lf 105565935550622)) (node (lf 57731273498665) (lf 1130496975293464602) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473785) (lf 101165002719252) (lf 3473785) (lf 3473785))) (node (node (lf 123158188507280) (lf 136347495333928) (lf 123158188507280) (lf 123158188507280)) (node (lf 99740291233317385788735498) (lf 112163071557696) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007219) (lf 138001461477438) (lf 2007219) (lf 2007219)) (node (lf 126452897726522) (lf 7969849213937586257956) (lf 126452897726522) (lf 126452897726522)))) (node (node (node (lf 1122439) (lf 918834384642424856) (lf 1122439) (lf 1122439)) (node (lf 130304007577771) (lf 8412535047308448284716) (lf 130304007577771) (lf 130304007577771)) (node (lf 65427317907527) (lf 8855464093750886432854) (lf 65427317907527) (lf 65427317907527)) (node (lf 3277079) (lf 8191047997842755108872) (lf 3277079) (lf 3277079))) (node (node (lf 1187977) (lf 1080949679992406044) (lf 1187977) (lf 1187977)) (node (lf 105015777091735) (lf 963882476215304244) (lf 105015777091735) (lf 105015777091735)) (node (lf 1585320401457315920) (lf 1130488178260787212) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424597) (lf 8781316788803793485836) (lf 3424597) (lf 3424597))) (node (node (lf 85232590831888008332066826) (lf 116558702215196) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235326147) (lf 963870381855916086) (lf 15235326147) (lf 15235326147)) (node (lf 1630363545428901930) (lf 134702523777060) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 94567328481320) (lf 738672809240461334) (lf 94567328481320) (lf 94567328481320))) (node (node (lf 1351717) (lf 7114014760) (lf 1351717) (lf 1351717)) (node (lf 121509793800333) (lf 12885639232) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147479) (lf 138001460625470) (lf 8121147479) (lf 8121147479)) (node (lf 136348770959450) (lf 909828290939273254) (lf 136348770959450) (lf 136348770959450))))) (node (node (node (node (lf 548875) (lf 819740897712504856) (lf 1071950177185087530) (lf 548875)) (node (lf 88858040197222780681601030) (lf 1008922871206674472) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040714443) (lf 1035940071327088716) (lf 16040714443) (lf 16040714443)) (node (lf 1121531563521802424) (lf 16845176912) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1155085) (lf 1080976068271767576) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 8265096202707324796972) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882073) (lf 15033253984) (lf 66526426882073) (lf 66526426882073)) (node (lf 3522857) (lf 6494019600652427411464) (lf 3522857) (lf 3522857))) (node (node (lf 46732801187861) (lf 954848888547082268) (lf 46732801187861) (lf 46732801187861)) (node (lf 136352328261814) (lf 1080981565829988404) (lf 136352328261814) (lf 136352328261814)) (node (lf 1603338648727339076) (lf 1130496974890811412) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3490145) (lf 101164465651724) (lf 3490145) (lf 3490145))) (node (node (lf 1302559) (lf 1080949679992946716) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 1116998268757737530) (lf 117111747289221) (lf 117111747289221)) (node (lf 131957436235982) (lf 1130525563401519142) (lf 131957436235982) (lf 131957436235982)) (node (lf 1116987274916986924) (lf 6272631660065350516762) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 1335443) (lf 6040125464) (lf 999906881764573252) (lf 1335443)) (node (lf 26940786647049) (lf 15033172008) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295916739) (lf 117661971955796) (lf 14295916739) (lf 14295916739)) (node (lf 3482023) (lf 8190984947447971807240) (lf 3482023) (lf 3482023))) (node (node (lf 7527046286980775231620) (lf 117654858416152) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132504104607889) (lf 954863182198259764) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232909840411) (lf 16643981418) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211583) (lf 1071957875511640072) (lf 3211583) (lf 3211583))) (node (node (lf 84022336846697872777953286) (lf 8412535038512355262492) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 368669) (lf 868404) (lf 368669) (lf 368669)) (node (lf 108203214782563847118798918) (lf 138001058545686) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3285391) (lf 828753600833699860) (lf 3285391) (lf 3285391))) (node (node (lf 14966841503) (lf 11543085096) (lf 14966841503) (lf 14966841503)) (node (lf 1769608) (lf 131948912263226) (lf 1769608) (lf 1769608)) (node (lf 16175186096) (lf 138001058758704) (lf 16175186096) (lf 16175186096)) (node (lf 425995) (lf 7010528450110397169700) (lf 425995) (lf 425995)))) (node (node (node (lf 11074084997) (lf 112155286732824) (lf 1071978769453793374) (lf 11074084997)) (node (lf 11544125578) (lf 864785690750517292) (lf 11544125578) (lf 11544125578)) (node (lf 119311307415701) (lf 131955623329876) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211535) (lf 675614715594063880) (lf 3211535) (lf 3211535))) (node (node (lf 1695903) (lf 16643981336) (lf 1695903) (lf 1695903)) (node (lf 3557072917) (lf 475188) (lf 3557072917) (lf 3557072917)) (node (lf 105784551419033653416149022) (lf 1103489669972656136) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162443) (lf 6124985642184786214924) (lf 3162443) (lf 3162443))) (node (node (lf 48929945329673) (lf 864776897476165660) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691389105) (lf 105565330604086) (lf 106115691389105) (lf 106115691389105)) (node (lf 66528037642341) (lf 1130507970409906202) (lf 66528037642341) (lf 66528037642341)) (node (lf 3219847) (lf 8191327227616722354196) (lf 3219847) (lf 3219847))) (node (node (lf 2885984291) (lf 1008906378532012072) (lf 2885984291) (lf 2885984291)) (node (lf 112163810721930) (lf 954868681233039424) (lf 112163810721930) (lf 112163810721930)) (node (lf 2023603) (lf 138002266783818) (lf 2023603) (lf 2023603)) (node (lf 136348770959418) (lf 972867686445547556) (lf 136348770959418) (lf 136348770959418)))) (node (node (node (lf 22541666230281) (lf 12214255640) (lf 22541666230281) (lf 22541666230281)) (node (lf 130304007577765) (lf 94564040261676) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311441748119) (lf 131955757547606) (lf 119311441748119) (lf 119311441748119)) (node (lf 3522841) (lf 828752500516749320) (lf 3522841) (lf 3522841))) (node (node (lf 1543675923) (lf 6715389547731715719196) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841255) (lf 1080976068271767604) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305049) (lf 1130496974353940492) (lf 15101305049) (lf 15101305049)) (node (lf 3359063) (lf 7969669056758351577100) (lf 3359063) (lf 3359063))) (node (node (lf 711654513434574986) (lf 963856089278496796) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55530505150531) (lf 12214550582) (lf 55530505150531) (lf 55530505150531)) (node (lf 16175177901) (lf 137999715713060) (lf 16175177901) (lf 16175177901)) (node (lf 3892641799) (lf 6494019608349008805910) (lf 3892641799) (lf 3892641799))) (node (node (lf 55528894308389) (lf 918839882200645672) (lf 55528894308389) (lf 55528894308389)) (node (lf 1062962225558880396) (lf 8486529200181396406336) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986667575) (lf 138001863196740) (lf 7986667575) (lf 7986667575)) (node (lf 1080989264223535204) (lf 101166210678822) (lf 1080989264223535204) (lf 1080989264223535204))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85767946993688) (lf 101166881767472) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 1080980466318344232) (lf 127005875298467) (lf 127005875298467)) (node (lf 12396644407632502292496) (lf 123158993305676) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007277) (lf 1130534363252768862) (lf 2007277) (lf 2007277))) (node (node (lf 80999653353768227677749252) (lf 116554273030168) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416605737) (lf 117659287601196) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769369) (lf 1035953265735155812) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260715) (lf 7969759126551875895304) (lf 3260715) (lf 3260715))) (node (node (lf 117108525670533) (lf 1026906483658752028) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959775259) (lf 737332) (lf 3959775259) (lf 3959775259)) (node (lf 130307497435301) (lf 1130507970007253012) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457381) (lf 6124994653782087483412) (lf 3457381) (lf 3457381))) (node (node (lf 4228112407) (lf 136349911810076) (lf 4228112407) (lf 4228112407)) (node (lf 56630687883331) (lf 1035940071326974010) (lf 56630687883331) (lf 56630687883331)) (node (lf 1974385) (lf 134702523826218) (lf 1974385) (lf 1974385)) (node (lf 112159514787892) (lf 747682205236772890) (lf 112159514787892) (lf 112159514787892)))) (node (node (node (lf 1089541) (lf 327704) (lf 12348883014) (lf 1089541)) (node (lf 10920940892388331929636) (lf 15301640232) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 963886882651390098) (lf 1008922871877861460) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3211529) (lf 828743704423596040) (lf 3211529) (lf 3211529))) (node (node (lf 385055) (lf 737304) (lf 385055) (lf 385055)) (node (lf 1080969475564863632) (lf 1035927976698888244) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1558295504352788506) (lf 1130484879457419272) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3350935) (lf 909801896486158344) (lf 3350935) (lf 3350935))) (node (node (lf 100615985488019) (lf 100066027552796) (lf 100615985488019) (lf 100615985488019)) (node (lf 96111964126363120197550110) (lf 864791188308705334) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 135805726941351) (lf 1130514567211335702) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359091) (lf 7969759133148945661972) (lf 3359091) (lf 3359091))) (node (node (lf 12953297041) (lf 112155286732840) (lf 12953297041) (lf 12953297041)) (node (lf 50032947060803) (lf 126450951569466) (lf 50032947060803) (lf 50032947060803)) (node (lf 811091) (lf 1130514568956166192) (lf 811091) (lf 811091)) (node (lf 100064887128118) (lf 7010555471708161441828) (lf 100064887128118) (lf 100064887128118)))) (node (node (node (lf 13221601413) (lf 123151745187864) (lf 1071967769371164742) (lf 13221601413)) (node (lf 26941055131685) (lf 1008900880973856812) (lf 26941055131685) (lf 26941055131685)) (node (lf 9002984002601856041108) (lf 14362034262) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3326223) (lf 8191029983444245594120) (lf 3326223) (lf 3326223))) (node (node (lf 3288473613) (lf 85765799608348) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 105559156588596) (lf 34638307581975) (lf 34638307581975)) (node (lf 123160269340878) (lf 137997836746760) (lf 123160269340878) (lf 123160269340878)) (node (lf 3391821) (lf 7010429357724455305228) (lf 3391821) (lf 3391821))) (node (node (lf 1269787) (lf 7896161312436369653788) (lf 1269787) (lf 1269787)) (node (lf 106115624272048) (lf 8486421108292781178934) (lf 106115624272048) (lf 106115624272048)) (node (lf 13282196226605860044900) (lf 137999044706330) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 85771235328024) (lf 1071938082557460500) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 12013838499) (lf 12214255656) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921869) (lf 8486466149786613104704) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859795) (lf 138003206307928) (lf 1859795) (lf 1859795)) (node (lf 1026926277485690944) (lf 8781415882289246978086) (lf 1026926277485690944) (lf 1026926277485690944)))) (node (node (node (lf 9740061028098951421958) (lf 475160) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1062946280693907620) (lf 1080958476085575724) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1108007568621101266) (lf 15301640282) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3277083) (lf 7969732104954111623176) (lf 3277083) (lf 3277083))) (node (node (lf 10403094675) (lf 7822194192156302082076) (lf 10403094675) (lf 10403094675)) (node (lf 135801968320663) (lf 116554273030196) (lf 135801968320663) (lf 135801968320663)) (node (lf 7181475939) (lf 1130507969470382092) (lf 7181475939) (lf 7181475939)) (node (lf 3342681) (lf 7969732107153134878732) (lf 3342681) (lf 3342681))) (node (node (lf 1286173) (lf 1080949679992815644) (lf 1286173) (lf 1286173)) (node (lf 11953940561512599404548) (lf 8486529194683838267446) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1957999) (lf 1103500666968145956) (lf 1957999) (lf 1957999)) (node (lf 105562444922920) (lf 792716004769005590) (lf 105562444922920) (lf 105562444922920))) (node (node (lf 88255274378863047984037892) (lf 1008911876090232872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1695823) (lf 1035933474525855808) (lf 1695823) (lf 1695823)) (node (lf 16577781975) (lf 16442327110) (lf 16577781975) (lf 16577781975)) (node (lf 1080990363735162982) (lf 1071947978161831974) (lf 1080990363735162982) (lf 1080990363735162982)))))) (node (node (node (node (node (lf 155653) (lf 1138794) (lf 1071947978162110502) (lf 155653)) (node (lf 125355399856260) (lf 1116998268757737512) (lf 125355399856260) (lf 125355399856260)) (node (lf 5302214727) (lf 8412670172889455689804) (lf 5302214727) (lf 5302214727)) (node (lf 1693419988264484952) (lf 134703731048522) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 221195) (lf 105560230330392) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 864785692495446060) (lf 3288719399) (lf 3288719399)) (node (lf 1108007568553951382) (lf 868442) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162407) (lf 6494001586253917896712) (lf 3162407) (lf 3162407))) (node (node (lf 14161207443) (lf 8855211860285916020764) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 1080980466318344244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15369789603) (lf 137998105182220) (lf 15369789603) (lf 15369789603)) (node (lf 3162463) (lf 7969759128750899150860) (lf 3162463) (lf 3162463))) (node (node (lf 10537361549) (lf 1026906484061798428) (lf 10537361549) (lf 10537361549)) (node (lf 14295867589) (lf 131953610063926) (lf 14295867589) (lf 14295867589)) (node (lf 61030076833839) (lf 1130500274633703462) (lf 61030076833839) (lf 61030076833839)) (node (lf 9329000488) (lf 1071957876451164182) (lf 9329000488) (lf 9329000488)))) (node (node (node (lf 1138823) (lf 1116978477548142616) (lf 8781623053369664536624) (lf 1138823)) (node (lf 1035927981061849222) (lf 1035945568885194792) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5839167571) (lf 131955086458956) (lf 5839167571) (lf 5839167571)) (node (lf 3187075) (lf 5682227753418909384712) (lf 3187075) (lf 3187075))) (node (node (lf 95118293049477) (lf 1080980466318344216) (lf 95118293049477) (lf 95118293049477)) (node (lf 91882494582086001678942224) (lf 125355869110316) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 136903762043093) (lf 9150666049822886068324) (lf 136903762043093) (lf 136903762043093)) (node (lf 3309873) (lf 792708306576998408) (lf 3309873) (lf 3309873))) (node (node (lf 954848892909928580) (lf 10469408796) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 483373) (lf 1080989262411497524) (lf 483373) (lf 483373)) (node (lf 1099008066820014244) (lf 1130534358286712852) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3457383) (lf 828752501322055700) (lf 3457383) (lf 3457383))) (node (node (lf 1564831) (lf 954857684640038952) (lf 1564831) (lf 1564831)) (node (lf 12027736550504854511622) (lf 1080980466318344250) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1657386792662138960) (lf 1130514568553513002) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 9328869428) (lf 6494001601647080685604) (lf 9328869428) (lf 9328869428)))) (node (node (node (lf 1409392645) (lf 1026915279751708696) (lf 118759604551760) (lf 1409392645)) (node (lf 58827831894059) (lf 136347495776296) (lf 58827831894059) (lf 58827831894059)) (node (lf 1531272257522515988) (lf 125358553464916) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3178765) (lf 666607518621007880) (lf 3178765) (lf 3178765))) (node (node (lf 1187975) (lf 15033171992) (lf 1187975) (lf 1187975)) (node (lf 3959873587) (lf 116553870164020) (lf 3959873587) (lf 3959873587)) (node (lf 14832803997) (lf 1130494775062216712) (lf 14832803997) (lf 14832803997)) (node (lf 3342661) (lf 8191327221019652587528) (lf 3342661) (lf 3342661))) (node (node (lf 963857191810515078) (lf 1116978477548388380) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105565935550622) (lf 1035927976698921014) (lf 105565935550622) (lf 105565935550622)) (node (lf 1108016365720846502) (lf 1130534358420930582) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3408249) (lf 101165002440724) (lf 3408249) (lf 3408249))) (node (node (lf 123155906789520) (lf 125351036878888) (lf 123155906789520) (lf 123155906789520)) (node (lf 99739700883462732043010058) (lf 16107044922) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056437) (lf 138000521297968) (lf 2056437) (lf 2056437)) (node (lf 9328869434) (lf 909828290805055524) (lf 9328869434) (lf 9328869434)))) (node (node (node (lf 188423) (lf 136347495333912) (lf 999917871512141912) (lf 188423)) (node (lf 26941055082509) (lf 11543150636) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232775720983) (lf 9150593984532266614870) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162391) (lf 693629114103578632) (lf 3162391) (lf 3162391))) (node (node (lf 9731940489) (lf 1026906483658653724) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957927) (lf 1080969471201902644) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609909481630) (lf 1103463281961631756) (lf 122609909481630) (lf 122609909481630)) (node (lf 3342673) (lf 7969660049559096819724) (lf 3342673) (lf 3342673))) (node (node (lf 50031738740763) (lf 954848890023739420) (lf 50031738740763) (lf 50031738740763)) (node (lf 5570617411) (lf 954863183674900534) (lf 5570617411) (lf 5570617411)) (node (lf 58830516477995) (lf 1130496975964553252) (lf 58830516477995) (lf 58830516477995)) (node (lf 85771235524636) (lf 6493992586751244533782) (lf 85771235524636) (lf 85771235524636))) (node (node (lf 12013887651) (lf 6040272936) (lf 12013887651) (lf 12013887651)) (node (lf 112713566560397) (lf 1035933474257322048) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007269) (lf 1130511271360757822) (lf 2007269) (lf 2007269)) (node (lf 1035945568885194763) (lf 855785095410728998) (lf 1035945568885194763) (lf 1035945568885194763))))) (node (node (node (node (lf 548871) (lf 16644137080) (lf 792726999885283370) (lf 548871)) (node (lf 30239724216359) (lf 1117004865827602472) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449731143) (lf 116561923440716) (lf 7449731143) (lf 7449731143)) (node (lf 136905775325369) (lf 1130534361910591562) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1269899) (lf 963882476215304216) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 918828888023990316) (lf 4228243499) (lf 4228243499)) (node (lf 48934106603545) (lf 125359358771296) (lf 48934106603545) (lf 48934106603545)) (node (lf 3309863) (lf 7969741112153366380552) (lf 3309863) (lf 3309863))) (node (node (lf 29139004497941) (lf 85765799706652) (lf 29139004497941) (lf 29139004497941)) (node (lf 136352328261814) (lf 1008923970718318644) (lf 136352328261814) (lf 136352328261814)) (node (lf 1876069) (lf 1130485979774369812) (lf 1876069) (lf 1876069)) (node (lf 3375457) (lf 882806691430170636) (lf 3375457) (lf 3375457))) (node (node (lf 14832345237) (lf 1035913683316555804) (lf 14832345237) (lf 14832345237)) (node (lf 14295801989) (lf 1035933474257109050) (lf 14295801989) (lf 14295801989)) (node (lf 132507192058063) (lf 137999849930790) (lf 132507192058063) (lf 132507192058063)) (node (lf 94567328546860) (lf 8191327228716233981974) (lf 94567328546860) (lf 94567328546860)))) (node (node (node (lf 1204363) (lf 105557411561496) (lf 1071961177267748926) (lf 1204363)) (node (lf 26940786663433) (lf 1026943867054456872) (lf 26940786663433) (lf 26940786663433)) (node (lf 5839151171) (lf 8486466160781729382484) (lf 5839151171) (lf 5839151171)) (node (lf 3260675) (lf 7010393326728413020168) (lf 3260675) (lf 3260675))) (node (node (lf 7526974222789667537028) (lf 1008923970718318616) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751766673) (lf 100059450884148) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711885013) (lf 15435907174) (lf 16711885013) (lf 16711885013)) (node (lf 3522869) (lf 909828288926007304) (lf 3522869) (lf 3522869))) (node (node (lf 30238650343447) (lf 7896026204447548293148) (lf 30238650343447) (lf 30238650343447)) (node (lf 532509) (lf 1080990361923141684) (lf 532509) (lf 532509)) (node (lf 57731273252903) (lf 1130496975025029142) (lf 57731273252903) (lf 57731273252903)) (node (lf 3441003) (lf 8191093040436098662420) (lf 3441003) (lf 3441003))) (node (node (lf 14966579355) (lf 1035922479140667432) (lf 14966579355) (lf 14966579355)) (node (lf 14497120392) (lf 125351037190202) (lf 14497120392) (lf 14497120392)) (node (lf 16175186156) (lf 138000118644778) (lf 16175186156) (lf 16175186156)) (node (lf 131950724382772) (lf 747687705076613156) (lf 131950724382772) (lf 131950724382772)))) (node (node (node (lf 4630814725) (lf 100059182432280) (lf 118759604682840) (lf 4630814725)) (node (lf 90068884532267570048622602) (lf 16643981352) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 117112149942421) (lf 1080980466318524500) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293453) (lf 6493929528659879837704) (lf 3293453) (lf 3293453))) (node (node (lf 1695883) (lf 868376) (lf 1695883) (lf 1695883)) (node (lf 12282388627) (lf 7114014772) (lf 12282388627) (lf 12282388627)) (node (lf 53332690034775) (lf 134702523547656) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260743) (lf 5534689831825006821388) (lf 3260743) (lf 3260743))) (node (node (lf 13745439023113) (lf 8265006121918684200988) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819284126) (lf 7896071254737473241142) (lf 12819284126) (lf 12819284126)) (node (lf 66528037642343) (lf 1130500273828397082) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506553) (lf 7969849205141493235732) (lf 3506553) (lf 3506553))) (node (node (lf 123158188490896) (lf 426024) (lf 123158188490896) (lf 123158188490896)) (node (lf 113263389532354) (lf 954868680159297600) (lf 113263389532354) (lf 113263389532354)) (node (lf 2056439) (lf 134703329247300) (lf 2056439) (lf 2056439)) (node (lf 126453166161978) (lf 882795693897973796) (lf 126453166161978) (lf 126453166161978)))) (node (node (node (lf 1237127) (lf 954863182198259736) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 100067101294636) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641372183) (lf 125358687682646) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293463) (lf 6125057697579801018376) (lf 3293463) (lf 3293463))) (node (node (lf 11879456905) (lf 1116978477548240924) (lf 11879456905) (lf 11879456905)) (node (lf 101717107859607) (lf 1008918473160097844) (lf 101717107859607) (lf 101717107859607)) (node (lf 193520556818520) (lf 1103472078054785036) (lf 193520556818520) (lf 193520556818520)) (node (lf 3473749) (lf 6051207673089068548108) (lf 3473749) (lf 3473749))) (node (node (lf 85232590957989897477251082) (lf 963856088204754972) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161633475) (lf 8486466144289054965814) (lf 14161633475) (lf 14161633475)) (node (lf 1630361895557480490) (lf 138001058660388) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 9328558120) (lf 828753600967917590) (lf 9328558120) (lf 9328558120))) (node (node (lf 55528894275619) (lf 131948912001064) (lf 55528894275619) (lf 55528894275619)) (node (lf 130305886822541) (lf 8412724209487914467392) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147447) (lf 1130525565012131902) (lf 8121147447) (lf 8121147447)) (node (lf 1106010) (lf 101166210482214) (lf 1106010) (lf 1106010))))) (node (node (node (node (lf 286739) (lf 864776894657298456) (lf 909828291610361904) (lf 286739)) (node (lf 88859811084653856798556166) (lf 1026937269984591912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040845519) (lf 112157300310092) (lf 16040845519) (lf 16040845519)) (node (lf 136905573990584) (lf 138004682096720) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 42333143965709) (lf 1117004865827602456) (lf 42333143965709) (lf 42333143965709)) (node (lf 7449600047) (lf 8412670155297269645356) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769429) (lf 9150666047623862812768) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162411) (lf 7010528434717234380808) (lf 3162411) (lf 3162411))) (node (node (lf 83417800140907063963435012) (lf 963856087936040988) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16644571321) (lf 14362001460) (lf 16644571321) (lf 16644571321)) (node (lf 1603338648727339044) (lf 1130500273425743892) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3514795) (lf 101164465848332) (lf 3514795) (lf 3514795))) (node (node (lf 2080595991) (lf 10469851164) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311429) (lf 12885426234) (lf 125907840311429) (lf 125907840311429)) (node (lf 16108085454) (lf 134701315325990) (lf 16108085454) (lf 16108085454)) (node (lf 11543863340) (lf 6493992588950267789338) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 1597587) (lf 125351036780568) (lf 107764488405060) (lf 1597587)) (node (lf 57727649128485) (lf 1035953265466703912) (lf 57727649128485) (lf 57727649128485)) (node (lf 14295916691) (lf 1035944469373599828) (lf 14295916691) (lf 14295916691)) (node (lf 3514795) (lf 6051198663690790535176) (lf 3514795) (lf 3514795))) (node (node (lf 253969) (lf 1080981565829988376) (lf 253969) (lf 253969)) (node (lf 105564995944592) (lf 963870381587218484) (lf 105564995944592) (lf 105564995944592)) (node (lf 50033349713947) (lf 136355548954736) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244351) (lf 855758700689211400) (lf 3244351) (lf 3244351))) (node (node (lf 84023517438318590189256710) (lf 8486322014807327686684) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564735) (lf 1117024657037197364) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798886) (lf 1130507970141470742) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309935) (lf 7969741118750436147220) (lf 3309935) (lf 3309935))) (node (node (lf 12953313437) (lf 100059182432296) (lf 12953313437) (lf 12953313437)) (node (lf 14497120392) (lf 737338) (lf 14497120392) (lf 14497120392)) (node (lf 16175169712) (lf 1130507971886301232) (lf 16175169712) (lf 16175169712)) (node (lf 1138740) (lf 7969759141945038684196) (lf 1138740) (lf 1138740)))) (node (node (node (lf 13221568645) (lf 116553870114840) (lf 130854232637544) (lf 13221568645)) (node (lf 94569476931722) (lf 918828887084269612) (lf 94569476931722) (lf 94569476931722)) (node (lf 121510330671253) (lf 1035945568885227606) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244303) (lf 7453160220494521352200) (lf 3244303) (lf 3244303))) (node (node (lf 927828394321723526) (lf 774704900767809564) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 1387137825643986964) (lf 918839882200645684) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12913148743045081579550) (lf 137997836664840) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195211) (lf 6272559594774731063308) (lf 3195211) (lf 3195211))) (node (node (lf 1261056275853262868) (lf 7822338307344378200092) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12953575609) (lf 7822338321638029361206) (lf 12953575609) (lf 12953575609)) (node (lf 62129454227497) (lf 1130511268944838682) (lf 62129454227497) (lf 62129454227497)) (node (lf 3416479) (lf 972858890352525332) (lf 3416479) (lf 3416479))) (node (node (lf 2886000675) (lf 1035927976698888232) (lf 2886000675) (lf 2886000675)) (node (lf 113263322349706) (lf 8855392024062220468288) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056419) (lf 16443179088) (lf 2056419) (lf 2056419)) (node (lf 1105978) (lf 1071946878650482724) (lf 1105978) (lf 1105978)))) (node (node (node (lf 79790579942186610048679940) (lf 116553870163992) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130304007577741) (lf 1008900880973905964) (lf 130304007577741) (lf 130304007577741)) (node (lf 122610110881943) (lf 136353804124246) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162395) (lf 7010501413119470108680) (lf 3162395) (lf 3162395))) (node (node (lf 1812111379) (lf 774704901707366428) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841239) (lf 1117004865827602484) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709958095064) (lf 1130500272888872972) (lf 123709958095064) (lf 123709958095064)) (node (lf 3424599) (lf 6051225687487578062860) (lf 3424599) (lf 3424599))) (node (node (lf 86871888846986) (lf 8855401011470265925660) (lf 86871888846986) (lf 86871888846986)) (node (lf 55531042021443) (lf 8486511180285328752694) (lf 55531042021443) (lf 55531042021443)) (node (lf 15906676941) (lf 1130514568150859812) (lf 15906676941) (lf 15906676941)) (node (lf 9328607272) (lf 7969759134248457289750) (lf 9328607272) (lf 9328607272))) (node (node (lf 55528894341157) (lf 954868679756480552) (lf 55528894341157) (lf 55528894341157)) (node (lf 1062970472097464460) (lf 1026926275271098432) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16712130791) (lf 1130525565414785092) (lf 16712130791) (lf 16712130791)) (node (lf 1117018061242564708) (lf 1071957877524906022) (lf 1117018061242564708) (lf 1117018061242564708))))) (node (node (node (node (lf 1138821) (lf 1026906483658555416) (lf 1071957878195994672) (lf 1138821)) (node (lf 100066766635142) (lf 1117009263874179112) (lf 100066766635142) (lf 100066766635142)) (node (lf 12396716465226540220432) (lf 9150611993433217990732) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2007261) (lf 134706147213416) (lf 2007261) (lf 2007261))) (node (node (lf 81000833945388945089052676) (lf 1008922871206674456) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62125695672361) (lf 8412724198492798189612) (lf 62125695672361) (lf 62125695672361)) (node (lf 12691792317210438565912) (lf 8855473108646722584676) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3309867) (lf 8191120055436793167880) (lf 3309867) (lf 3309867))) (node (node (lf 85771907383428) (lf 1035913683047710748) (lf 85771907383428) (lf 85771907383428)) (node (lf 34638576115755) (lf 1026943867054456884) (lf 34638576115755) (lf 34638576115755)) (node (lf 1099008066820260036) (lf 137998641971220) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3506533) (lf 828744804740546580) (lf 3506533) (lf 3506533))) (node (node (lf 6375596055) (lf 94561490010152) (lf 6375596055) (lf 6375596055)) (node (lf 56630687948871) (lf 112157300195386) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129856913489) (lf 138001058709546) (lf 62129856913489) (lf 62129856913489)) (node (lf 116557561364532) (lf 972878684917268506) (lf 116557561364532) (lf 116557561364532)))) (node (node (node (lf 872488965) (lf 94561490010136) (lf 130854232637510) (lf 872488965)) (node (lf 10920940888539839889416) (lf 126450951569448) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1744981) (lf 8855446078252865290324) (lf 1744981) (lf 1744981)) (node (lf 3227913) (lf 7010429355525432049672) (lf 3227913) (lf 3227913))) (node (node (lf 647199) (lf 1035951066443415576) (lf 647199) (lf 647199)) (node (lf 131954281685136) (lf 1080963973643681844) (lf 131954281685136) (lf 131954281685136)) (node (lf 15101305045) (lf 1130485978969063432) (lf 15101305045) (lf 15101305045)) (node (lf 3547567) (lf 999873890375745544) (lf 3547567) (lf 3547567))) (node (node (lf 118208171532435) (lf 864776894657544220) (lf 118208171532435) (lf 118208171532435)) (node (lf 11732417495893935505438) (lf 918834384642457654) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 135255904018658) (lf 137998776270870) (lf 135255904018658) (lf 135255904018658)) (node (lf 3391859) (lf 828759098391920660) (lf 3391859) (lf 3391859))) (node (node (lf 15100780689) (lf 116553870114856) (lf 15100780689) (lf 15100780689)) (node (lf 58829040083011) (lf 1080990361923141690) (lf 58829040083011) (lf 58829040083011)) (node (lf 811059) (lf 134701986218032) (lf 811059) (lf 811059)) (node (lf 1080963975456096310) (lf 792723699068698660) (lf 1080963975456096310) (lf 1080963975456096310)))) (node (node (node (lf 11074183301) (lf 125351036878872) (lf 6979977286) (lf 11074183301)) (node (lf 3288703019) (lf 1026915279751774252) (lf 3288703019) (lf 3288703019)) (node (lf 9003002017000365523092) (lf 8412724221582542372950) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178773) (lf 675614717875765256) (lf 3178773) (lf 3178773))) (node (node (lf 5435957261) (lf 864776894657396764) (lf 5435957261) (lf 5435957261)) (node (lf 65425170161703) (lf 1008911876090232884) (lf 65425170161703) (lf 65425170161703)) (node (lf 1008928926440472734) (lf 1130525561388253192) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3457357) (lf 7231790286609372577804) (lf 3457357) (lf 3457357))) (node (node (lf 50029859676187) (lf 954848888949997596) (lf 50029859676187) (lf 50029859676187)) (node (lf 1597507) (lf 8855355989767643299894) (lf 1597507) (lf 1597507)) (node (lf 13282160193960349040680) (lf 1130525562596212762) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 9328459800) (lf 7010456384819777716246) (lf 9328459800) (lf 9328459800))) (node (node (lf 15235063971) (lf 105557411708968) (lf 15235063971) (lf 15235063971)) (node (lf 42336231399437) (lf 963875880487796800) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 138003608961118) (lf 1859763) (lf 1859763)) (node (lf 1035933476740448320) (lf 828759099599880230) (lf 1035933476740448320) (lf 1035933476740448320)))) (node (node (node (lf 9731907717) (lf 963875879145439256) (lf 9731907717) (lf 9731907717)) (node (lf 1062946280693907596) (lf 1116987273641410604) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 999917878962176150) (lf 126450951569498) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3293467) (lf 8191093033839028895752) (lf 3293467) (lf 3293467))) (node (node (lf 12013707411) (lf 7895981168451274506268) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 1008922871206674484) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7181492323) (lf 1130511268005314572) (lf 7181492323) (lf 7181492323)) (node (lf 3359067) (lf 738667311682322444) (lf 3359067) (lf 3359067))) (node (node (lf 15944730714125) (lf 10469720092) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295802051) (lf 125356540198966) (lf 14295802051) (lf 14295802051)) (node (lf 62129856929895) (lf 1130525563267301412) (lf 62129856929895) (lf 62129856929895)) (node (lf 117657073008680) (lf 909828289865531414) (lf 117657073008680) (lf 117657073008680))) (node (node (lf 125905692565667) (lf 1026926274868150312) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465227) (lf 8855473088855513284672) (lf 5436465227) (lf 5436465227)) (node (lf 16577781943) (lf 16844980294) (lf 16577781943) (lf 16577781943)) (node (lf 1117019160754192486) (lf 909818391173873702) (lf 1117019160754192486) (lf 1117019160754192486)))))) (node (node (node (node (node (lf 286725) (lf 1117024658312331376) (lf 7453277332776530870314) (lf 286725)) (node (lf 125355869642884) (lf 12885426216) (lf 125355869642884) (lf 125355869642884)) (node (lf 6375989323) (lf 8486457149184428113996) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161192) (lf 138002265931850) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 352267) (lf 1080969471201902616) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 8412580083304722071596) (lf 4228259887) (lf 4228259887)) (node (lf 1777753) (lf 16107044954) (lf 1777753) (lf 1777753)) (node (lf 3211559) (lf 828753600028393480) (lf 3211559) (lf 3211559))) (node (node (lf 14161240211) (lf 9150359765465805717532) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 1117009263874179124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504007363) (lf 1130525561656688652) (lf 15504007363) (lf 15504007363)) (node (lf 3211615) (lf 765688909446594572) (lf 3211615) (lf 3211615))) (node (node (lf 14832345243) (lf 8855464061865049227292) (lf 14832345243) (lf 14832345243)) (node (lf 15369609413) (lf 954868679756480570) (lf 15369609413) (lf 15369609413)) (node (lf 110620845065368920025317422) (lf 134702523793446) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 131950724382760) (lf 7969849206241004863510) (lf 131950724382760) (lf 131950724382760)))) (node (node (node (lf 1204359) (lf 10469212184) (lf 909831590682116158) (lf 1204359)) (node (lf 26940786663461) (lf 14362001448) (lf 26940786663461) (lf 26940786663461)) (node (lf 6107603027) (lf 136353133035596) (lf 6107603027) (lf 6107603027)) (node (lf 3195139) (lf 6051162634893771505672) (lf 3195139) (lf 3195139))) (node (node (lf 112711552835717) (lf 1117009263874179096) (lf 112711552835717) (lf 112711552835717)) (node (lf 91882494649641645491191824) (lf 126455380754476) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 15101272279) (lf 131956697071716) (lf 15101272279) (lf 15101272279)) (node (lf 3391797) (lf 7969786148149640167432) (lf 3391797) (lf 3391797))) (node (node (lf 116558702747780) (lf 819740897981153308) (lf 116558702747780) (lf 116558702747780)) (node (lf 483357) (lf 1117018059967332404) (lf 483357) (lf 483357)) (node (lf 1892455) (lf 1130488178931875862) (lf 1892455) (lf 1892455)) (node (lf 3309929) (lf 7010501419716539875348) (lf 3309929) (lf 3309929))) (node (node (lf 1826975) (lf 94564040146984) (lf 1826975) (lf 1826975)) (node (lf 98531217821735768159698950) (lf 14227767354) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1657386792662138928) (lf 138000118448170) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 123154631229492) (lf 828753601907441700) (lf 123154631229492) (lf 123154631229492)))) (node (node (node (lf 2483134469) (lf 1035922479140667416) (lf 12348883024) (lf 2483134469)) (node (lf 58827831861283) (lf 868392) (lf 58827831861283) (lf 58827831861283)) (node (lf 1531270608053633044) (lf 1035944469642133588) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195149) (lf 6051207670890045292552) (lf 3195149) (lf 3195149))) (node (node (lf 1302673) (lf 15301640216) (lf 1302673) (lf 1302673)) (node (lf 3691405347) (lf 117653516009524) (lf 3691405347) (lf 3691405347)) (node (lf 14832738461) (lf 1130496974085505032) (lf 14832738461) (lf 14832738461)) (node (lf 3162439) (lf 972852293282758664) (lf 3162439) (lf 3162439))) (node (node (lf 963870385950048390) (lf 10469457948) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12886466742) (lf 100062672142390) (lf 12886466742) (lf 12886466742)) (node (lf 62129454243941) (lf 1130493676758532122) (lf 62129454243941) (lf 62129454243941)) (node (lf 3424633) (lf 972878684514615316) (lf 3424633) (lf 3424633))) (node (node (lf 123158188507292) (lf 126450682724392) (lf 123158188507292) (lf 123158188507292)) (node (lf 99740291179273090748661770) (lf 16643981370) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007267) (lf 1130534360165761072) (lf 2007267) (lf 2007267)) (node (lf 125351036928007) (lf 999900283352629284) (lf 125351036928007) (lf 125351036928007)))) (node (node (node (lf 319495) (lf 426008) (lf 1071975465952804952) (lf 319495)) (node (lf 97318390292645) (lf 819749694074175532) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106488855) (lf 123159664394326) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211543) (lf 7453178234893030866952) (lf 3211543) (lf 3211543))) (node (node (lf 1187981) (lf 1035913683047612444) (lf 1187981) (lf 1187981)) (node (lf 101717107957911) (lf 1116998268757737524) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843297) (lf 1130484879725854732) (lf 1843297) (lf 1843297)) (node (lf 3375445) (lf 8191020978444014092300) (lf 3375445) (lf 3375445))) (node (node (lf 50031738707987) (lf 8855392004271011168284) (lf 50031738707987) (lf 50031738707987)) (node (lf 13624713411) (lf 8855392018564662329398) (lf 13624713411) (lf 13624713411)) (node (lf 1630363545429098570) (lf 1103478676735262756) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 85771235573788) (lf 828752501456273430) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 15235113123) (lf 123151745237032) (lf 15235113123) (lf 15235113123)) (node (lf 121509793849485) (lf 105560230543424) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007253) (lf 138001460543550) (lf 2007253) (lf 2007253)) (node (lf 14362001419) (lf 882806693175001126) (lf 14362001419) (lf 14362001419))))) (node (node (node (node (lf 155659) (lf 774704900767711256) (lf 101166479114282) (lf 155659)) (node (lf 56628540153895) (lf 13690830888) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449862223) (lf 8855401037858544992332) (lf 7449862223) (lf 7449862223)) (node (lf 136905708437720) (lf 138003608223824) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1400971) (lf 1008918473160097816) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 112161729380396) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769431) (lf 1035951066711900256) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326247) (lf 747672311913824264) (lf 3326247) (lf 3326247))) (node (node (lf 46731190542357) (lf 864776894657495068) (lf 46731190542357) (lf 46731190542357)) (node (lf 136352328261814) (lf 1026938369496236084) (lf 136352328261814) (lf 136352328261814)) (node (lf 57731139264549) (lf 1103472078591655956) (lf 57731139264549) (lf 57731139264549)) (node (lf 3408225) (lf 101164465569804) (lf 3408225) (lf 3408225))) (node (node (lf 14832345229) (lf 8855473069064303984668) (lf 14832345229) (lf 14832345229)) (node (lf 15369543813) (lf 105560230330426) (lf 15369543813) (lf 15369543813)) (node (lf 131957436235982) (lf 1130514568285077542) (lf 131957436235982) (lf 131957436235982)) (node (lf 94561892663303) (lf 972859989864153110) (lf 94561892663303) (lf 94561892663303)))) (node (node (node (lf 1335435) (lf 116553870016536) (lf 909834889216999492) (lf 1335435)) (node (lf 57727649128487) (lf 1035951066443415592) (lf 57727649128487) (lf 57727649128487)) (node (lf 5839151123) (lf 8855401042256591503444) (lf 5839151123) (lf 5839151123)) (node (lf 3318163) (lf 630578719320277000) (lf 3318163) (lf 3318163))) (node (node (lf 7527046280383705464964) (lf 1026938369496236056) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132504104607917) (lf 864791188308672564) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711950553) (lf 9150666050922397696102) (lf 16711950553) (lf 16711950553)) (node (lf 3359031) (lf 972878683709308936) (lf 3359031) (lf 3359031))) (node (node (lf 47830836387863) (lf 819740900128636956) (lf 47830836387863) (lf 47830836387863)) (node (lf 434221) (lf 15435874356) (lf 434221) (lf 434221)) (node (lf 65428391780423) (lf 1130500273559961622) (lf 65428391780423) (lf 65428391780423)) (node (lf 3457387) (lf 738671709728833556) (lf 3457387) (lf 3457387))) (node (node (lf 12819095703) (lf 1080958476085461032) (lf 12819095703) (lf 12819095703)) (node (lf 1605768) (lf 126450683035706) (lf 1605768) (lf 1605768)) (node (lf 132507124990128) (lf 1130534359763107882) (lf 132507124990128) (lf 132507124990128)) (node (lf 136348770959412) (lf 8781397866791225835556) (lf 136348770959412) (lf 136348770959412)))) (node (node (node (lf 9463472261) (lf 3892740120) (lf 1071975470918910040) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 819749693805723692) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121510599237829) (lf 14227947604) (lf 121510599237829) (lf 121510599237829)) (node (lf 3326221) (lf 828744803935240200) (lf 3326221) (lf 3326221))) (node (node (lf 1302663) (lf 1117024657037197336) (lf 1302663) (lf 1302663)) (node (lf 100067571941522) (lf 131948912001076) (lf 100067571941522) (lf 100067571941522)) (node (lf 53332690001999) (lf 138001058430984) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293511) (lf 5682263784414951669772) (lf 3293511) (lf 3293511))) (node (node (lf 48929945346069) (lf 8412580074508629049372) (lf 48929945346069) (lf 48929945346069)) (node (lf 1581121) (lf 8265006136212335362102) (lf 1581121) (lf 1581121)) (node (lf 62129454243881) (lf 134702523695130) (lf 62129454243881) (lf 62129454243881)) (node (lf 3539321) (lf 81370840350740) (lf 3539321) (lf 3539321))) (node (node (lf 1335331) (lf 100059450884136) (lf 1335331) (lf 1335331)) (node (lf 927853687049044106) (lf 8412670166292385923136) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023651) (lf 16443179078) (lf 2023651) (lf 2023651)) (node (lf 9329000506) (lf 90166933454884) (lf 9329000506) (lf 9329000506)))) (node (node (node (lf 1368199) (lf 963870381587218456) (lf 1368199) (lf 1368199)) (node (lf 130303739125901) (lf 918828887084318764) (lf 130303739125901) (lf 130303739125901)) (node (lf 103367511432038939215151174) (lf 126458199326806) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326231) (lf 6272631650169745866760) (lf 3326231) (lf 3326231))) (node (node (lf 1450129) (lf 10469310492) (lf 1450129) (lf 1450129)) (node (lf 135802102669479) (lf 1026932871938015284) (lf 135802102669479) (lf 135802102669479)) (node (lf 193520556769360) (lf 1130493675819008012) (lf 193520556769360) (lf 193520556769360)) (node (lf 3490133) (lf 6272568601973985820684) (lf 3490133) (lf 3490133))) (node (node (lf 85232590957989897410068490) (lf 8412679153700431380508) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235375299) (lf 8855401025763917086774) (lf 15235375299) (lf 15235375299)) (node (lf 16175177957) (lf 1130507971080994852) (lf 16175177957) (lf 16175177957)) (node (lf 100059182333963) (lf 7969741119849947774998) (lf 100059182333963) (lf 100059182333963))) (node (node (lf 29140078370853) (lf 136347495383080) (lf 29140078370853) (lf 29140078370853)) (node (lf 1062970472097464516) (lf 8486511185782886891584) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7986798679) (lf 138001460822078) (lf 7986798679) (lf 7986798679)) (node (lf 1138778) (lf 972878685722574886) (lf 1138778) (lf 1138778))))) (node (node (node (node (lf 548883) (lf 954848888546885656) (lf 101166881570864) (lf 548883)) (node (lf 88859811120685952419553286) (lf 1035944469373550632) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 130856783569098) (lf 13690945612) (lf 130856783569098) (lf 130856783569098)) (node (lf 2056429) (lf 1130525566756962392) (lf 2056429) (lf 2056429))) (node (node (lf 42333143932933) (lf 13690830872) (lf 42333143932933) (lf 42333143932933)) (node (lf 1450033) (lf 9150539918246993887276) (lf 1450033) (lf 1450033)) (node (lf 53332287332377) (lf 131956428636256) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195179) (lf 765686708141637640) (lf 3195179) (lf 3195179))) (node (node (lf 83418980732527781374738436) (lf 85767947190300) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228341803) (lf 126450683035700) (lf 4228341803) (lf 4228341803)) (node (lf 1603336999258325028) (lf 134702523645972) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375461) (lf 1071957875780075532) (lf 3375461) (lf 3375461))) (node (node (lf 4228112411) (lf 9150666010240467468316) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182341) (lf 954875276826345530) (lf 125908377182341) (lf 125908377182341)) (node (lf 131957436235982) (lf 1130534359494672422) (lf 131957436235982) (lf 131957436235982)) (node (lf 100064886702132) (lf 7969732114849716273178) (lf 100064886702132) (lf 100064886702132)))) (node (node (node (lf 1597603) (lf 126450682626072) (lf 1071964475802632260) (lf 1597603)) (node (lf 57727112224777) (lf 1080989262411497512) (lf 57727112224777) (lf 57727112224777)) (node (lf 14430134467) (lf 14227816532) (lf 14430134467) (lf 14430134467)) (node (lf 3547567) (lf 6124985639985762959368) (lf 3547567) (lf 3547567))) (node (node (lf 385035) (lf 1117010363385823256) (lf 385035) (lf 385035)) (node (lf 131954281685164) (lf 100061598367796) (lf 131954281685164) (lf 131954281685164)) (node (lf 1558297154224275530) (lf 1103458883646619656) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277119) (lf 7453340364479616499720) (lf 3277119) (lf 3277119))) (node (node (lf 84023517546404981246148614) (lf 819740901202378780) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35738356244535) (lf 16107044916) (lf 35738356244535) (lf 35738356244535)) (node (lf 108203214755541699262988326) (lf 1130511268676403222) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3457393) (lf 8191102047635353419796) (lf 3457393) (lf 3457393))) (node (node (lf 15100797085) (lf 3892740136) (lf 15100797085) (lf 15100797085)) (node (lf 1663051) (lf 15033172026) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 134701986136112) (lf 974947) (lf 974947)) (node (lf 100064886734902) (lf 765702103586127908) (lf 100064886734902) (lf 100064886734902)))) (node (node (node (lf 10000375941) (lf 117653515960344) (lf 107759119499332) (lf 10000375941)) (node (lf 11476942986) (lf 954857684640104492) (lf 11476942986) (lf 11476942986)) (node (lf 9003002018649834406084) (lf 117654858448982) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260687) (lf 675614716265152520) (lf 3260687) (lf 3260687))) (node (node (lf 1187857) (lf 85765396955164) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 954868679756480564) (lf 1499191) (lf 1499191)) (node (lf 123710025162959) (lf 1130514566271811592) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244363) (lf 6493920523659648335884) (lf 3244363) (lf 3244363))) (node (node (lf 10330573011789929414664) (lf 8412634117704157593628) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953575601) (lf 7896125297933001785398) (lf 12953575601) (lf 12953575601)) (node (lf 66527500738601) (lf 137999044624410) (lf 66527500738601) (lf 66527500738601)) (node (lf 3383707) (lf 999880488116797460) (lf 3383707) (lf 3383707))) (node (node (lf 11208532131) (lf 100062672109608) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 8265105220901695832128) (lf 1679437) (lf 1679437)) (node (lf 2056403) (lf 16845832272) (lf 2056403) (lf 2056403)) (node (lf 475147) (lf 828755801064947750) (lf 475147) (lf 475147)))) (node (node (node (lf 9739988966106397196292) (lf 117653516009496) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130303739076749) (lf 1035922479140782124) (lf 130303739076749) (lf 130303739076749)) (node (lf 135804250415255) (lf 1035951066443415642) (lf 135804250415255) (lf 135804250415255)) (node (lf 3195163) (lf 738665110377365512) (lf 3195163) (lf 3195163))) (node (node (lf 1812127763) (lf 7084324429206577840156) (lf 1812127763) (lf 1812127763)) (node (lf 100617327796375) (lf 13690830900) (lf 100617327796375) (lf 100617327796375)) (node (lf 1859683) (lf 134702523580428) (lf 1859683) (lf 1859683)) (node (lf 3490135) (lf 6493992581253686394892) (lf 3490135) (lf 3490135))) (node (node (lf 85772310036618) (lf 117658213859356) (lf 85772310036618) (lf 85772310036618)) (node (lf 55531042086981) (lf 1008906379203444790) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676909) (lf 134701180911652) (lf 15906676909) (lf 15906676909)) (node (lf 105557411561479) (lf 828759098526138390) (lf 105557411561479) (lf 105557411561479))) (node (node (lf 55528894275589) (lf 963875879145439272) (lf 55528894275589) (lf 55528894275589)) (node (lf 8707854107422429315212) (lf 8855464081656258527296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712130775) (lf 1130534361507938372) (lf 16712130775) (lf 16712130775)) (node (lf 15301959780) (lf 909818389160575014) (lf 15301959780) (lf 15301959780))))) (node (node (node (node (lf 1204357) (lf 1035913683047514136) (lf 972874282441506864) (lf 1204357)) (node (lf 126455045701766) (lf 14227767336) (lf 126455045701766) (lf 126455045701766)) (node (lf 101553901350691461298487312) (lf 126457528238156) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1941725) (lf 138004682096744) (lf 1941725) (lf 1941725))) (node (node (lf 81000834017446539126980612) (lf 1026937269984591896) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62126769446953) (lf 9150593961442522431532) (lf 62126769446953) (lf 62126769446953)) (node (lf 12691900407449987498008) (lf 9150621013826612281444) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3178801) (lf 828759097586614280) (lf 3178801) (lf 3178801))) (node (node (lf 954848892909928580) (lf 85769020932124) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576050203) (lf 1035951066443415604) (lf 34638576050203) (lf 34638576050203)) (node (lf 1099008066820260004) (lf 1130514567077117972) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3539301) (lf 675621314945531924) (lf 3539301) (lf 3539301))) (node (node (lf 6375858207) (lf 819749693805658152) (lf 6375858207) (lf 6375858207)) (node (lf 12027664488512300269574) (lf 13690830906) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129856913457) (lf 1130507971483648042) (lf 62129856913457) (lf 62129856913457)) (node (lf 117653515960327) (lf 101165405372442) (lf 117653515960327) (lf 117653515960327)))) (node (node (node (lf 1409359877) (lf 954857684640038936) (lf 111063023091786) (lf 1409359877)) (node (lf 1400875) (lf 1080990361923141672) (lf 1400875) (lf 1400875)) (node (lf 46734814781461) (lf 9150593983432754987092) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260681) (lf 7453151213295266594824) (lf 3260681) (lf 3260681))) (node (node (lf 647215) (lf 123152416636952) (lf 647215) (lf 647215)) (node (lf 1466419) (lf 12214255668) (lf 1466419) (lf 1466419)) (node (lf 15101305037) (lf 1130488177992351752) (lf 15101305037) (lf 15101305037)) (node (lf 3178821) (lf 1071931485487415304) (lf 3178821) (lf 3178821))) (node (node (lf 118209782145171) (lf 918820090991296540) (lf 118209782145171) (lf 118209782145171)) (node (lf 11732417495893667069982) (lf 963870381587251254) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 130857387704486) (lf 1130522263792844822) (lf 130857387704486) (lf 130857387704486)) (node (lf 3506547) (lf 7969786154746709934100) (lf 3506547) (lf 3506547))) (node (node (lf 15101075613) (lf 117653515960360) (lf 15101075613) (lf 15101075613)) (node (lf 58829979623499) (lf 15435874362) (lf 58829979623499) (lf 58829979623499)) (node (lf 679987) (lf 138000521101360) (lf 679987) (lf 679987)) (node (lf 112159514787898) (lf 7453277329477995986980) (lf 112159514787898) (lf 112159514787898)))) (node (node (node (lf 13221666949) (lf 126450682724376) (lf 1071967769371410506) (lf 13221666949)) (node (lf 26941055131661) (lf 1035922479140732972) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002018649834291348) (lf 8486511197877514797142) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195157) (lf 6051225685288554807304) (lf 3195157) (lf 3195157))) (node (node (lf 3288473609) (lf 954848888546983964) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578662) (lf 1026926274868150324) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123160269340830) (lf 134699302060040) (lf 123160269340830) (lf 123160269340830)) (node (lf 3178833) (lf 666609715362562060) (lf 3178833) (lf 3178833))) (node (node (lf 50029725442067) (lf 8265096193911231774748) (lf 50029725442067) (lf 50029725442067)) (node (lf 4765294659) (lf 9150503894947532996662) (lf 4765294659) (lf 4765294659)) (node (lf 13282196226605860028456) (lf 137999044902938) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 9328558104) (lf 7969687076654419230742) (lf 9328558104) (lf 9328558104))) (node (node (lf 11476983971) (lf 112155286781992) (lf 11476983971) (lf 11476983971)) (node (lf 44535388872717) (lf 8855401031261475225664) (lf 44535388872717) (lf 44535388872717)) (node (lf 1728691) (lf 16443179112) (lf 1728691) (lf 1728691)) (node (lf 1116998270033264704) (lf 792724798580326438) (lf 1116998270033264704) (lf 1116998270033264704)))) (node (node (node (lf 79174032212100) (lf 1008911876090232856) (lf 79174032212100) (lf 79174032212100)) (node (lf 1062944631225090188) (lf 11543199788) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076798002144061571222) (lf 1080990361923141722) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178789) (lf 738665112659066888) (lf 3178789) (lf 3178789))) (node (node (lf 14161191059) (lf 774704903854850076) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 1026937269984591924) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7181459523) (lf 137998105100300) (lf 7181459523) (lf 7181459523)) (node (lf 3391835) (lf 828753600296828940) (lf 3391835) (lf 3391835))) (node (node (lf 1946378253) (lf 1008892085552283676) (lf 1946378253) (lf 1946378253)) (node (lf 15369543875) (lf 8855473083357955145782) (lf 15369543875) (lf 15369543875)) (node (lf 62129856897103) (lf 134701181108260) (lf 62129856897103) (lf 62129856897103)) (node (lf 125353654517800) (lf 972878684648833046) (lf 125353654517800) (lf 125353654517800))) (node (node (lf 125905692565637) (lf 1035933474257109032) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465223) (lf 126456722931776) (lf 5436465223) (lf 5436465223)) (node (lf 16577650871) (lf 138003608223814) (lf 16577650871) (lf 16577650871)) (node (lf 15435874315) (lf 8781559997477323096102) (lf 15435874315) (lf 15435874315)))))))
set_option maxRecDepth 524288 in
private def p34555 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d4434a51bd94fe46a61918a64a27746f48d48cf2a2630754898913b148d473e047825304ae09640e79130a39b07542988218a39703048e4d15b21ed471e3a08688a38b34b46898cc72387053409951c181be036c65c51bf844e08b466151bd84ca097c6b251bb8e8218f28d3c067045a469a8dad1b5237306bc175834ca36f158c6c751b599f246928d9c0650182457409c51b188c211b42728d92a35f038c06051ad81a60d328d5c17b02d546a612d8ceea34f00fc03a51a58bb217340d290d706060d328d1cd8f0a6237e28d0c7530c8d43c687882a4a33f0b5c87b519d9a9214c46ab519b81c63642881c5150b82440c38b519980b202aa8cbc687232b1d4c34b515ba2b61a228c9c06722ed464632887510c89463e02d80aea31b022c02780aaa31718648c4c04f00a20642312c03d0c5e01e410a86390032189436383a0a29b10242068df88c631b4406086310cb518be342868d0c4a18bc31c86cf229918ae31591878caa030263fd13f051245246a58da31b4e331c20685a118fe2ef40b291858182194432a86250c5618e4365914da29a01e28c1c0c1074219548c0c7410d9545fe1368252a2fb1a3438586cea2f7019c0348d8c9957021c144917b080616846558c7f177a090c152869f0c4a194434280c122ee05946a4517b9b2237f48bb840d0d1a18bc36783a1074a0d8c2308e07082213928bcc1cf04ad45de0ea8214a2eb0d8c23683a6a2e714c41d051718066095a8b7c067042643dc0e782571b3145b62068db8a2d7158c1b184b3079544f6043825f01b6452a67cd13d224a440486b8cf91b39459e3348132a2c703c407b910f1a9533e68b19115227a435c892916719f145a603a80050265454e071840322a50a9e15380c0a2ab45542018cdaa2cf097c30b85b11bae1684555516581360a8c32386a18ea61a828b1d0d71b654586028807ea2b34564060515f8e8219a28aec66922b71d0432a51598cae4284099513da27a075c0379157843e17542e6853ca2ab0a2489f8cdb22a703042d082a78cb20a9c352c62f0d4945468a78d5d033a349a8a7c195033235028a6c0090741452e14490f300ca01a469c5149810a021c6a5513f81c6037c66d513d811644e40379115034a0d241a6834f05d20be407380d5225a44f489f8d9d1a6636cc6a8828f032a02141fd806521e6038c6eb513f9b6644fc6b651478116062c875513f84b63672332c7510cc944f61a682e9227e013c89e514580de01fa877d0ef0c71450e2368138a28301bc174821c8cf71ccc33d513f80de0d3417480e700fe44f66b68db30466333a89dc24313e144e60ef8256a26f149c1d34c5d83e6317289ac35305d20d1a899c2d7069e44aa898c28500ce03048798655069e18ac1a3868905ae084a882d1050d0944be0ca8132a25b06140ba512b8546429c10951298ea21a12893c7530ced449630b827d050244860479120a2470a04890c1d904ad42061eb83e51c0637dc70a806907fe0d7c88e8e1b0822138427284e708c2420288fc7510d8d44761ff80690332030432886550c4a18ac36f86cb083613341cf511b8cee44663a98652a22f06941ab8348a22b435c6f14175811a05d2889c0c70569435e0d290d6a223039403f510f83564362886c0f90285442e33587330d1544260998075220f1994882c7510c71197e3a9865ea2071d5c39d5101811e094a84ec091213943fe317868ca1fb013c03f472b8eaa1caa87dd0ed1c2943e61758142840f1a34060862f0cb1080e1018021040d43d604690f4817302ec05c90f783aa084a87ac10102f143ce15190f181821a7c877c7510ca143b607182a30d3e189432880c107fe380a875c057015543a62058e02a1cf438c6c050e580de438e0eb821c8e6f01bc0eb821e8c6718cc39b50e18c2e17542e2805300aa148a86fc023006e080286dc6190bae171486d50dd81d601fa86dc38b08ad43660468178a1af0d541a446b18bce0e1426184568c6f18dc35841e183c2078c2f050d58bc612b430750d3888a434637786090c6b18d43a646a78eaa1a9a867c5f90bc60c2430950cda13e00e2375c4ed084a1c4437584448d5f1d5c35750cb884e1112864c13105c1431e2fb85e30952183a375c7490dd519c631a86708dfb1b9c3ab86fca18b1bf43ab8742a18703bc15a50c18bc6183a85fc6e70de71d5c37950bd8566035285dc033006a142a85cc5f3092204c423850b78baa171c83c50b58e8e1d2438850b38bca147430f8456a16310942214251811e076412850af80d603b403f50ad81fa0472855c0f9023942a608e80330409429e34287510d3d429606480d303890006004800500020ffc233839f026a428e36690a18e6619aa84fc1db03ba178284ec41107a9426e07581a3038542662d69097882a035284ac0ff0875424e0d384dca12303ac847c1a303894236075908b80d601fa382c7510e09422607c811e839b12fc1fc41c7839a031c0e34615895e1852843c5790c4142162f18614a10703bc1ac82bca1030e7c83fc41b20fb1b1c241c7510dbd11f624185d108f9137e66b84b319b9136e26f80d309b541ee2eb85c920f3131c310456b877e15aa83bc6070a2a41d63a287198eaa1c62839c3bf097541c62f584930c1141be8378c3d0916318a837c48f092a30ba836c433086a00e2835c1df044941a6266842b096d) (ReplayFast.packedGroup 6 0x9641294a0981a616642ca85270b36282410b4b73852206840658b7322f21a3438586590c8206840c980631ab6038420080c1000601e26b6c1a10462357c114822d05b62f9e5a4831f1ad22f9c1ac8b5297cf367491f8d6c8cdb477c948926503424a446a991df025217642e68307034e4a3c49d866d1b9644f45f38df101a646662cc85d50b9a15025f3c1a11aa602148fe81290326018c149840f2332496c94b82150d1a1c2c32c86cf01824a6c06c8de919f612cc9278be70ac6367a8ccc29300c6037c06086510caa1d443a0869f0d120aa410a857d180144f60d08d53010a47f40c980c70196018c0da835924b6037c14292951be2103c879825904a6367c89e825b19f646646b75295850a034c2cc85950a4e166c10a8a09a14e0aa249dc129034224ec0d38a09234a354a504c93b23be04a45048231234a37ba504c12912764a3c8ef80d3019618642ec85cd0c2e4a44183866d252a0a14145925b1b3e095c927803719f60f546f583f51bd20f6c2598a08a52b47f407b806325320854346870b0d9e4a6c6f484b325294a6e06980cb07aa379c1ae846d08160e9a94cc0d30a4e16646f892978a5637ba94ac085032619f4949c32d02d51cf63aa873d0b8119b68fe80f70326018c94982130d1a1c2c336813908da379a949c0d30196186430b8285051636d46cf8257249e00dc67d83d51bd60fd46f483db13a14a4609491a4a51f46946f6493ba3be04a42ec85cd066a0b6c183893b034e276c1188e18a51b075418f928b84b209225b9c1a71ab924ee16d893b03422dcc2368d5696e7132c09485cd0bae4a2a49dc12909962dcc2e685d71692058449d81b716f21334945c48516e1477e09481a101a6032c2ec85cd0bae35248d281a7060e362c6c991df251212cc6c783d51b1a121401b846d04ae360c18f8baaa5132dcc93ac3371769477e0d38d9323be04a48d28d8b03423524042819301a6032c03192751b2e16542cd92891b06095c129803704b20f546c784b317d60abc6c280df050e0a9a944c129234a362c0d08d49063e2e5409491a51b160a3406992751b2e16542cd81a71b26477c0da92891b0a0d646c45289834235240428193018e032c03180df054e096412f825b19e246646b15275834e04a48d28d8b0bb2173418381a11a92175c93a8d83063e2d2443d8131090a2eaa93ac1a71b2604a48d28d8b052a477c0d08d49010a064c06980cb00c6095c129803703b209641ea8d631b1e12cc5f58d8906b2361406f927480f7018c03d528780ba0472942c0630452010403a5283863e0cea940d1bb0d4547f606581cf03aa47f293fc46109ce136a93ecdaf247e360293dc5991b8d485e90b8d4ca4f3018c03b5277851a0a0c6da5275846643ca0c4c03d007e33c40c48d10a4e7018c0218076a4e30a546d7526f81a6032c0318d7507aa35cc1ae846d073d44de920926d1ac9089606980cf019637a41ea8de7006e0d742369137044949b606790e2a1cf0b5c06790e6a4d7149c10f5169867e166c1a782bca213018c8b4870b0d1a084c00a8007221145a603186410cda45a2934c40f21d1456e8ad8216a4cf030419f86570e661ada932c2311bdd498e1a78259056949869278ce8a4bf102c69c525d8802102c6fe525b9b6a0b6c6975259a2be19e2890d1f7171d446600d80c12232189a34ec70b0d3935a66b491211b31495e92b8d60a47f076491f5257863e36ba92ac3d51b7549360cb808524991b0e3a086c2a4a7076413e52518d761b42927c08b04d2094a926c33b02d21ae4385867ca3234644060524b80b209b4924c1d90401491e32980c0a2370c7c060911b02d149161ac8314a487366418f8db4a483023c89c523f811e099c12a523d86a60c1a8a0c1d7228148e603180d9247148ee0a68d18a473026c03b9237a376192291ac31f049112e621584cd097148ce2668c8ca45703bc915523183560d22915c1a121b2009c01990f5011a17642e6911724560c1a917c427088548b6043824896632cc41918bc0a4570af406a821f24531634913c6170b5948961918a78a447185c12b827ea4430c8c1948b8ea43f01ac02890dca43b1b9490dc6bb0c9d193634e870b0c99486601e804119d6485e6a3921581d209c415a49438646250a909c08b01d209c48cc48a3a22e3532430c8a310c22c0c087891e9147228c086811112c9228e45181131041484606090efa1de01da907c0c7019e4582906c363073d434e213849921a518d631a86eea41742d427652098466351a903d2071785443e0d29117221e44b4019801f224a080237fc7550dfd481e1918b328e8f1d243a352058cb20302901cd5321ea34d2900cd3323ff43d46a846e98eaa1ba28fec2571b3d47de1a791f7178547ee2d08bc0a2f3019c87b821322f2352a8fcc3531aa147de5c18337180147d62cd8590a3e737a42048df0a3e3023412951ef83560d328f6c04300f143d60d490f4831302340c451eb811a00f401f8cfb1a36062607d818902ed47a60739146a3cf352c2b18d5889bf137c65f51e58c2e10548ea51e385060a146c15163882a13828a1c0651b52368c8b1819d228547861b1801aa3bf102c6c651dd8466358a8edc0e52319476607d910ea1d7031c06590eaa3af0c9c53e51d58b6a165287cc06d035e43e28e9c5910b32166c1fd82a6a3a30d5407581c28d2b)) (q (ReplayFast.packedGroup 6 0x18c8d5927101824a640d381a30cae1ccc35b86550e821b2c32987530d2e19dc0678161256e089467e926325164aa412c824924de074c69452a981a6031c06586190c2e02ac058802300b60f541f7528b8bae1734242929f21d233a2931d24124e2438c875c2d7068133f62eb85cd090a024c0be929f21d23432112c0cf018e064c33681a1248245241129265235649c403180c12532068c0d392b724c619543a086cb0ca61d4c34b80d30196186430b92a725724aac94592ad24de09648758cfd25520fd2937c1a10cda49048a48249049a074c6c08d7d0ac649ba95cc0cf0cda08948d59241254e031c30b809304fe4ae40dc82b4a57306843369241229249940c98063235649c406086570e661adc0e3834f06794ade2eb85cd090a34b48748da8a53349948d5866d01a6033c0659299251f4a3c1ea52b587ae0f42959c14d00ed4ac61eb841aa55f053409a528b9a5a33a469490eb03a64a2a956c0d3018e032c1e880ad1a0212cc68352ab8cda49048d5927124ca08940d091490326031c067805f00ae33cc9318cfca5530d9c1ea52a78baa17340eb853d043d4a9629392a384460ad416b834f0675498e03180c10cae1ccc35b86550e821b2c32987530d2e0d7c1d08527043e088c0e782d70492498c19d52a18042087a94fcd411a46341c07b817d02d14a762eb84cb0b9a12145da8bab09664a6e2368d3aa53319b492081a1252f481c8f38d60a52b158c1e552938326068c0d38d2d1b5211b4948c4b309a949c61469270a51f19543a086cb06ba00dc031926b074149ee16b821ca4cb46ac92ec40d07fe38528d5c0d3019601c48d5840507fe381c1ea8367075d46ae8d580d30b2a166c2cc8527034219b492091490326032c031925d24ca49ec1d283a108da0d741b183d5034634ea93dd1490326034c06586cb0d9a1d0439986550cd603041468d4b1b4e068c20e8d2d07ae03dc23683d10272369419c926d89662ed2932c0630196034c0c9866d248206848a485990a4e46ac92e85950b36069c6d48e0f051a108406084e70cb6494403183a5074211841b184db251d497637186e50e821aec365865b074203041ae8363051a49561ea8da4a357089433681a12356354c89a8d50a357089406985950b36166429381a10cda49048a481930196018c90481a51bd6068c69a80f708da0e9436386c90ea21d4c36f8677083a10841eb84e707a2372c6f48359096646ac0e35209834e06946f6516da26a37726e2d1bb0dc508961128dc5034a36d26e2c22501a6185c6e2916d23aa371a6e2c2251b8a36e28c2c563049e093400a833302d1452e146831f002e00640b783c3049d37160d0866d248245241128d99051a064c03180c10caa1d0436580d3019637148a583a106ba0d8c92a514b81a6149c294927aa26f00dc10e50e988da2eaa112c0d30c2e475411250e784720cfe0319184844b068433692412292064c0318cf921f60cfc0d38d531be2367c6f681a324ca34d406080f70ca608943a984b30cee0c6c0b7433fa4ba19b49208cf921f6439c93281a10cda49048a48cf921f6064c03180c10cae1ccc35b81a324ba0cf419f8d2d063e349a19fc1a10cda49048a48cf921f6064c03180c10cae1ccc35b925d067e0b5c19e86510ea21a7c31c81a321ce185c874913724da0104119827b054601d489d814d23d2344a874c1a10cda49048a48193063e481c121926d2412452a873c1a10cda49048a4819300c636bc92b81a71c3643a406086510cae1d44399869f0d6e0cec873823304b60a8a92ec063034219b467c924121f60d4492e528f81a6032c0318e0907aa37fc1ae83a0a4cb103c932526784b629fa932c40d034e37fa92ed2412292064c0d38d531bda068c92e8d35018203dc32987530cee08942599292844b064c92e80c10caa1d04365822505ae379c930c46d2365459e3a09166a4bf453470184051c19477e6f681b11a6945e632880c0a27b185c2da50fba4ee0a1c6cf466d834619b26b6d1491a9607541034d379a6e0a4c14a8d8a9a6f365c1488df097cf03045b9c6510ea218e403c4a0986322ed249dcda509663202336c1a70cda06840c980cb00c6349c6958d41010a24ec92f8a091a5a095c0ec8d2904522dcc6a2829317ce081c06f80d924c234ba5f3c52b1a852dce33681a11a4e069c6a080cb01a6282469682571a560764694822924be24ec042819300c616642938bb1040e0a448d28d34840f081c10a4a098cda069c6a0925f1a5624ec0d08d27010a064c069806305162dcc6a285990a4e282410a868d0e1619640608bb181c234f25b9c66d1a560a2c0d38d4124be06846938b731a7612cc2b1831b17612dce49d81a11a4e02140c980d30196018c1e883d51a720f5c01a802306ba0d9c2988d3700860e8436386c90d961d443a987410d7e189c32a83790036030421e80f501b23434674818b023d28261188d429277032c0e781d504ae34b2336c5d90b9a04a48ef893b0cda0cd41838a0905b635b45b982910326018c5f381d104261a243a086b5067d28268ef893b0cda0b6c09485d90b9a0cd41838d6d16e60a4403180df141243ec0d38e1b010a0a4489e8da9063e273a89ec19301a6032c12b8253006e09641ea90f30812382287dc06305220b6c6b680df14122dcc04281a10326032c5a490fb081e499a87dd0fb24ae) (q (ReplayFast.packedGroup 6 0x1a2435b90e700de4b146f492d5a22e33e2962ce071c1a185c18f87d901aa03bc2d88dbb239716845e250e7851e08946c790e71bd20d341a482d711b5439e6c781d5051e0664042831f04920cac19e4b7380c6023c89c82571b1e07641498b72a1af057420b48db80c643dc1168dd306a636ea0aed0d702ba024420983d107aa37fc1eb835d1c1e0ffc07085950b32166c293841d20fa059a0b1c0df080a439a0aed0d71c12383c1fe80e1044a018c0b185950b3605746d488db0176065c8a78ded069a0d2488b82d705f20d3c6e08d93214f08b415490a721ed236e2cc852721ae382446d8ded239637fc6fac3fd00c60d8c1d048db8b32149c1fe80e1010a018c14680c10ca619543a987410cee1a5c365914b1bfe059e03183a082bb16542cd90d71c1e03840b38085044a018c30b808f2272094c12b8d9304b200a40ec80d51afa0ac41148dc105020a1487880a302ba236a0b1d0d71c12383c06680c91bfe0d8c9628ded02c636a46fa92cba596453a969d0f70d0a18bc963c7510a4e1a7c96385909beb08941a490d71c120d8c1fe80e102ce021403191cb0742149c2c8859b1bea0a0c6e092cf86a637726fac3fd0182194432987510ea61b7c34b8df4a39738241fe80e1010a018c36587410caa030414192c882c708941a682d71c1e038404280632272095c6c981cf03b235f4114804100f218e43a886230036058c8e552c5a1ae37fc1b180c9019a0ff40708167010a018c0cb866d1b520a3406086510ca619543a887530e821b7c34b86cb0742149c2c8859b1beb10741eb83bf07b20f6c1268df51a0e463e12c918e8cdb018c89c82571b260764148866d1af94b0e06f80d919e94aee12e8248a23b0f441ea83d706ba447294ec0c10ca21d4492ac6df083947861168206a1af089430c861724aa165486b809107a247841ea50d7a4aa165486b84b31bd2445c89e525582ce435c25984131bf24b0c94e50d7844a186430b90d70122104c1e883d50b2a47860158367258a035286bd0d7051a4aec259819902ce0214031928b1c0e03dc07084010182194432986550ea21d4c3a086df0cee1a5c365816925a6381c20080cd01a203246fc926b24aa092286bc4b30332021486b91e10122104c01583d4a57701b40b382250c32185c8f0828d25764b3a962d2c507f14b3e2598199010a018c70380e10802030432886550ea21d0436f86cb259e4b4e2ca85990b36149c6fc92d1880203840318421099a0e92967c0850966381c070819900c6100406086550e821b2c32987530d2e19dc0368225019a03246fc926b049249540b480f1002e4b361cf92bd88c20512935c063039e00640ea83a124d6363a92ac17b0c32185c12c9255015602c402d83eea4ab186430b83f51a0202645cf51e18966066404290d725824af46d150d79c0e1004931416782ca059c92a91e11bda435c6ee52c78b360aa292ac61724aa024420983d10c320f541b383f900564b1a95fc25b2379495692a84b31bd2435c6e9525589660c7c95f8029004a00ac068825724a94b2e8dc8ddca397383c04283fd259636a414591caa597383c1fe8085239e4b2688b8dc0a3c3021418f8da9011e44e496082571b2638240e781d9052235f40208e0f00c603841fe80c10ca61d4c31391e11bfd4b1e112859501aa4b1607485b4a58737a48dc8dd2a57f12cc18f92bf1b4637e4960c08f04ae00dc20983d4a57f0c7c0b292bd881612cc04282250c32185c93192bb8122104c1e883d506ce0fe495cc0e701a9498e0318da51c0e023c89c80e124c54ade2a08598a4df095c6d3511d810a038488e526384ae363c0ec829116e735d4336c0c1045201045b94225834208940708d5b0cda08940708dfca26f386c2368d449763175c2e6848524c519b62eb81a70b9a068c24281a5044a038433692411762369c89b8deb1c1e0c7c8b5c46d175144de11280d3034e038406c80cb00e2383c68284b31c0e0f441f283ae844b06841128d57044a068433692412292064c0319137034606940d3926f22d6030432987530cee4ab669c8da31bce03dc18f816ea557100c6fe52a9a26a3672953c063001201da94cc31f17694a4e32d80c0a26f08940d0866d248245240c980d3019e032c03181a5034e379c937916b0182195c39986b7226d4a3e18f856306660932945cd41096634ea89bd2411b460c7c6ff84b31bf20d041ea82d7226d49be937828d1bcd49be9208da2a4cb0ff470a51df8e8218a28d5d27123bd45ae6ff84011bf908960d0866d248245240c98063235649941128d611a964a6414780c0844b45ac11291ab0cda49042e685d7034a069c9048d9f1be249bc69a848508da37a42b184b318ad477e6cf828f1be145ae11292652356068433692412292064c0318129035e477c6cf8df1051e030432987530daa49bc8b58de8a4df06843369241229249940c98063044a46ac6f88d9f051e030406980cf01964a3a931cd2d1b5233f62368c5a844b49948d581a10cda49048a48193019e018c93880c10ca6195432b87530e821ccc33b86970d961c2494c81a3034e13541128cfd02d24adc00a80f501ee09246868259254e47a4694826319d133f60d381a30cda490406980cb00c60c7c9498d2d1b52369423683d506ba0e7a26acbb5063e34b46d4846d09a908960bd81a10cda49048a492650326) (ReplayFast.packedGroup 6 0x36bc04791391b2e0cd469b8197010a018c06086510ea218e493e8dc722ff08b4047806300f200f40208d0b22fe360293ec6550e821a246d7808f2272365c19a8d37044a018c93e822903a2095c109802900660b5c16d81431a8918ae0cb8085044a105427084e706a249042ca8da32596166c31586c70ea21b7c2108da6a5974a3c6fc92c987fa37f2947c40507fe381a906c28705223612840c61723a92dce0318d8d1b4636e404787cb84ae08b40e782148c57089420a84e508c2018c906926286a310548cc433d85b646ca0aec15d067a0d446ff862b251e1f2c6f692cb1c364204147840d010a018c0ea8b730a624b3c10347cba51e02140cb831f1c361f2c6e08e0f21d7185c2d085b117891f2e70d8dff081a0a3c03180c10caa1d0436586890f9601bc32b87330d6e4b240b3852721d6088a964c09106ba0f5406492e48f97386c1478dff081a089403185d50b9a364c2a281d50a6208643e583a505ae0b6c23081491a8118ae0ae833d1c360d446ff840d010a36a496b862b1bda065c96452cf845a3702964c0910cd90d4619e8351251f0384707516d8a8a35f62988bba86a3057419e8e1b1c120d446f6862b1b52158c6be90819b2645b467c4d7d867a2dcc6e0822d148d2dce11292cf069118ae1128063011e44e48808d9304ae0d341a482590526073c0ec82d7069e35f411482130d0a1d4434f82a325910d460ae833d1c3610240428063032e0a5406086530ea619dc34b8351248236a42b1831f251e093c00a816886a3057419e8e1b081202140cb8063052a030432987530d2e364c1a88da90ac60c7c0ea824e86a30cf46c9815d1c361024042819700c60a54060862b1b8208b41a8859f1c310d4614a80c10ca21d4434f8351055118ae04786530ea6189c32887510c8a0cf40428063249e094c12b8d0704b2073c01e83bba5c6026c1dd815f82be006a19ec15d16e618ac840833d25de038496a8deaa5df18ac0ae8b7321020cf46f8828f24d2066404280630182194432a86590ea21d0438586df0d961cd49778cf91b6a379c6f585898b420d042c452ef82ba49a404281990c562dcc840833d1be20a3c03180c10caa1d0436586510ea21b7c18d92f317864bbc1a0c09100c64bd42be8340a5eb024403192f4a5e737ac871d1351bad0d06210841d099a0f5c1cf835d07a50cf60cc8085063e0cf44f8807310f50cf6146823f24d2018c06086510caa195c3a887410e661b7c36586b706824bcc19e92f70c2e16c48718dbea5ef2f0c048926900c6185c2d88bc50afa16846dc92f582ce0e941ae84cd25634ac41e952f3a4d20a3403180c10cae1ccc35b86171b8e16c419e90e3978a0a7c4f84341a4d2018c06086590e161cd432b87330d6e01bc97a8341067a0b5c1a792f300de185c2c5859b057a03a4871827f056d4bd693480630182195c39986b700de380c70a8341067a0b5c1a7913125e7149c111513180c6030432a87410d9619443a886df0122059c968835d0b360f5406482bca103420489892f181be03846f591171b7d44c6315815d210217342ea854524d2066404292f1226237c4979853106362efa979cd8b236b46d46c451319bce36348988db8a5e3057431590811be217342ea854506362efc97692efa22e379a976c531222e362a975cde706924ba61a98dd0a5b708948f6cd8b25b60d2288ec2d7069942060ae85cd16e617542a2862b0332021418f828d223a2efc84080e123d942065e185cd0baa15145df857d178a185c2d8926900c6030432886570ea21ccc36f86b706820cf41a787d50122089430c861721020f441ea80d525cf0d9c07483f8a10317342ea8545177e49a406490810a624b9c6c85081a1023632973cbc30afa089496fc42109ce072a88ed11d01c2385288ecd97051a17342ea854524d2018c06086570e661adc5df83412103083c4f8462b82ba4204315924125aa367a315c62b02ba42046f88b73044a4b5c88e8d3705120a4c1a48d8525b70d4c6c4511d8122095c01b83d307ae076412982590b9a17542a292690332021403180c10ca21d4432292e325b60f94927911ca3db36442988dfc9be344546f8462ba10205749348199010a018c6d78d831b3e0a4c96b862b0cd208941a682d7228634b48dc8d9ca23b186430b83f90b6202a496f816117862efc2be8bc49bef018c6cb8dc71bee08b48f6508196e6057496b90812482368c92092710122369c8e580c92239472e9208da724d202140cc806324e2030432b87330d6e36bc30b831925ca16c48e58d98a5cb4904938833d069e185c970c5ad05794b5e06f80d901c2369c6df924f1a0942060ae83351a6e17345b985d50a8a02449348199010a018c30b80c10ca21d44322908125ae094c12b8259006e07641e983d725c205845e18bbf0afa2f142d8924f25b64b8e01e809ea5c30f5c12c8063018219443a886450b9a17542a2861701424b6c92780a90b624b7e4cc899525bb15f44c852db99e233fc67792d98a6208a419f52d782ba17342ea85451b46360c2988319177d42060488085044a36bc129825704b200dc0ec83d31b020f5c8408041013e342a962c3591ba5439e70685d50b9a439a898c22d2261439e2a290d7a3462efa5b9c4b31c0e03840ae8e0d24d20664042822500c6435c5b98da5051e030432986550cae1d4c3a087330d2e)))) (q (q (ReplayFast.packedGroup 6 0x44d612e815f233237c4206815d044a138427384e508c202140318363073e1b1c36587510e821b7c32a841b077e2f0c5e0c16501820a4c96d415f84ba057430b84151be2057c6f38dfd178236e42d88cf90b4236341168a4a9783089412e92eb02bf09740ae84151be217542e6815f1bd62f046df8cf91b2215142988dd7845a290a5e0c22504ba057c6f5834906a6375a0afc25d02ba10546f884110c2e057c89a85b1254233e46f48db50ac6168418d8bc0a543057420a8617226a16c412e8df102be0a3c20883fb010a056c03185d50b9a1514655856323da03040b28bc2995708940318dbb1b1e468c1168caaa3db19543a086cb0ca21d4436f806306c637d41cf853108c2361426d85a1254144d612e815d082247b49548de9226a374a954d2a904ba057420a8df122da057a954c31b02bd47b612e815d02be104411292a923da37a41a483531ba547b60ae84150b9a17542a2825d1be208942b18bbb0a6247b2954c25d02ba10546f8815f051e10441fd8085044a018c0b280c10caa1d04365868925b607542988df5043244746f4415f82ba105412e815f2552490467c8d9ea553057420a861702be16c412e8df108220fec066815b0baa17342a28c7f04a609641dd8165230b2efc29890eb1b090eee86b808500c60eec6dd8d8f045a168487850d785120a4c6c24c7f80c601c46cc8d83045a14c463f415f84ba057c92092a91b3d057e12e815d082a37c420885d50b9a15140af90d7230a4aac92791171b3d4aae12e911719f5461630c861701260f6c1fa8b9e82bf09740ae83fb010a08940b28161230a0cd40af924f1b3e0d241a98d9c82bf09740ae84151be210441fd8cf302be33c28c2c25d02ba10546f8841107f636946c7815f8526057a19ac03d06c60f6c04e86490c8e1d043a986cb0dc21f2a12ec25d01c237f40ae825d01b20384682808b01be36fc947831f01ae0894038918509c24a9419a83d107ca13c41d652a580de03528c2c15d0822461219ad1991c0e38542b18334a51f34149278da6a30b097407080d901be057492e8e071b7e34149278da7063e45b62b18bc2a29b19dc34b9184866b17542e6916d1b2109760ae822504ba10442708335229a07346fe91d58c2e100c8ea8e02a29b0cd40ae822504ba10442708617081a0ffc70a91d5039b02441ea836700560f4430b80d501d2073219ac25d0122057420883d5044a13841e883d706ba13942308335051a02140cb8063018219443a886df0caa1d04365914d09ce106c6fe425d84ba4a3c6fc825d251e4b2212ec335051a065c04280630182194c3a986770d2e097495291851bf14a9612e8335051a02140cb8063018219443a886df02ba49ac701822509c2139c6fe85950b36108293fc4e7083549ae20a8e0284bb0cd41468085032e018c06086550e821b2c3298753063e0574112825d09ca11841cf86970cee021400b801902d2439e199824884bb0cd41468085032e018c06086530ea619dc34b927f230a439c03786550e821b2c18f8e0724d6092412c92a504ba36ea952c0c900de02140cb80630182195c39986b70caa1d0436586530ea619dc32887510dbe4aac9528166a5570324042801702d205ec15c859b25424292873d27f0af60cd41468085032e018c06086530ea61a5c33b831f21ce461618f828d032e02148c2527f866a0a34042819700c6030432887510dbe057411292ab24fe383420a859509c2166c70392a189ce108293fc06f066a0a34042819700c6030432a87410d96194c3a986970cee19443a886df063e0574112914b24fe37d43e5839f0a4e0f5c1df83db08c24a843e7824d09ca09640648415015e342a955c15d0baa17349558e0d082a4ada955c335051a02140cb8063018219543a086cb0ca61d4c34b86770ca21d4436f831f02ba452c93f822500c61f2c1cf83bf08c2093c27281d5082a365a93fc22500c64b5c92ec4151c291f2e031839f24fe106a19ac15d066a1f2c97792c124ba4aac70152ef9b460ffc6d347cb882202441ea803704ae1f2a8a6c063073d1f2e112841109c2139c04883d506ba0f441eb8da325aa1b1c3a886df0836369a19ac335229a0cd414a819702ba021403180c10ca2195432b87510e821ccc36f86cb0d6e1f2c9208da51b4645a6920806306c64b548b48da71b321684210927f073d4b56112806325ad45a61b1924100de0a5403180c91b4e37d41cf852708c2136c273822308420b5c8b447cb866a0a540cb862b02be1f2c0cb80851b1a0a5403180c1011e094c12b8259039e076432887510d3e19fc14a8db91ae608b402081f906520a8a3e5c08f052a02140cb8063018219543a086890776363c8d187cb1b750eee042806301820eec96a8d84a5af1394230839ea5ab023c32887510c72018c12b81d91ac6010411980788777023c03180c10caa1d0436585311bea095c6df81cf23c1057e047808500c6030491f924f04a6095c12c81cf02be0eec6fc4cef81de03521ddc6530ea6189c32887510c8a02140318d7319fe01041dd415f810a018c06086530ea6189c32887510c8a33bc02092cf1b1e33c41b1815ea59f018c2988229040d33be32987530c4e19443a88645010a018c6ba8cef06c600f40afc15f013518ae14a8085032e018c06086550e821b2c6d28d831b4614c46fa8da6866b05743158e0d24ca) (ReplayFast.packedGroup 6 0x21403185cd0bae38640608359057a1634111821f05da075c24287ef23da0a3469a8def22b635ba8f6cdad1a5a35948adc46d046e288270cc2250ca2057c3a885270dbe16442cd842109ce0d640e547ef9bda0a346d4415f8caa1d0436586530ea619dc6fa816702be37a2015d11700551fb68ad80c083f30a2c87b402b805637ac01581f907f646641cdcdfd081a38520fcc02b1b22065c042806303f2466469b839b018119fe0ae82250fdd0e6e69b815d044a17542e685450fda2f0432987530d2e19dc0cb815d010a38620fcc197005605740428063019a0e6c69b80c10ca21d4432286390cfe36445da831f1b4e4a3c91f825704a600f46bc80210066073c12c8229250a07e404d810d02f604746904e19a4fa0c7c0ea8cffa1ce05b21cdc1970056021403184131c0e36446fe83630522030432a87410d960e8419fc52d1c2500ae1cd833f1b1600ac0ae8cff233237c46f385d50b9a386267fc15d010a10542088de71be237a429883631bea37cc5d7c6c90f971d4c36a433f867e0e6e1fd83ff08064664701433f80560cfc8cc8d3707351b4604780d4873708942728461233202140cb8063018219543a086cb09aa194c3a986d50d2e19dc32887510dbe18e427084e71b1a380c20d83d7073637e4315c09107a10e6e0ae808507360f6c94a8cff249e368a26ac0630da10cfe0cb802b02ba02140318415082234dc06086510ca619543a887530e821b7c36a86cb067e36346c78d9706c647b43e5433f810a065c03180c10ca61d4c36a86970cee19443a886390b9a10542ea8545082203440ae833f1bf213541cd83c4867f02140cb8063018219543a086cb0ca61d4c33b815d044a0cfc18f816f175e03c400b80f70a620e7c95e8d44867f02140cb8063018219543a086cb24fa18ac298923f067e37d41148d74a55710046ff47ef8fde33ba3f6c5d50b9a380c2a28c81176a32143f6857d063e321c9318da2a51b018c06086510ea218e403c8007040d498e047825324370ac406a518581de0712015c02b141328246f34df3a52a0f146cf83db249e33ea504c15d1411135614880c9019a02141eb83d907b637cc67f924f00b6368c94680ae8737065c04280630012452c03c8da3045248fc6b9402b82ba17542e684d5233215140158d8b178237c2015c4d5233234dc1ff8085044a018c0cb80c10caa1d0436586d101de0e6c04883d5005603521cdc6550e821b2c32987530daa17342ea854507fe0574042839b02ce46148d18531078a47b694a83db1b06493c67851858caa1d0436583ff02ba17342ea85450736059c6cb90eb8a5a387a1cdc39b19011b461cf83a506ba0d8c95091a31c1913560ae85d50b9a13546f68d8b03321b446f88e198a8a2f062988c808da30ffc0ae808500c6104c6f483630da237d42968dee8da31b2436587530e821b5432a83c501820f6c145866d99f6493c6cf44d587fe02141128063032e1b4469b8417018219443a886df1c32118426a80d1019a05145e0803509ce4ac226ac085032e018c06086570e661c24066815d09aa44dc336923f04ae11b469481cf259e34aa70cc6550e821b2c32987530cee19443a886df032e032406683ff02ba02141128063073e0d7400b83d302d60f5c0bd841b1a87139c0e246d1832e034406683ff010a089403186d108c2350c060828d0522364c6c1846d04ae34ac01981449a871b44230841307fe089432886530caa1d443a987410dbe19dc365815f02ce149c2c8859b084209742738bc1819203442ec85cd0292072c1ac82fe8da3104c0cb80cd07fe02140318bc101820a3414892631b060d8c9278253073e33c412c86d107b6486c9714bc180c6194c32a87530e8219dc365815f073d097612e852d1b2611b4695425d9c3211b46a1415f832e0574042801706c605bc18f926282bb0974978815f02ba37f20afc15d02be0974875918523da33e45e051eda22e2f028c2c2250c2e16546f3834925d216d2875c15d04ba43ac6f88bc1222e44d630b85b11b1a36e411685a114952f060ae825d1bcd0f36060915d026905760af825d17820f340ae908119f237aa0aec3cd1782057c12e815d010a018c8758df1081a44d486b86cb0e82195406081650b9a17542a28d910a622efa875c15f23310f365e0815d044a057c27084e709ca118412e808500c60ffc1e6924120fa37c467c8d9f1b6a0a3c2d084210dca1aec32d80c102ca43aa1e6c3ff17820574112815f09c2139c272846104ba021403192ab1be2435c8c28165018247b41e651858b9a17542a29184a557018c83e458f8d8e1b3c3a8870b0dbe1a3421082150b36149c2c74bc184ba2f0495592f2a5ab0be41a652ab844a05740af84e1039a097495591171bd14aae12e806302be057411284e508c213842738bc120fa37c41ff808506c60e7c36386cb0ea21d0436f865508360f6c1df92ab018205943e792b781de4a92955d241051e33cc40280e9254941f61ff85950b32166c293907c978309745e092a9a22e37aa89ac40d044a13942308063226a0d741b192a123460e92950c09107a944d620692d4978309740af91991be24bb4031815f02ba0894272846109c2139c12e91991be244d41e6840d0b9a17542a2808517822efa83ec3a520fa10821e6c40d0ca219543a887410dbe1b2c20d839f074a0f5c1ae83cd2345)) (q (ReplayFast.packedGroup 6 0x420487d84151b3a379c6d180c1063e194c3a986770d2e05bc00a92ba89ab00ac30b85b509a91b5e39e872289ab057c0b68595005605740428063019a10546ce8d8d1bce0a4411680c10ca219543a887410d3e1a2426a85270b22166c87882a904b24a2412982d721ee368a26acd8d00c645dc5b9416d805636e20afc02b02ba17542e6861702da16c40af8cf9222a15141dd8bc11b09057e015861702da16c40ae84d5248231fc0af8197077637c20afc16d09aa49048d5815d0056185c2d88c7f02be021403180c10ca2194c3a887530dbe1b5436b8df11b3e16843f787e9083a4ad46f446d782da135492091ab010a018c06086530ea61a5c33b86510ea218e40ae802b0c2e16c463f86d7063e2eca26ac02b0c2e05b42d8815f02ba02140318d3709aa03040cb8df1077636d226acd370c2e16c411286510caa1d443a086390d961a2426a846109ca315c1dd913700da118411280631b2e44dc1168079000e084c16b814898af17342ea85451b0a2f046e3416d805642040afc02b02ba185c0b6924102be33e42d88c7f18ae065c6ce8df11b3e10442d08de90ac6320a62bc15d005605b4920815f19f2185c2d88c7f2356021403180c10ca2194c3a887530c7219dc34b8c5706362ece0ae808500c605bc5d98005002a01e414e824898ff490c5da4c578c2e16c46cc86d79b5e0eee2d08c8682bf05b4112841502be367496a914e82bf104c20a816d248200ac0ae822500c617342eb815f06920d341a782d705d20be424283bb0dae0a0c46d8c57048a2ea236bc02b010a018c06086550e821b2c33486d711b637748a3929a91b737042368d2e877736a46d28d2d06c6450c236866f24a20e7a0afc413005602140318617077649dc0af43bb882605b4920802b010a018c30b8d9f1b320a1c0af416d805605740ad85d50b9a185c0b685b10a8a236c1dd8197033237c464385a11b6a36146e08c7f0a62104463e8563195531fe0318d851ad2438c29882290c5d0eee015816d11b60214112806301820eec32a87410d1231fc1a6911505ae47348da4c7f805605b446d83bb047e00ac46d815d18fe36cc94c8d8a9b67021403180c10ca61d4c33b86510ea218e40ae815b045a4a3403c8531000a37c492b816e98ff4a646da48db9a6e435c88a43bb8c2e00ac066815b02da31fc129825703b20a0412c8037010a018c06086510ea218e436f88db1b660eec8bf8d969b670f4c1eb83e5083a16846fb4c7f8b9a17542a286170b6231fc6d748db9b0a35a496c8dc682db00ac1128063082a05b405d81991b3a364c6e08349069a08b41a782d70c7a4b4c6d4463d819a095c12981cf04b244aa0b6c41500560214112806302da0d3416b863d1b263704116828501824724873463d805618f411f88db23c60a2c6c248db8c7a08940b6834d05ae0d241a784130056021403180c10caa1d0436586891b66451c46d8d8ea28f021403180c10caa1d0436586530ea61b540ae83631bea0f2c293907da3a6090c5da4db380c636ec1b1839f1b6611b48dc8d2e8c7b08940b68349069e104c066802b010a018c83e825704a600cc0ec825921ce451c1428d8f1ac6010411980790c7218f43a887410d8e1a8c6fa82ab22b7149c8fa514781a200ac11280631b0a36ec6b48363008208a403c86390ea21b1c1cf846108da051469750e7819a08941a4834f20fa094c12c841300c6030432a87410d961a2487191d321e6149c1168df51b1d438e112834d05ae03346c28d69045245ba83ec0631b32360c142822d01824a349638650839b0c7c4f2416d88260334015808500c607340b6825703b241f46c58db51ade0a14116804117cd41f6015808500c6185c906815f8182057c29385b50b21073620980c9019a00ac042806324ee0304328815f0ea2149c36f85910b3610746f783d71b1637a46da83db07b208b48788cfb231e37920b6c0c9005602140318d991b3e360c143822d01824a3432885270ea2164431c869f0b3601e4152803d007e096467991471a2500ae112802b02ce37f40b383fb080a102c7078e07039a13820b3c3fb07fe0ff495584e1039a37e2015c1670056065c954402b82ce00ac871816c9c331054707416d82ce00ac920815d00c602146f5816d1b4d37ce27284e11413129c24047e1844a018c27284e108c2139c83e467f87b61f820b3c02b02ce01bc33f4167a22e059a3f7c36325291b5e1cf801706c604e469d416794121fbc015815d010a08940318167032e06546ce8df11a6a10446f483631be61b5c3a086cb1c31059e01592410fde46ac0ae808500c6030487386530ea61b540b38ded1be210446f483631be5059e01592410fde46ac04280630182195c39986b70caa1d0436586530ea61a5c33b90e7019201bc0ae915b063e05bc00b801502ce092429382592545456e9208da90822195c39986b70caa1d0436586510ea21b7c920927d22d23692873c7ef00560574042822500c6030432a87410d96439c8ad8e199c32372a8adc4cb0b9a175c2428cfd1a69439e064815d2532472c0154e1980de0bb410e82230066149c0a5846107491fbe015924102ba021403184151b3a1fbc6f38da302db0c7c14680c10ca61d4c33b869702da05bc00a90e69b3b065c0cc8dec8fdf1fbc01592411b3a372c6f7c15d25311fbe2098415019200ac920806f02ba) (q (ReplayFast.packedGroup 6 0x8940bc803304ae49c4078803502ea05ec07083fb0056481c03187e9082e0f4c1eb833d02ce2ec404380c10ca21d4432286df083a2ed412180a1190215f41a0d12d1a150cf62e685d50a8a386c6c98d410a6218920b3d27101c2481c03181671766021c06086510caa1d443a086df0d96106c1a084cd1a8a0cf46cb4bb39b5e14c46c141678b9a17542a2927101c2018c33f808702cd19fe6c18d2d0c4b0b6c5c0425d81c20fec064802b240e018c6b0829504ba49048a48d4b23ce10443f480c10cae1ccc35b831725c909760158d61052a03841fd92070baa17342a28d490a6218948f3841104ba3202312c02b00c648fc9278d4719d608a4312425d805635846a485310b9a17542a2829501c20fec03187e9082e35743ff81678182194432a87510e821b7c36592f480ef00ac11283c302ce354c0468179004e33bc01592031aa60234112817901f6346c0a691eb00c60fec20984151bd237b46f3836300ed059e015822504ba2ecc12e8167005619fc63e91988cff186430b808d0116024467583f50cfe356263ec225256d09760b3802b0b9a175c20a8cfd04ba356c70c90f518fa34f267ec02b082a1fa41fd80d1019a0f0c112806318fe355c043828d21ea05e40608d3901e203ec32a8d1d0e82053433481331bde0b6c6c6425d8056105420981670b9a175c12e8d591c1243d469d8c7d890a33f212ec25d248200ac20a87e907f6034406683c3044a018c63e90f502f200cc07880fb043e149c6fa80730d9a0a343998da91a5a344c3358db388da4aba63ec08904ba490401584150fd20fec06480cd07860a5c0318d4b051a0e6c03980c107ae0f641ed85270ca2355467585910ea2016c0578639055e357c90c9217046e01e212ec02b082a1fa420983fb019a0f0c112825d1b1e315c6ac8e090522021c63e425d805610543f483fb019a08946d990f502f200cc12b825d051a429e1488d8284bb0d8c04483c300c601cc06086550e821b2c12e839e9b6700ac20a87e907f60f0c6a4829100e60cfe2968d5e82cf0f0c015822502ce354c0468179004e33bc01592031aa60234112817901f6346c0a691eb240e018c1fd8413082a37a46f68db31bcd059e1e1802b044a0cfc0b38bb39ab61f860468179004e33ba0b3c3c3067e00ac11281670fc2355c04692b68fc30f0c19f919882cf0f0c19f85950b3616642938167051a021c015806307fe1f843f480c11766194432a87510e821b7c36592d1083a357470483d7011a0f421e1c02b044a03640708d05225a356a19fc02b082a1fa420983fb01a203340b3828d010e089403180c10caa1d04334833f1bde0f0c6ad8e1921ea05e469e80f101f637de23692af1a4137be015822500c6355c87a81791a7200cc07880fb1a3a053493d8132878700ac11280631766356470490f502f234ec07880fb08da4abc68f433f82ce021c146802b082a1fa41fd80630182194c3a98627082603341e18c831b220cfc70343c3810e00ac903822500c6355c6c68df902f207541e180f101f6006c01f8d1c990700ac20a87e908260fec0668225176635647048d8f18fb43d40bc8d3b01e20b6c9304167805608946418c7d2482369c6a58167011a4adc6e8c02b1a9643d4696808d044a05e407d8d13029a00fc90380630826105462b8da918fe36ce1e1807788da01dc6b4c39f1957447c31c4beb805608946a98d9f011a2faa63ed199190600ac0668413082a31f463f8c570fd20a4419f4c8381b20384947433f81120fec0158063018219543a086cb1766356c70c833f21ea45d469e4c7f805608946ab8beb1b4531f601582251a922fac6c14c57805608946ac8da517d745c40bc4bb3a40e0efc1cd47e98336067c6a090f51ab90e6e044806300e6030429386510b221d442cd925480e7018c04486311be900ae01580df01c236fc88b807282bb362c6f885d50b9a15146f3853118f901ce01580e101b2037c0ae8dbf1bd64a3c18f89e500560574039887882db018c853415fa5122faa015c02b02da057c1cd402b82da00ac0e6c3fb210105b6015815d0fd207345d98cf902da28aa31ec063045a18f25d9c1cd0fd2057c0158225069a2ecc1418c5705ae02146c882f9210234f46fe8e1901ee06549304c578fd22ecc1418225039a0d3416b8349069e057c0428063045a43dc34686850e161d4432c869f01820aa40cc859b1c3216525d9c1cd0fd2057c112834d05ae0d241a780631b4e023c89c910104ae364412c81cf045a0a1489541cd82be37ac6f781cd2482057c6d34b73a36e365a3f7c08f018219443a8869f0fda081c16b81cf2512095412c82a2839b1fbc3f4815f02ba36440e68dea8fdf1fa40af8d911b4e37ac148808f04ae094c0cb81cf04b21fba3f4c15f005636fa0afc02b02be0fec1ff91d489ab0c7c16d8b40839b08b40e6416d845a46d20afc15f005605b426a8cf9226a445226ac4d50056185c0b685b102be05743f447ef810a018c06086550e821a240ae822d21e649d410947e98776380a26ac02b0c2e05b42d8815d1b6a371c63f802b011e44e46c2823f052a065c0ae808500c6095c6b481cf0452081c642857d190d05b60af822502da0d3426a82e91ba113560158db9210208941a682d7010a018c20a8d8d1bfe08b41428199239e03048e48da282db057c015815d010a018c0b684d52482) (ReplayFast.packedGroup 6 0x1fa41cd80a11c31058e03b80d11a6e3434046822502f203ec07880330b9a43d412e85d71a3a37cc0688d3700ee343404690f504ba08940bc803301e203ec68e925f00c61f9406086550e8219a416c80d100ee34dc68690f50fca0234112817901e217642e6830704ba497c0b182dd23e2096433f47e58bae173424285d50a8a02247068d3b1c12468c23687e48cff08b42e685d50a8a018c89890f30a622efc19b87ec85bb36ec92d8d2f11b602248d941639a1a023487a825d044a05e401980f101f6347492f806302c619fc16e8dbb010e07548d191e09a3b095c6f74d0d8b9a17542a2802b1ac23524298802b1bae3532641cd391906347267ecd8f1a76347c1168c8385b60534884439b805608942e685d71be61fa212ec225225a4b0a0b1c363080a0224906808d044a05e407d80f121ea018c06086510ca619543a887530e8218e431386690d12058c12e82d99a5634448d892ae84bb0234112817901f603c487a806303aa006c01f8d151a1a08b416d90f682c70234112817901f643d46cc8d131a5a0e6c6c140d181a201dc84040d180ee00ac1128063019a03441fd841507861fa412e90f502f200cc07880fb04ae28240b18db91bf234e468e8089029a030432886550ea21d0431c8669234e04cc93d8d8c82c701dc066822504ba05e40198257141203ec87a802b082a1fa406882d9043e149c0b14a09a4ee43ec6cc416399fa384c6d38e071b7e021c0b147e18786018c6898d2d0d1700fc95942d9819a089403b825d02f200cc12b80fb01e243d401584150fd20f0c1fd8063241a348c04380c10ca21d4431c868b05b236ec6c78d3b0736347a345c3c31b2234f46908dbf073705348d342d986c60fec03b920d005610543f483c300c60334112825d02f200cc12b90f501e203ec6918087018219543a086cb0bb21734183920719fa320c1cf8527251241f446d425d805610543f483c307f60324066822500c635346ac8d5b1aae0a1c044839b00e603041eb83d907b6149c3288d5519d616443a8805b015e166c36f82590842474c273834f039501de0159207044a018c03b825d1aa6480c6f8808d02f247ac01a80fb1a36053416c8087051e158c6f483d507f610441e18ded033a484216ccbeb04bb01dc11286190c2e097416c92410fc231fc04883d107aa4b9c95242d985b2097411287e1067919ae0318d451b5e365c0cd82db1a8219ac399868b21ee08c470f47ff811a08940bc80fb01e243d49038063011210242b18d831a2634b40a682db026619ac399865701820364214d12d19e50b7601587e9011a08940bc80fb01e243d40318daf1c36350404392690cd61ccc32b912b01810b6603b8d3704ba00ac11280630ffe13942308a0901220f441ea83d7006e00d41ae836721b235546b08d49233a010c20683a70d8e1b2436787510ea61c2c35f86270d1a0dec1bc82570056481c27d80632292352c0ea9177239a006c118822905ba0b6421491029413097411287ff09ca118427080771a6e17342eb90e321ea2822871d25f0056018c6b08d491ab231fc2988363247e0e9c6a386cf03a208a4385868d04291ffe2e680770baa151469b825d0056089403187e921c602441ea803506ba43646b0919d081a0e843ff86cb0e8219541e180c0a1c7097411290e70fc2438a898c08d044a05e407890f500561fa46a291371b2e0b6c8d9912b81b20d02873c07700561fa469b825d044a1f84070925f005635846a48d590a6201ca63fc02b252d097612e8c7f01a201dc87180cd044a05e40199156a1c700ac6ad4c7f84ba386463f8dfc9c3303340159207044a49742088d5b1c0e05e42b1803324dd31fe2e680770baa151412e802b0bae38546ad8d911c1e14c487a8d3d090a11b4637467f8b9a17542a28bb30cfd09761fd80d1019a01dc015822500c6038412e8c7f0fd238649209271067a43d40bc803301e203ec6d18d391a3a021c0a680c121af087432a82d722cd3866015825d18fe1fa403b8d371c3131fe066920724d6104463f85631bf1386607083fb019a0894031833d21ea05e401980f101f6095c6d18d8d1a72347404382db029a45626f7c3fb240e018c6918087018219543a086691a82158c6c78d3b0c4a347a6a0c0631a8a34943128d969a470fec066806300e2315c6c18d2d01120b6c060915d23890cf60158d5684bb03440668077240e089412e90f502f200cc07d825724e2028410f8527067a104463e8cfd81c20fec066806300e6315c5d8cd3b1a3e1f9e043803f029a484219ec5d90b9a01dc12e90f501420344066822502f200cc10f821d06020b5c293825724e200d407083fb0056018c3f4841707a60f5c19e8bb1010e030432887510dbe10742cd9082867b105c01587e9019a089412e81790066095c93880fb01e243d407083fb00c60cf404380c10ca219543a887410dbe1b2c33492f51a82470c691433d819a089412e81790066095c93880e107f600ac3f485d721ea173424284171b5234b41ac846d0fce44c2050c0cd044a05e4019825701f603c487a92070bb2173418380a108220cf463ec19b1a8a34ec5b9c5631a590cf693880e107f6481c031833d1766021c06086550e8219a45b980630a623514692862585b6470a19ec5cd0baa151407083fb00e6363c0b3c6251a75028687a85d90b9a0c1c2ea8545019a))))) (q (q (q (ReplayFast.packedGroup 6 0x490405b915118fe445c8f2402b80ee0cfc05c8091014202dc05a80bb00ee00ac1128d491a9a03446a58349069a095c1a782d7006e18f41ea40d1814200ac6a68d49045a02e46ab80b7017a02d405d807700c6034488a919d0c5e45da068c0b7016a02ec03b822508260d241a68595069e0b5c2cd816c81730cd405080b7016a02ec03b802b044a018c6a48d4d045a02e4047910104ae09641a4834d039e44ca05cc22d0056356405b80b5017601dc1128c7f1a960d241a6834f05ae05b405c859b0d1a164438585270d9e356c6fa8d56816f01dc05b83c301a20cf40b1c18919f1034619a80b7014201dc01580630baa17346a48d571a9a08b41428163222a151420685311ada1e048e740b7878601dc0688225069a0be41a4924100de097405f8341011a05d48ec817b067a33e489681bb224a03541cd80b7050646f46898dd10532053441940b7816e481c68a8d9919ea00fc0a6824124710e6e69782831a590d0603b802b1a960a0c451425d80ee0344112834900de018c12e808d02ea05e48ec80f1037603541fd83410182021c0448c56868301dc112834d05d20b5c03186550e8219a41a0923b02650d0603b8225069a0ba40159200867b445c03b425d80ee0344112834d05d200ac6a840d180ee17642e680d1067a43d412e923123de0d4c181433d81be01dc01588a281a301dc068833d067f43d48d2433d80ee08941a4802b1a920a148fc8d4c81a3034419ad0f5234a01da068c0a1005635346ac8d4901a20ff46ad40d1845a00ac6ac808900ee089403180c1239e19546a587410d12467c1a640a180ee00ac11285d90b9a0d241a6835323fe0c0a03bc02b044a018c03b80a11aa636d4901808d21ea05e412e8033006a03c407d80d11bd20f541e98de707f6104c20883d717d6095c8d58df11bda021c0ce85890181034601580a12406354c046822502f203ec68d814d01e2009c019807704ba481c04480d11b1649046cf8a090ac637c419a82dd033a47946f642dd80c60b740604335880a379a16ec06321ad0346044802b0142480c6a9808d044a05e407d8d1b029a05d40bd807704ba47ac6da91a70c761d4c3238deb225a33ec1ed809c814301dc015822500c6034404880a100de4904504818905ba02d405e87e90822139495083d1073611841ae83d721ea35346ab8d61073e356c363848306810b76048802b044a018c2e686170bae0b747018db91aae368c06f90f502f2021c01a83d507a60fec20883d7018237f42d88dff090a19442d083bb0ea231cc36f84cd083d0b76048822500c617342eb833505ba05d40bc825d006a03c407d83d507a60fec20883d7090a0cf419f85890182021c04184288b13018c32886550ea21d0436f8669068234f46fb8e0e8683168420e433f80c636bc6a287e71a490cf60bd92071b8234bc46d8d151b3243a401f814d010e090c91c8a9b015233d216ec02b044a018c6a68d272292358406f840d0182194432a86590ea21d0438586df0d961cd416e92a106ba0e7c230846d09ca357219ac02b044a018c87a8d4d2292358406f840d0182194432a86590ea21d0438586df0d961cd416e92a1006a0d7496642dd805635842068d4d01be185c2088d5b0b6235742c483ba8313104c84040a181a201dc015822500c6028405a80bd0fd2104427292a1073611841ae836721ea35546a68d571a92010c1168d6900f1028603b920d01a202440158225014236e46ab8d8d01be43d40bc822d01f6320a050c07701a248340b18091044a17642e685d7031243d40bc8307006a0f5405084111a7a3644707848505b611b45b84189a41a058c01580631ac235346a4919d081a037c116928d0c5e004410a416380560894031841325824a8401a836721b235546a68d571a92352c02180df045a01e431c87510d0a0cfc8bb40d1a40e03440c4924118fe43d463e80d10312490463f808d044a05e407d807704ba43d4938816300c60b7469d8d1f1b4a00fc0a68087066a03041fd91d51c0d0cd603190ee85bb03440c4924118fe0234112817901f601dc12e90f524e2018c04482dd066a030216ed207248219fc03186510ea218e416e85630d16344a16ec6510ea218e4031868b1a4906260b1833d21ea06240cd8d38831301dc06881631a6e0cf4046822502f203ec12e90f5031233f46dc418981a234dc03b8163067a43d42ec85cd060e0b740c48335881249920c4d1f104b20224046822502f203ec078817502f6097487a80630182194432a87510e82191431c86691a820cd41a081891a56344404d814d19e201d413691dc8683022403180c10caa1d0434486510ea21a7c3228259240e08b415290f30afa4a241038217077e001c0e882db013e34a41368ce8866b018c6978d150c4a361216ec08d044a05e407d80f121ea1ffc335416381a201dc9038163248231fc87a825d18fa31fc046822502f203ec87a927124be018c16e83351762369219ac22521ea17342eb8df324e2018c04480c10ca21d4431c920721ea0234112817901f605d40bd8e190fc20cd42b1834085bb31fc046822502f203ec07890f524be481c03182dd0112030432a87410cd219fc3f28563226e4abc69247e580c6344c6d98da88cff2dcc6a242dd80c6369469d8d1f1c12021c0a6846d07990b666dd8d990ac6371a0b1c0d100ee00ac68690f502c6) (ReplayFast.packedGroup 6 0x5b405b439b805605b4663426d9b2e3604033822721e5094e033808f24ba094c12c826d21da089c6c042d9811e185c8918252839b0c7c0428697229a092412f8d0a819f0b649218bc280530e6c30b8077019e023c129825703b20a040738029004248340cb8085039a035420a917b07864444047825703b2094c12c802b198a137c89f91bf0fde456c87843c380564444665439b81a6165403b913c819f01dc9068197010a00ac0678cd71b1e369403381d5063e06241a8cda51b76340412f80db04921a5c3a986530182381c1ff8df8867b195c06040cf80ee033c8f2816c866b0ff48d74319877e29ba0b6c18902d90a6607a81688313013c035911082db186430b827d07ea062418f816d053236fc707825f096629ca0b6c61704fa33d468384b302da29ca14cc3db14de2e6412f84b31b81062630b827d1b3233cc6d48da709660f6c546816da276058e029908c819f48340cb80850056331466d8cc71996019c07183fd063e075406086530ea619dc34b824904b2097c12d8cb91986022c02c91e901ce32ec05580f502f605a203bc0770196064c0678d531ab2352404480670522058c94b8d61247e493c12984091a8e33ac12c804702da089406e8d5a82db0f6c6ad41639a920a440338d590112064c06980cb0b32357c6ad852707fa058c91f924f04ae351c67581cf045605b20b1cd591ab60ff406985990a4e357c6a4802b197e064c0c480dd02c633aa0c4c29100ce00ac65f8d6d0456059c6a3416d81ba081a0b3c053215d058e02790ae82bb158c89040cf810a01dc069917b2332497c0678de91b1637c46f391fd06c614c40d18d3501ee05742b18d9f0cda48fc6b780470036189c3a986c922ea48220aec0d32332057425981a71bd9033e2e6807701a646642ea85450bb2033c6c78e0d2346068c0b340cf80ee069c03b80d32332031c06780cb02da0cf40b1831904ad059e183816682c706246d4407780ee00ac19a8cbe80ef01dc015833519a101de042816300ee023c1298259249e48fc0cb833500560a6466b433580ee023c19a8256853300ac6718409198a019c14c433581da0cd219ec5cd0baa15140158cc519c6335426f8bc082c701dc047825700560cf40648163066a32fa0b1c077067a032404782570056058c19a8cd0867b023c12b802924c616520b1c08502c601dc047825304b2493c91f917b25960cf48cc80c90683023c19a8256867f006c8ef8648867b00ac14c8cd6866b00a418cc02100fd0a660158cc519b6330c65c8291008e0f6c06e8225a322027a03bc5d50b9a01dc0b19297032e37a46c58d9f1be2158c2a28de702ba14c40b28bba82c7058c6a983510fd1058e1a88d9c817308940e1407782c602e494b85cd005617542a2807719a237a46c58de71be201ac07685310ac60a640ae40778b9a02e42ea854502c64a5c2ec8077060e0c7c18c8d8f1a7638348d182db16890c660b180b9252e17642e68077060e0c7c18c85cd0baa151419a8d970ac647dc6c48359171d0cd616d8d391a8a19fc6be43198b9a17542a28b47168a158c6cb90eb1c05058e05c92970bb2173403b83071b3e360c69682db0baa17346d1854517660c645a240b98bb2173403b83070172354c6a58d491a4e0b6c2e685d706a2355c2428d5d08da0c5c59f40b980ee02e42ec85cd060e175c8cc8351090a058c19a8de91b16379c6f68d3508da12cc5b58dcb1442083c62a858d21050cd62eb85cd06a2121418f833d25160cd46c78df91c120b6c2368b3e867b057c5a08ba906b221e40988d32866b175c2e684850c32185c94584b31b2637fc16d8b47167e0efc2338b3d1c2e0ea41f741638bb21734183802b198a32f466884df09a902e62ec85cd060e367c6d28d831a5a0b6c69685cd0bae0d446d184851b5211b42598b6a80ef02e403b9297016e01b40b1825d84ba426a0b1c06d0bb217340b14299977605844c68225a31601fa0b6c31f22da05b470d40b7805617542e68cc519a2335c671831f0ac615146be8cd480ef4664077806d005617642e685d7082a01dc65f824108f602dc0b1c35905fe08940a14077882a03bc01585cd0bae058c03b8cdd048211ec05b83591bb9058e077802b0b9a175c66b824108f64b1405bc4a7039501de1fd80b900da02dc8a484b300ee1d4c38381630482118426984e7212209768c590dc848301b40a28225803e43720b1c4b300564a646684077896610541fd806d0daa01dc0b18deb1bce0d8c1e283db01a233ea0b1c41502c501de34b8677096600ac03b8cd082db0c7c93641638d2e19dc2598077863e01dc67f40b9a29202e40158cc71b4a36bc2048d8300ce01b405b816d0182058c6d341898baa17346d18545176624ea0b6cdaf0812360c03386550e821b2c6d1836317660e8205cc06d233236946d383fd1b06019c0158cc7016e452420a80b90182058e06e8cf301a3013c88840b99b4a368c1b18d4b1b5212cc1fe802b198e452432987530daa0f141ec83db1b4233cc02a9110816f02dc146828b1b1502de8538d9e8143374c2598ddc80ef00540ea816f1b1e12cc6c9402b80ee445c050802b02c601da050c0770056089492080a1067a44b489280b7237a443c89d40b7805601dc19e8cf9044a0284046806f02ea0d241a681bb01aa105417c80b71a5e06746e040a180ee00ac112834d05f2)) (q (ReplayFast.packedGroup 6 0x26a014c07f0052023401581a102f2009c00f90dd19ae334404481a102ea060c0bd912d21ea00ac6658cbd238232e465d828700ca066c02280b90136191c3a98653066a336a05cc02b04b2097c8f88cc680ff01fc037802921ea02342ec85cd034205e4019821d06020d6491540a1806a0e6203fc029011a06840bc801f004e03bc87a85d90b9a0c1c01580a100fe3342050c08d034205e400f802701de44b490390f5014201fc05bc02b199d0286077835900fe057c01586190c2e331466b8cbd05b60efc1fa8b6080ef07cc83b4029805202846ac8d5700d2101403b8d4d1aa635440158cbf01d649046a5828d229201bc0b1807f1a8e007c01d804f00aa096c1368ceb1aaa349c06d83dd0336089203bc0a1005200ac03b8cbe8143028401480b71b6a00ac66880eb2482367c6f4806f0c32185c0b1807f1ade09ec028804f2316015412d8d1b19f6033c6f240b78056334403bc0eb248201bc30b80768143034405c802900de17642e6816d016e073412e8301014205746f140a18bb21734180815f23ca02820e6c0eb0b8a173403f918b038e0c54257860e816f05b407580d1063e00a492080b91412065c0378617069e058c03f827b00420144027918b016e0a6416b92830d661d4c0e68dbb1a3e340489d817d11e907368a68dc71b02074c0e6429980de17542e6853d044109b603781a305da050a05bc16d005201bc07580b906b601fc870804f00a2008430b924102c609ec1a780d1063e28240cb9149043e087405b852705ae0bb48f292830d6a1ae435b87410e161ccc365867d0d364a7c1368d7503a60d42136c1972296101c25983a1255905b6068831f017200a4920802b0c2e332c136816d05b227945c4829b14e6333c13d81d705310b6601591e509bd05b6014835b053200840b6426d8056332c66b861719c616c4136416da48205b4073808b0056332c03786170532075c661827b04b602ac53981b5212e137a14cc02b19aa01bc2e685d7043a0bb48f28cbd09be3374242916a82db00ac6658cd70c32185c13e8cb904be29e453983f5063103460149241017201bc0158cc701d636946cc86190c2e058c03f827b00a2013c8c580551a2633cc89d8da1019f0fdc0be83dd11f102e6014924100de185c07780b901a201de0b68077019d05760ae8dd2819f03bc03785d90b9a0ae415a80cf06b20a62068c0ef0c2e092497040b981de00a4037802b01720b6466b40b9805203bc03780d101720b6687e80ef2482185c16c835902c609fc15a42d981de490403785d90b9a185c0b6827f0572033c14cc021003a087410f83012452094e0d180d482db01bc02990dc81730c7c05c802b19aa05b41b1802b19aa3384034831f051a03bc92091490b8a175430b8249056a485412c8cc30a3e074c91a86990e821b2c1d085270b32105426f89e50a962eb2124c02b06b2333a0b6c02b19b603bc30c861719720fd41ed87bf1732137c0d384152549034601492410056186430b8cc71b4e03440288053009e462c87080551a2635941fa8cf31b420f6c0be8dad0a22255a068c02b2482331c067c0ef228903060eb82048173101496440b780d21dcc3e3878f03e235ca03bd0fd04fd00a601480771a9235340158cbf0c2e058c1a08d471a9609ec113825b136500a603b8617010a00a46f48d8b1b6a02dc6f891f31bd616c407185a1017237c46c585d50b9a15146f383bb0a6205945df40b9805633440b18d6f044e0a1403390f104b60d046cf40b79b1636d40158cd1016e069c6f580b902c635ba05cc41509ca118427084e701c60ff4142806703a2089c6f383630b1e0e7a05bcd8b1bda12cc6da802b19a2058c6b78227068236d46b786171b3e09ec12d89a68053021403b802b032e483401480b7034e02e466b8d8f1b76383470380670806038c2d080c10ca21d4434f86df019e03ac96f40cf9b7600ac66b834f0552058c1138d74817301dc01480b7034e034412480cf02da102430b85b1241a065c042802b017233148cd8d9101d616840e584e708421b9435d865b10120cd205cc085032e01dc9068029016e03440d38249019e05b405c8067081244fc06086550e821b2c0158067081233541b19172819f01dc01480b701a2094c067415d863e0572129c6170b62069c124826d017303ac03580b8849348340cb80851b8e365c70a806707fa038c06086530ea619dc34b824900560d0467142498056338c0758197010a36bc92b81d50492096412f8d0b231a47a40bd82991a4903469068197010a0d3c129840901a205b416c808f0056331489f8cdb00ce03042d091550ca209643a882550d3e07648df82a881a302140cb920d04a6185c2d880cf04da058c13d80d11b06358c6c8831f04b6168453d40d184da058c0358409069e065c04280d100ce44ec8a98d051af2089c1e1426d8056331c66d831f0ac647ea129c34f034e00ac6718dc71b2e3854075816307fa038c6c0839b04da342c12c825b231a36bc0df825309c102de03b802b016e335c1a0802b19ae058c1e8434181d60d021e8cd751b76185c6d2827b063e499a05bc077005602dc1e88cc505b301ac06882d887a305b416c81890056137c515924b237d0f0e13280db21e50e6e6c080db04ca09b20b6c08f0056332c075816302da0084027922304a905b6015908b199502de01480770736) (q (ReplayFast.packedGroup 6 0x41da693d0750c0d34962d38d238c661d2a690cee502a23b3268fc0e71dc52d061ff8b410749344601e83db0139093e12f824e975b03d40a68d108c9b0174091424f813619349164165832a03dc0b4400d8812158c14780dd07b6027432286950d6a0f1c1e4800d00322eb40b2824e9a3b371420e4d1ba46e026a394c04b0e51345607980f71d9d344e313863a879b01941e64d11832a05a492c81349a1b018401c4d0b83a6098c9164d078a0e34162fe85e085370a0c151829b2459340614181d304b6092a67fc40d0a520e8267ec5a1055133ee0d5834499f309d407480ae99eb06343104cf384f609f40b1818f030a1c9c1e18483063e0eea59acb3519e6272c2aa8b2699e715642a989c4966b2cd44e48557164933c6569832f14fd1bae24486ea99d713e428a4ce9884a12242224ce389f2440a670c4bd08ad0486093801f024133762f190c10b9a188266dc5db0a39335e2b785b499ab43042e7851e99a31ba438c85130b76110a667c5e50c41332e05483f8998f17fc2424cc58716330e218845a997f0e2c22f4cbd8862116265dc3910a4532e638784ea99070e2c8594c7f8cb21b8263ec7450c11315e08d845c837b14142818038836f06f40db80d498ab12ac27a45b1855e16c25f5c089010e2eea5e0c4b90e021d1c3044bbb89f615b25d9c42709752ec603386cf230243fc8c3801104292eb604484090d712ea604592b89733007c10046d78dae14d25c7c05b01592e265c7819517112e3e5c78f5d033a3e825c7c19b032e067c7b04b898332065c7c44b73a3421b225b5c363168f0e845a0ccab00f12cfe032846d080e428c09c4b3d8bca0812546c04301be08e403c4a09809e02b219ac1010669269e2bc83f692af03242ca40fb81f606840c181729277037402483df013d23d60d183570395236e28585e0914703bc8f4818b00ae09d4056812710f3130c404c5e70c411ffe26286208fdf49441cf47ed810e0a3488d41f985b603cc0fc910b0265057e0af90268fd3441410947e7865e04523f2c03d07be49e43f0d23701391f1e33f84208f1f017485541b18362050a175c1af06a60bac1a2425380da094a139c2730c411e0614791868ee715c43104757863e065c0b44755856a1d4e15e87518ae609fa3a4c1b3212d1d0625184310d611cfe1af839e8e7700641d047358cc2468439a473987be027239ac115065e026a00dc1352142006a399c6b9252618e4928807900120e7a398c5e30c411cbe23681388e53110408b472784ee1882392d10503f11c868dd80788e37014c845471586be0e82389c4f920ed1c2e1c38575216e1472350c6a10b810dae0c7862086d30dac1b485e08e13016413b83ed015d1c1e0cc86b88df7014484546f981b6011c13286ee8def0514182c5ff05fd0bf617e85d30609085e10b86f5a2fa0e8216ec06f05b91bbe0419164844b020c112420780ce081a372c0670fd901ce20280728c5f01a431746dd810e48d236dc0e10835101e20391748dab020c91c46d380ba42a2365c08325c51b1e02e82008c2b178c30a407980c601e203ac06300e905a604281688427019c109409f8106027a125c087049505ae042816a82df02140b743a380d20e8a1d0c0690741026e041809a878f02241e3439f80d20e7a1d3c069074d0e9603483a48433019c10c421580ce085210bc067042d04e60328138826b019409a413780ca04da099c06502650f1604483c4879302241e4409d81060272362c41907c1093e043824e879702241e5424d810e0932360c06d22c11af63a486f48d771d5436d46298e8218a2340c7410d0119863a086608d731d448bc46238ea2188a35bc7510e611ad63a886d28d5b1af435646938d7a1a4a339c6bd0ce51ace38a87128d431c5437b469b8e2a1bba34cc7390e5d1a5e39c87248d1b1ce436e468b8e721c6a316c7570c591a263ab87208d0b1aec39446838d761bea33fc6bb0dc919de35d86c48ceb1c2c39a466d8e161c9a335c70b0d0519a639987088cb71ccc37c46278ea6189a32cc7530d81170639f85c08c5b1cec2e0401b8c5a006a314c6290035189e313801a8c47188c00d433b863e065c146833a83f3019c0fc465781ee01948974655834a4742329c05d215902ce04580b2815f022c057451f8bca147a10ec06f04390f3e04883ce87a702441e9422180de088210fc06f043d088e037822284ab023c12a44598bce11620a1c06d028505260368148829701b40a540ad811602b2055c08b015502c604580b0828f01b40a3414580da051228ec5e50a3914962f285248a43179429045238bca148a22fc5e708bd116e2f3845a88af179c22b445d8bce1172308c5e30c21184e2f1861282e702340b94177811a05da328c3b7019d095e04782568c8f065c3f4463d80563352312c5f52181183e037906a8b1f00ac67145898056337226fc02b19b513560158cd689a700ac66544838056331a214c02b1989107e0158cc287ab00ac65e43d1805632ea1e1c02b197d0eee0158cd0873700ac67043519c7e05f4718434180da443219ac06d0346050a18cc44110d90b66027806d22210a6e3508696853315e41f7426d834e13c40e2425d89e2071a0e6c451024d05e638586b882db40541168eac82bf3fac16d8f7c82bb1914068c7510ce9033e88b80288173009c019821c80ff020c06d8265008e) (ReplayFast.packedGroup 6 0x38661938baa9c2b12f422c4e138bde17ac6584e0f8bfa140429e4d1b807a346a504c1d10522084a072c0e514113836284803886c30d841ec83c49c13077c12a4d1b81b2346c03a4e07809a14441bd49039c0e382447881f3120538260f781f11235381e46a88e503ea235a701c0ef0386072c15a82bd1ba713046e94c3f891a12442498c3e8ecf17a427c87670c0d37466e886069adf14c46b746818c921a040fd4dff898611726fec5c90b8612126fcc185015937de1008522975f48b434e8bae9be710ec2f04df1833a11b409a4def86560a920aec04b02b91dce25f87729bdb14746f5c5db08b937a6132809e9bcf1d2c3054de58bbe174c2424de38bd618226eec1d5040d375e14591929ba715cc3104651868a3ad2241d2bf0905135632884d49ba318b43a14dcb8d9a46048509187001e04d26e3c5010a3d36962ed85cf0901150e6d28e8e8a7f150c2e7853e999715e46654b478032001c5a34dc18ade14726dfc1311c9d04ae096812b223136ee5b9809c9b7317e418486109b6b089c1148ea69b6708b40a98f229b5f39340a78e389b5b054c78d44e3a18e138a6d4c65906f1369e10c910b027136961138ea88e1b1c3485c4da39e8238e41188f309b4308b41148fb89b3f15dc2924d998a021502386c6f30e19365e8458d9380420872317c63f0d9a4a9c1cf424f8c5e08520aec0dd033205f4259873902ba093a6b7c2930429356e26284568e43106c39086e299e7034c06481ca92c303242cc467d87ca192e1b383ce849f03d40be816a82d30c7c12f864b02d2001400a824e8c9719f433d869d0c961b74003809a82df12cc0b7424f8506093a44fc19501ee04e2405c36f0bc11f36010811c8f93017c1cc845307651ef60cd81388f770ca456747038d321c0a3dbc7b70f76207408889608f770434089889e8f6f217448d810f15fd1e667948f2b08ce3c623c2c06d028a00b406a47678e8a1c642894761886217fc2f047598b7a0b52368c4fb0a250f060d286d0877b07cc16a86a90d561a2c34d85150b7611121dcc5010a390b3e2be84fd0acd08962bc80a904f908361bf838f0071028600f80a082bf057c017821d0f1a35843af820d0f7a1e1c10587fa841b057c3c68d610ebe08343c180cd0f0a164c2be9054841b057c3c68d610ebe0334048808f041a403c82185930ff2158c82a420d82be1e346b0875f019a164c017821d041641542be87ba8417083c7f9416d8ffa153c3c4415f8f1a3584405815f0f16153c400415f8f1a35840af85f5101620342ac878a82bf057c3c68d611ade057c0b6855906461db20b6c75f0c22356c0afc78d1ac21d7c3e8815f0eea153c2ac87cd1b1e1f4a0afc20b03d61d843db878d04b21d7c3b38d5901860244045802d003a023c017821d0eea2cf4845815f059e1e6410282c10aee1f3c13e829702da083410787cd0a023e0c3cc87610eb2022c016801d026204b43e185fb0bc210c43e081230f8a044476c83bf078238ec06c803d044905b67b6823b1d0e053434886a705a9057e7f5815f06ae05b2105c7610eb21edc3c6875f1ab2030c048808b01020074047802f04fe15e42bb821d0eea422c3df87cf0f92082c0f9879884173f147d38ef91ece39cc1de83b9041a082c096812b01b200f488c479182160b523c6c78d19e61e426c8c10f1af1184e25486129b1f17d43084d8d805e08723c6c3250f191e7625f879c9b171a6c2214d85811600b400e808d024606426c1c3bf20d10fd626383f48ebf1d7c188479d8ae21e723c6c3230f1935be19187ac9adb022c047827d04f215dc3a74d638956115a6b0c08b011e0abc6b14d558c3e09f2679c32f0f311eae2fd84808f4f12f42508cbc8f4b162c33a92048f3b024404583f48f2f13ec28a4767819602441a680288ecb1564303475f9ab2030c048808b003a023c01785e3211608743b3835906aa06fc014875f0eca1e643b6879d04021e343cb81f10f521eac12187a70c42131c3cd87a5077e3c0c13290068f4f1e9c04785750ade1e6c3d68419053a40223cbc08f0f2d1e761aa8359011e1e74679476581220d5401483590bc61d942628621065e1e7419187908f3b00740178d6d0aee08123cbcd6f0f2e0c7c7d48e75045a3eea3cbcfb31ec60b6c7d147698aaa14523b2c08b005a0074047808d0246064430f827d06460cbc3c84763892e432a3afc7970f6d1d6e3ad87650ebe044c3b14765821e04343ce475b8eb61d9408887688ecf35546b087669aab0c9c6aa4d819b02054416d8f349b0338f40a88f4c9afb17cc8644d79884a12342224d759ab61f4a238c5f3026212340878471217e11126b9c3bf0ad935be045808f011a3bd47c9825f1f2935b6045808f06b209e26b4c01d005e08026b2cb3d04fd358e2b9827c96d710145b5474f803a00bc10246378bda0b8430486370e9d358619187649abf00f493c92370d951e5e19187969abb0c843ef4d5b86461eba6acc02d0196050a309c5f70c25355e06182b89aab0cc43cc4d5383be087a6a8c05b015d07960f281e70bc13536834848f099a352e37f870f09d92ebe043828324090f2e2028363074e2ebc1e54d4989e2138a6a3c0ef06b20ad26a2c5310749350611c8ff29a7b03a413480ae9a7703bc69cc1a501a934de0778d35834e0352697c1a51a5b0d5c1a24d2b9e2a01147a54d2989f6)))) (q (q (ReplayFast.packedGroup 6 0x22b624c848b115917062f982c10b8149ae0dd80d482af08a40ab5221a442325a8bec1f522f90ef62aa83bca4d32a941978b28a36345f419791b0a2fb45f45324a9b865e2a6a8e1c4c72385352e2488d4b20d1499e0a68f7895132a24572526586522ca2931c4fb0ad149862be8b2ea4bf07c44154a89865e2a2292ec4fd0be215f492dc20f0a694966209880b25411c0e3818566a39b00dc21d43e1877e0f82543ca8715bd184e1858612897310ac26691cd0971495e2da8167075d49560308200978317ac5e0472d8bd21cb41674d238ab20a7c691524f882a1372925c105028d1c3638684eaa39347248345243882218aa91dc65f0d9148e68ff805b032148d621584cd217148c61b8922ea45b0efc167522b871e1482911c1eb06e21492910c57d1921486620883cea42f1d2c34b8534a42b1404890476382221d8a908c5fb0a81212624b8848a41b140429052098ade371a901c56f0a49480634686eca3ff064407380ae9a0b17942808d04a3fb310424d88a8a3f717b42f48b80a3f3051417e51f794b20cac56c51f59636133458a51f38ab227328f8c9b90656267242bc85710b6124c58651ed9b062c5242bc49b091e215a8f5c0e90571479e2ac85511659479606180cb0395478e06484dca3c3032415c51df8322039c0e551dd877e32e277ac431098a3bd265cc4cd197241a28ecc4311de947562e8844b2181474e27b8566a23715d488d51d1a13e08028e7c57520f1473638086bd2171472e1b383d2a3931af438051c58bda2e0a8e1c5710e6126a60fa81f3135147062fe85090bc146f60fa81f3136146e653291b7866624928dac4a3162946c60f889cca35f41d430251ab8ade0ee28d3c5fb0bc128b60f78a2c9bef15bc2d645b18ade18ac1e984130b6237da8acc5710b59362e2b985b09a4f349c368471d9b161c7247bc8f722b145a60fa81f3134545668ac916891ef0ca419888f6a34b044422251a3a4422cca8cfc329179531f6160873d18f946761bb8cd0a337155c5155199a3322a2e194832f15154666532919386562ba28c7c0e7015546360878866a2ff11b47734a1583de2852489ca570666244a6cbc0ed1b2d45f60f989b291f30cc447c517b8666242a8bcc6890e8545de16085f10c5945d627b81eb0a3d45ce2fb90c0950f0cbc54351718de219cc0ac516f826245b6378867302a945ae2fd847a91ef0cbc47b516991e20cac4875167895e43028a9c5e922a545968ae891290170db440551619b8e14fc70790e49bef00dc0118df6a2b30cb48ac515d865e23ea8adc41301a945661998a529bef0dbc1b38df6a2af0a5c13d50a7a14e2c0a892d125079d4556106851c99d707cc67545af8af616ba8a9c5490c0d45460f988dca29f0ddc858514d875601541d9514b884e37428a4c359211602da8a3c11900714316069834aa16b13b485a86048977431425d5145806a4a8262bc4c30726315a5c8c3231721450e0198256a247034c8914cb98dfe32e289ec32115952e2e1918b8a97270c8c5c94b9586462e525dac323176944ee32690d903211cb639687470ec944e616082d4a26f0e1c66550d38222434a89ac3151ad544ce01a8023024544c6896894786460cc44a3512da25a2492897c4bf0e6144b61938ad29ba313f42f48dd0a2571a6c38e512586de0d9c28e41e783ce076428f512384ae00dc95051218bf614f288dc387077105ce0d4810102e544561b883b8a22316fc222510f8662259a886c7450c15254e2808952a2170cc44cc51098662262a86bc4fb0ed124f649e90d692a717d429e491f92a6247a413c1130222209a882c4130b592ece21c85e08dfb109c5d986fd0885440e21c813f198d43f60308204929f0cc44a750fb81c64a7203bc55700ed43de08790d2a1df008c10250ed855e16d2875d0d1089143a624a8448a1cf0ab414050e386422b4a870c57d18952b364a18acca1bb12bc27a50d7924a0cb45744395872a43260ff8522a17f0e1c1d750b38342070a856c1a101a942a61578fb2929b42a41988329129942a648c832d15b9429e1988964a1371d14302508395be0cb448d4ae395c60cc4194894895c7244c1968ad6923f247c1968ae2a0fb2b3c1938920a0d7123c44c494186460cc44a050278d320b3a4a1c331128524f61948331064624f24a9c3290662254a80ac5ed157d243619683211219402619089b6a00f0c346ec4acd959a0c9c48f472181c21c820b4c28702d11fb60cb87ec8ddf036c3774fc588264a823b3c5490ecd359630d8d648c5f0384317420b8aa2082a67ec0e319f92d060708b40967f067459f41f9833607e2039c0e100e523d607788f49bd3011c6f4416f833205ba3b0c5e70ec135162068d448e73037439c4471884a11c26a4c1a71a913ece2b885b48fcb03743f246dd851a1b72203c069080d1b5601e86d49ac712f46b1436187fa0d827d4c1ad02e5332e2638cca9f47068c0a24fa1835e4b527c9c0ed05711b2e06c86ca9f1305dc01a817501a64a840d580289ecf0fa41378f5d015e008412a4f618a62093a7aec0c904aa00dc1e74f4d883213aa794cef90c6a41c277cc1111af11da60f987689deb128c22b4eb58ba24302348c23d19d61c643484ead8066007c1024e3f83ae0882691c5a91a46182a71ec0df049d387e1ac8e02849f2d1c12741b3882a06cc2704e1b92ee) (ReplayFast.packedGroup 6 0x17240368480a60b121c1d992ffa29a4232025c04b26094ad695a88c4a4c717f4183525b8be2496a8e8cff31f060b6c8154ffb834246123ffc5e70ffd0db61b692a099a3334484d4ff98aee147a7f1c0eb03893f7e261839108ad3c0620a8d369cff083c97f45439e02150c73f4f019e0208b41148fc29e033eb41198fe2801b3fe47fd8fdf001a3c0282fc4ab0731107e30b827b083d2cae52f8acb04862caa154c0df0472168c154505b898a498a82cd0e306ce00a27ffc05f08ad3ff62f687649fef15d42924f61898a117210bc35f0a5a0a4410b4caf881a3d82652c0d900f12c9e5938fc92036089c7f94b27964e08d41158fdc964f3ee41178fa69493130c22f4a41946a3ff482c853120bd28d651a8ff70a523ffa51ac52d0a56416a37ac40d03a20d7c37a4681946a1a0451c8a490a8e290251fca39139607d44d84a3783de07c45934a35994a28fc51b854d146929ae6578ab903de29aa657c1f303e2293a51fc5490aa628fa652c5510aae156464e4c9f80a64742340c681194a153c64f46818a9615546574047808e099434080da9b1b363406a4075808201d2999c03302394cc601e809aa65f03dc09a532d8aae23aa995c0fd0239202625e88089d7b3af42598eba9eaf3d5c2368f4ea5034a041514075846601d2994c2910d714c9e1b1840507414c9601e9278a6470c8c53d429b83a6096c14d5321810e0a0c12d90f285530a0c15446778cee193a98fc5770a394c760ef821ca3bf068c8ef41a9820206a298dc0512155048e0288122a633004c00c8206a62f0d9c90c5315881e100c275531380ca019c17153118ae609ea987c0f9028d1c4e2f4871289db13342764635a16218d46f1517187fa107262ac4bd18a92a7e8b8844890874c3c4218495107d212654b8849153d4c3e24d84991525498e83684569b1715ec6c552018872120271ec0e3080243ca36cc4fb0d161a6493185148d8b427423d469580c23c12204c4890d8a480485843c98a6214ac81d424d850a38f2125c7190dd214641698446801b158c144840907b6003412f8009000e0f1c125869d0db100361ed825f0ac60a240718409001a027c32286950d6a09340b083c897cf018c5f352e582d64b9493c530d87b2381a985c40b0e7d4c261ff84670e7d4c1e2028363073d1cbe0ce872ea60b0d7c2208378a607037c03c5301871615dc1dc47d58d860dea108c2110a691ec63d883230fa94bfe16282dea5fb0e2c6e052fb8bba173c1814d139a2601e2931d26303d608fc13d52f98bfa4b8c2ee83069bd715dc6f58522a5ef15bc97ac38b077149ee0f28256a1bb12fc86e462f87fe18ba67ec28919f9269e05489a69bd3130c93d43958af20e5265dc57519752436194890c81b7036c6f452e18aee4b826e5c0f91f4504ae032812a9b0305346c04db380ca372a1f9c2291b650fc61f9861f07e11bd629886f51add4bce03a800704294bc602990cca5df0ab406a52ed8e3214627bfc5990b593abe7a38eaf029a3dfa873c25704fd028e05190e6a5d7022c04883f6a5d304fc18152e78ba2174c08443838a060e0c28e416981b605a2972d1270c7514ee29d85e0a5c717f42a052e18a0a07f428f41e783ce095a96fc1a121b14aa6282900a9c27384c9544c038936300a178c2f10bc14b6e7e48f1504c6403a96ac323173d2ece2fd8bb2a01715bc28f4f0992c216ca782c09125a9120e241900b1e12098c7e044838906096c1328f0489073bec12f8fb4883f134c241841ea5b3030c15a41a98352051296bc961056944ee06482b48e73012439c5123a246450c89d4b9980662e6296ac367007129d61978a74a3530c948d452d381e604d2968c2af0501120e8808482a1c74a8401441af86060bfc0d78144972b2e5419490e2a33f467c57b524d851a0c7c92652cf82e2068c08446f78dee0bf2966c5fd25861782959c03f24f136869598e731b423e9a965cad706462e1a964c303020a1782961c2cb259111de23b84730bc129d61918a74a5674b0c95952c9859a00e2963c5990b652e2e5c58adca58b06bc1a452c38466089c74352bf9d62406c1168ff2a57b17fc21c82cd0bc14aee262906d0072046422c52b9864627c2502c9cb0652281295bc32915ed4ac69588ba687eb02a41fa52b59176133445c52b39fba368474f4b9380be048a573cae706520c845684ae797262b9a958c32316112e565ca8ae8a55f17e495740fd81fa03fc2f052af859a0bfa956c1a506914a9e9538fdd04623a7a4d3c4c7134d4aae18a82fea55317a463749ef864627ba953c22f04723a1a614c4c10c4122ae614848b093222aa614c89b092630a2952c557135d06c624081b108f54a8e1d9929fa29a422a94ec5eb18e54a6e2f68b84a53313041c286b108be10cc26084f5031642741f85295847e4a5294bc2651a354a561db856ca51f0c541814c59884e109462c528b82623dfa581cb0317a54a261948b0896070ca458152858f961b82941c5f522cd49f62628458a49b03d49264e0d8bf61784283c5071c1949ee2b8838507dd49de8b1853ca4eb124c4624a338aae28ca4d1c329065e268a937c1f124dd379e6f385149523123c24a8a909783123c5e04cbd894632f24d9c9cd065e26ca938c57107f1379e3458de6a0eb41d43054baf85062eba937c55724d931f62f68c7ca4db181483ad0750f2d)) (q (ReplayFast.packedGroup 6 0xf346d98703802e0e7a377c6ef1f923fcc1148eb08ddf1bbc118822b1ce51bbe7d382371d0d1a1640f896302222472328d2a7257d18c6413918d1249150e11582311d0107e60a681f8826b368c09a8e45045a3ce209ac135045e38da04bc5430ca2025c31885430ca2025c7384669937245a44fe46518a8608d411b822b1d0918c61178e6c82db05b43f145f98862469a2c9c41909dd157e212848b0889138e1c58cdb1ac512de1c591d8879712f42558cbe848b1f143df83bf0f9d003612284b7001a0c8c3e8400d801a15641e544b7801a1eb42ac876c87970c8c3ba430b8116023c3a84245848a1e343b8800d0aae1ea419487da848f12ac70a42458f1a15bc2f280cb019a00c41a490e31c0616d20e4c3bf0e0612da0b6c09101160e1c1f84135846208e479840958af241e2040c5d30bba14f2015c03d0abe32943428642804b00f4377400d801a00ac0658d750bc604d40128e031ad900960b68025026a030c15a82370472018c048808b01020074047802f011a080404a8fb91f7e3e547de8ef71f62087c17682e9080a0d8c06c85271eca3eec1d08195051a18c20b6c1350ee10096012813506150256061801d005e0ad41008096804b009406580cd01863634048808b010200b4047808d1b1e18442fb814b09ca16643c582311fae3fc47b68feb1dfe3e647f48ff50a52025209acdb90ebe363c0af4097846208e411b8fa4801b025c1228cd70796091409a809702da17e48b382471b7203342c980cb0186003427184c70391138e2ba8650801b00bc10f800d0f061fec3ee87f10fc60a7c20c8ea4801b00342718e908ca30e1c975400d811e19440488a35011602342958529001a3e6a328c6510a5614a47ec4651a02614b47ed44e38a5a3afa122c135012e17940658091048a36e412384d51c05091609a83cb0ca2138c1e587fd100600bc10f80c3003a023c6b087d30f26090c84582448ca3030c15e8db902d90f2e09a80970186383c1e58651057a36e46ba4651812e007401792090402025c09a8e0f079635842718d610a024b8c2fe85e5019a032c018861105d2438c70143cb8116023c1e5856f241209f46b443cb819a165209ac097026a03340658025018636346cc853f0bea0f2c2ca42459d2e14b47414135812e091c06681350b3209144a944e38f5e0ca43ef416d82da201a203c75d080e389c12d8e2a880f097c1318e70848b03342cc802f04424d84296824487971f4c3c68d5c86a33b442888edc812f025c123c0c3003a422a04bc09710021fdc2a5878a848b03342cc802f04420244745808f048a3a4429487f8826b032c1a688051ab200bc11080cd011e166409a82450a5a2002122ce830ac63a4209ac02f0442024475b8e551d1628d416d87b8812f025c065834d101a36e41a440978a4e1944048808b0102023c046880d0eaa356409a8097171209147118e4b1cb63954146840b06c6395c03480dd230509163aa8d59026a149c045802d011e02341228e331cd63a7418f828d048e1b248ca91271a16059473e817b02fa4a1c721424781224c9c76042458a4e0244047808d081611b41228e671d320c7c14683a5011a0244733808f1d32022c71886c9232a449c68581651cf205ec3698350848b149c045808d080e1b248938247048a389418f80f702dd091e20386cd0cd211b4205819b011e02349488e60848b149c20391810816066c0348081011a0a3404a918701ba39a209ac5270122022c040808f011a38b475b8e631d2a025c72880951d71025e94180cd0196138a04ac19501ee0d8c202846d09662cfc20383cb0d921b3489387cb214205bc0b583c5026a09141238095012e04aa3aacdb90eaa00740178205011e02343fb87d90f161ed40f9876a8eab007401782050eaa1dc63b887748eab023c0458e75018608d43aa8ea08ee30c843bd476b9cbe0c7c737475d9c5239bc1328e928ea70e641d746518eba1944401808f1d2e024475d85631d7e03343f5879d0b2919462fa86110116030c00e808f005e19446dc82051cee1dac3a982788ed7022c717808f1d2e098c96c876b046a3a8a328c5270ebe00bc10e8e89003a4d6c0478e97045619448cb8dd68ca3023c74b81d5011a39940458e2f0196098c36e86508ebb4d7c3c487870efe152c065802d218e1e743be87f302961dc472981310eb91fce06580c31b72072a3bfc01d005e4d743bf47878fe6152c2a387868fe71fcc2a7877e8f131fd42a587888f3b00c400e879d0766417c1d747eb819a032c270808d1cca024475e87eaa6c33afc2958e88a6bf1e0c00e802f26bb087c744822b26b7081473b4953811e3a5c0488ebb1d7e158c40189530ff14d662ba851ca35f46bc3685357870a0fe2667c577199d43262bb839721914d5613f80e901594d4e1bb86d0a6a3179c436c84d10da044c409478d9ac21e329a7c02f011e00740458d650f194d3607080df1b7904de0798136a6934d2457f534b8662256a54ec32d122928b64e18b1d03e2296a4d4c9a9145a2a7262ecc5d14454d260f88a56a68f32ac983471385a61c4a9a2d11f0d7d4d0e1ff907fa0fe4c1a9a0c3e507314cfe06e930707b636ea99ec19b25a549ce070927280db186c03685c30b92426423d533b81a6186c84c53399872126c4505337892a126445e496992d204444915335892a1264460406d8b86) (q (ReplayFast.packedGroup 6 0x158c76a4843851a3b5241fc403052a461a402c22d26050bc6166810505e1200e2ad834b86a60d2a35bc08704b643c2336cdb3073d156e771855b08021ada2adcee3100e20143368ed30326156c0d081a51c423b3c76d80850522200c946480781c21ff2402c5270cda3b4c0698ee90a561664775480384623ba2400c0df0ffb0d44710466d834619b23fdc2e91db519b6766866d043a0b5c76f8ed90342069c0d28ecf1a2a3b9c76d87fb0e5d19b606380212116388435b81d71da201040ef8ed5010e19b40c981a51db60a3477180e108022f9a3fdc6670cde465492887fb039e075c0ef8ed11daa1b7412c825b1a8e3b5a3fdc21f0a4e3b7c20587fa8cdb200476680c70cda388484580210f160872336c8011d9a3b6433687fc9003200416b83511c421ff40d081a70e6e345477385271dbe1cbc236840b0cde49441d24801818e087401081d7211638843feced1046e3ba23fdc46d07491fe698e80871da91fde13382b88feb0b5c10e47b581c22f9a3d4c0ef1dad19b617690e486a30d4476f8ee902c63b443368ee28ab73b4c2ad8ed71dd208bc1a8cee902c63b8c76883511dbd156e7748ee30ab63b7a1a8c3510f6a1ea200ac19b00ca0b6c3f991872366471c00a82188fe7003c0088da68fe3168487d47eb9d9a1f8e17c8eda8fbf1f7c0758e208fbf3ba406b8041046e01e432080ef0d4a3b5c141825b054a168c771455d88c211b42ae47dd833a066476683351d9d1f6e88f82e90c1e3b7c3ecc52707491f4e76c91411da11f4603580ed01a91f3e043828d230d1f2e1b48d0c8f8f3b641768ecc8f8b14b4774479d81d6347c71082330ea701043dc455d82963b32120c1a304810d461af83ff001a0d442ad8ed701c6168c2ae839f0f3a104c770875318fe4c323cec0eb00d6094c06a8ecd034e45fa2aec511009a0d7c3648659261a381c77083d70ab919b611b82351c42156c76b455da4a2190c367866d0f7238841a8855b08263b5c2d1879d0ab91ee607080788f3b14b4769806f24a2190c8c0800d07fe01a40718a8d0f3a388407580d5032606948c382871db5156e76c87b51dca0ea476e81671da201341a8806b001a3c04773835f07fe01a46738ce506b2380c0d081a31d9e3b3404280f708da0e7c36486590c4e4c340e98ee125823b521a8c7b51dca0ea476e835f1dd6162c2948cff0b3a3b5c36781670cda0d442ad8603248a3b623dac48725fd1ebe02a908c8f5b038c2d184208f533b941d48edc8f3b0224770858b1dd6104c315478b85da3b621b6c41106d90ba61748ed88f13021c6ee4787845e3ba2149c0e3052608b465746b7834e3b9a34fcee90b17162c34f86b719f91a7e34f86b7847208d471081631da11a7e2c582890b42038c6f7458b8a520a242d083ff0d3e1adc2c5478387fe3b8a3beca8b23251dee5be8bf9066e2ee23bacd771ae20f7c676476d8eda098c12d8ef08edb3bb412f8f648eab210c42447518c6222a223fc5ff08fd06ae0d5875111f604444784751821a043c52b41ab907e203c089883c824b0abc09287550bc60abc18a81ab0c3a17942f382af0ae6345c0b38d6b260a37641d481890f121e1c6ef8dd507f214441ef8c051122044457741ab83561d42060c5e501811d462f38122824b178c15783150ef609a43a881ab0bc6179c15882af024a1db46cd87751a621df40e381cb260a05ec0c281a51bb2353c6e484b1063e11845d6477d8b36139c0a680411baa1dac1ff8dce8eeb366c045806304a6068c1fd81c302f606146ea8d4f0692038407a8774824b062c092477b855e1e243be82b1055e096436a817b0bc6179c18a81210ef61db23bec78301c21d4402085e305620abc12c83150f121df404d8649237601e411b8dde8efb178c18a85e702f6070c090876d029a068c698477b82fa42cc6a747518ef60abc3c487830ef61df413387510bca1d3c0d582b1055e09642cd879d0f160f7c3c3c5e30f0d1e2e07085e30bce357c365864f062a19343c5479d81c217942f185e700c20e641eb8d5f0d96193c18a8b930f171db433f814d083a34c41fd82528f13178c18a8cf68f070abc3c14787862a37323c1c5e3062a3752092c05702491dfe02d85e50bce0d9c9a0477d855e1d7a3bdc2af04e21d7e2f191348ea70f648b841ab8bc60abc18a875f035603846ea41ab804e00b43a9921b03561d7c2f28ead1ad6010415882af04b20fec2e285e70b36048445181cb02f633dc273809b1baa1f1c32747538ebe17947568d6b008206ac07c8d31004e00b401985c30b96179c12c80d3024205ec69d818b0602372467b821d01b2026c6c3864904520b6c8e38a088357009c01680330b86172c2f185c905620abc18a876d0efa1dec0848d310ea6035496781ab0602372410e935105b6361a3a9c77d0ebe0abc2f183150bca3ab46b58dd501c21d4a3bdc1010346009c016921b07f60abc2f183151a9e1d7c6ea80e100c603c430e82b10ef51df63af82af0bc60c543b68dd501c2018c078802d0c3a0ac40a68d310202094c0d18d4f07f61dee0e1817b032209a46cd83490eeb1fb46e447538ebe01041fd8071006a007c2f285e70b3649e4321867f083a0f5c3a947718bc6401a3b6c5e3062a345a3b5c0e10842371493c475f803e0ac4157908b0ea91d7690e841c8eab178c18a8ccc8ea300dc0118d64879b) (ReplayFast.packedGroup 6 0xa141a88e21045a20041ff87c5049d001e03186b9230e2f9c3998639238e001c03d813104250016771806f049a0d44710855b1dd2003411c80d504ba3b7c2c58eeb0172105420982211dce3b8416b80810f8e11b409c9307000a081a12ecee91dbe149c1fd83511c4209342d182391002156c2c58eeb08263b846fa86cf23021a9437187ad09ce072c1a782a905563b5412c8e08849b073c76b4219a63a439413f41fb8452074402087b903f619ac3204207a4a2190c3dc41d583c2087a0e7c55b19ce339470f8ed882f30154845416f88261f420a5c015109104be1ff871481733bac2098ee1082a3b9c1b18089039e01a440383fb002a156c10481d703be3b4476a828304b602e435b9205230e2ebc2d1869d230234041cf83a10aca1574235846908da1b5c766831d0fc502e63ee8081833a067c3f540738082035c03c82330f51009e00a855b08c2119c76682f90295005601a8edf002a0fec4a940159dbe01cc769802d004e0054775816f1dce3c0476b808106a238843e2824c8103005477580731da605bc7738027005a0d447808e21045a3b5a00ac17902de3b9c013812f1dae020405c8ecd00e63b4c3ef828b1dbe14c400a8edb005a0d4469b835701de3884208913b057a35141148ee10b361b3c768867504ce158c2c341799dbe01cc76987df05160752097cedf00e63b4c1a88e2105263b8a040c7df1dbe02e476684671dca11840398ed302de3b9c013802d0102066c76d835109e20d347108eeb1dc60a4c76b8d3706ae33ca040c12f00e63b4c0bc8ed905ae086476d8edf0ab61f14040878711e102060398ed301023b3c05c8ecd00ca0a2c0198789040e3b540e8825519f63b4491f8259069e43cc76b41799dbe01cc0bc8ed284333b7c05c8ecd00e63b4c16d817984ba3bac0bc87c501723b341458065230e471c8c080731da6086476f425d80e63b4c76f80b91d9a0194145853105d204be0b78ee7006a022484e8ee080e701cc76f80b91d9a03c401982fb0a4e0e9436690a1043a0b5c3de87fa80e73b8c0b78ee71dbe02e4766828b006611842338ee504ba04bc1a88e2109e20d2c770833b00e509763fe80b91d9a118477187df051603c4019833d05ba066c76d803304b90d3620a8d4886971044849433d82de3b9c01a855b0112000c770927908220f3c32184dd07ae19fc93f416f806605bc76987f502de3b4c05c8ecd033a3b7c236828b01e21f7c8d9808724823b5219dc527043d05be05c8ecd06760b6c0b78eda86773b7c19d8eeb0a6202e4766819d08da0a2c07887df0fe646ca0b7c16f1dae156c16b834b1db10cee0b78ed701723b340ce8edf08da0a2c078855b0fbe05e48d982d705b634b476d4179806a0224448416f8ffa200405c8ecd033a3b7c236828b045a1f145d89319074d020676f878302f23b6c2ad911d010a020476980b91d9a06540b78ed710020cec293828b0f0e1b920bcc16f1dae020476980b91d9a0b6c0bc416f804e00b42ad87df19de05bc77580b91d9a06540428edf00ca0a2c1fd8413082a4a4c7708ee724a20d3219dc16f1dd602e47668195010a3b7c032828b1dae200419e929324a20cec20984151dc23b9c1a6c36308da0e7a19dc55b02de3bac016802706750cf60b78eeb004e00b42ad83fb0677258406a4179900200cc4218179069905be3ef8edf067605bc76b433b81723b340408ed3067a3b6416d8edb0676200a19ecedf081a02e4766819505160214032929324a2481487f80811da614c410c433b9dbe10340408ed30a6202e47668195010a019414582d70fbe0ba6902929321fe494410cc73b0431020604082fa84bb0ba410e41799dbe02e47668085032a03c414591b308ce3b942368ee700ca48140bc9247224e1d5c19d817b069e0972040cedf0f0602e40ad80810fbe3b340ca80851dbe019414580f10ab60cf4850867b0e5e227c7738461082a1392040d2e7010214f42ed810891e30d2c76b46dd843a3b4a175c2eb1db91a7e1168805000e084a33dc0330fe90c6e71082eb951a3ba20b7c69f1dc502e605c8ee102de45120eac351195e388205ccedf05d63bac05c8ed30a620752175c16f006a16642938edf11f607560ea802d004e156c0b780d501ae02e4769828b080a0d441278e2083ab00b40b780b91da623c4774416f8dba3b6c05c8ed302de1e1c76b82eb1db105be76f80b91da61f7c8a18ed507f6019c0808ecf010a0a2c07881d51dd610542098ee71dc2066419e867b063605ba0eac1d507f60404767828b1ade14c4347878924a206645048ee706c610447704a0987f60e824a9c40511f74a8477048f18ab608bc1188ed70fa2388236ec7df02023b3c042828b032e02e476980671086481434e80f10066095c76a81d50fda0ccc36e48919f8a3b82421cee307fe3b7a3efc8071dc50d3612b8ed481731e2c05c42fb8066087a145c28b0066087414582fb1dd60a543fd4139908604e217dc28b01e200cc3ef841508263b7c7738ee1069a088416b82fb1d9a11b43978843a1464c1a17dc03305160d341108ce719ca041417d82f91db649ec421434d8fbe149c2098ee1082a3b9c76f828b01e200cc2ad82571daa0a3476d834d1f420b5c59f8ecc8fbf0a2c013802d0066156c06a82571daa0a3476d87df0fa514ee29c853a85173b4c14591431da921262ad81448ac7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13140e445f98bce17e23efc4ab253105a60cb81688fbb08b46a047db87fe1cfa3e9c26923d505be048816e8efb09643be47cd81b24c923e5c2af26211f2601e8ca48f8f118c98547c5894633123dec6031c251ea62b992d08697062c1a5406b80d64bc23d2c2cd25911e760388d808f170b2c8e04789840608140ec8d548f0f039c5c7478381ce37e23b7c05d21991db60ca932e8eb3097c9984237808208dc3dc4747833e1e9239dc56f0b1a4582399c11b0232141a397c377092a334235bc5730ffd0cde19b86b68e2b15d41c883831b82176c2828f6118ae451a388d27b04f11c062f88e7e8def087c39b85050a3d1b961598cd68dbb482c6f144798ae60abc23c92d08daf17d46cc90e51b8d1b3e23084da8d7b086c0f446b7858a35f2352cd250c0d11ee2fd843108f51a7e27c925a8d3b124c945468fa0b21882342ccb1196a15f4659467b8dee050a33bc3871b8119d6619849911710e861d0876d1ddd19ae07781ca8c83120407c81b08b5704c4171458b8a9e49720eac1d50605161e14f901a8acb13e41774563864629f22aec3ff0839156e02483790cee02722a1c111152914c6247926c88f3080c102857324a511be3e483ae88d716ac31044698bba0b34165820d1b810fd6086811112910e9e011850b21761f321d1c3871fed0e86049876d1ec609947b9439381ba00f46dd8df486df1a141b7810f0226217a1b7c8a1021a2c02058c0e701610d4695083f085370c7c14d434d80ba01640c8434b81ce096e02b80ac83930d2c12d81c9094631d20e4c25b0392129470c425b8696072422884c3097a121c23084db04b6305c6138c1b0856133444b834d16c242e435e871109d90d3644b8af7021a071c1848f4884b712f41a6834b06a20efc2568c9904b6234a1a8c4ad19110d361a584ad19650d2e25e834b1926321446683510e221d1c838834c86a3121c276834d894631c21a5c1c906960d441df834c869712f40e4834b03920dbc19891b486df35341a6435189860cc457b434d86622c6a1a5c331164507264ca834b131613ec25e84c312b225f41df89830c3e121c25189770856133465c81c9083215ec2d68998869712f4256899b098625644be83bf1306187c25192f512ee264421584cd09fa072424785eb085641a426687010e8e1af4302852908dd0cf620c85a486770dbc1e9431d8e321a9c3ac851486370c6c8028fd504523b2a18dc5431d2208dc7d742fb8ae643b2177c3770a250bae1c98dfe85d3140491542e5a056403c18f8f9e85bb16e422242ab8af20a02011c03500460472154c2a9021e044449042a992ce043458242a5854a25740868afa854b043c088891684cf30fc1338499093630aa037c09100de456a149d33726710a2e04884111a69096e2668d4a800f001c7858efd04b63c1a133cc3f18ca30fc24b8c3084bb0714077835a849f1334639424d83423f8a103c2071186229c24488b684273abc1098f1d02a6393a109c151029e38ea103c207115a2272103c49520d5077e445888f092a22520e7c5d10bbe0c0209ccf911d9205347ac40c5855e0d6a039c06f00e502fe1c28a48817315dc29140818b9e1744641407b8cc2045a03ac48b229d009e1928ac8802b28cc64640118af20fd2007c5dd0b9e0bfa004c3e52395001e003900d04c63f0a003c26504be3eda002c1d70e6e0ae410192552355000e001800501de3b5c1438edb05063b541448eeb050a3b4c05f80091d9a3b7c00386390fb61184013846d1dca0d347734007800a03bc76b8003050e3b6c1428ed30f3a1f4a001c8430006001c1aa8ed8800f000c2ad8348800700143d4800501ae0d44710806300123b3476d819b000e461c8e386b90c72000c76982db0d3d000e00183511c42003c02090e51da1003e00180091d9a3b6c0cd83511c42018c00280d7000e1ae431c90e502723b42003c0031db600247668005018a0054043808900223b5477080071da2076434a8edd00ea003c31c912900f64394769407b85b6084a03ac3511c4208b436e400f800a0d4471080811a3d001e00180091d9a3b6c1a88e210466001c76982db0edd001e3fc80039db6001c769807b01723b7400a80871daa077c0448ee1000a031434a8ed1001e000c16b80091d9a066c06b83511c42073c76b80751a4204e431c86650f7a118476f872f1dce052e278834a82730d447108233000a035c03c40758266441c03a40b9800a1ea403d80891dc2021c76a80051a3e001406b83511c4202e432086430d4a19fc77482390b46107415283d704b23d7205cc351063501ee0048ecd0336001406b83511c42018c35c8639039e01ec1758ed680f70024766819b06a2388400280d7018a030c00a8ce719ca073c76b8ed905ca0bbc0398ed1008208cc5f3407383ae1f2a003c2d700123b3476d819b000a035c1a88e2101de3b5c1168edf000e000c00887e91009002600280ef1dbe3b5c05c8ed3050a0d44710822d029611840048639223e44a43e2821500320e8a004c0150ab6050c1a88e211dae02e4769822d0296118400280d7018a030c00a8ce719ca0b5c2ff80091dce11e403980791da2010c03d909f0f963b72004c28506a2388411680050816347c3dc869f00121fbc34740b9802a156c3c58142800b001476f408180861ee203dc0150ab6050c1738ed8800b3b8c12680051da6) (ReplayFast.packedGroup 6 0xe3422583a919ca48a48808c95083d056e0848b95164a0bec10185fd02b602fc20b862b00520eac0f4c00d06fa0e346578d75043644040f4415b8212179c59285fd02b605c60b88de91bfe45642eb85df24b105c662a84a3164a2e5417d8487002a35546f192690e8a155c37f8a2b148e360c507415b8bce17f4006837d071a112c65785e124524162084cb25172a17f400685db02120d0c176838502b6105c0b8845885db00346ff845d082e05c630f817082b72c942518b9502120d0c2ee85db05f6080c62a85fd001a0e341c2844f0752105c64a85b30a76025c0ad81a924722f020adc5dd001a056c40041098bb604240e4c45b03921172084c5dd0bb62c945ca85fd001a0e341c28507082e042429c8459060e187c09d8171992a16d2084cb25071a17f41c2841718aa128c22783a9164a2e54006850705da0bec0b881a9247204220b8cb25172a003428382ed0bba176c17d9263100235b464a817102110bb62ee85db0bfa0bfc1808d6d02760acc3c24109964a17742ed8b95040600340ad810905da04ec64a8097178323bc19889cc82b7056c00a8d551782466c9344da3848e116c25184da9b1b179c2f0861908b1360625584da9aeb179c63f8ce49ae30e341da805108bd35be0b183ae9adb14ec2d9453d86e242c220bc58d082e0cec29e44178b1a105a6b4ca1f0aae31126b2ca11091e284a6b0c00d027e11d48a685068a7314e41d9914d215e16ca17bc5df05ee12126afc18904fd14ee840853b1abb186c2da4d598652281a6aacc6d0aae289a6a6c27b118609f26a5c3291399352609f811c9a8b3ffc22c4d418bb64b8a633c76f08b919d633a848b092622a245ccd4118ce126c45c4d41891e49d2592cb250aa6155c5254d3b8382035269cc8eb064e27b269bcd3718c6124c4604d378936123c45a4d3582321dba692cb2917730c8c5dc4d2184364b8a399c5fd001a131421884a3197a1eac8b58733028249da592cb25194d099e08c8266964b156451d4987930e0cc459247a58f4a06ba68fc9870ab22392677c61f08ad10de21b8cee922f245c8224d1586622cca686c10b1ec1340625e8d009a170dc4403c4a1100d340625084f48dbb123c36e4cff886233ba67ec1a302910f761ee8cfd07b60f647864cfda05e0f7c78843dd9e2640fc1ee903099f74b7c0c84cf784f609fc07482bc99e7427c87e47b1866a477a133c7b104cd22863d888a092d31ec44b448018f6220023b7c7b10edd1d463d8875090871ec442147f98f621fe2399c7b10e651c563d8871488d31ec4234428b8f620a2a283c7b10a0d33be3d88e0c8d2b1ec434a4ced8f6234e2673c7b124d533963d892cc837b1ec40de4ce18f624cea66dc7b120b533463d88d8c998b1ec49774cbf8f623c0265cc7b11e0932d63d892ba995f1ec4961420d8f6208321e0c7b1078132963d88d3699331ec469d4ba98f622ea20dbc7b1036d1d263d88748992b1ec485e4c838f62426206ac7b101a900e63d8803898ff1ec483647238e561c8a36ec4cd0db931d67ab8f1e8e6316ec177471d8af21cc22dcc74505a21cf2289c3770e5e16dc2dc871d0a2531ce8ce909a98af126462b4c718af202a413f4c658066473262bd19d221930fe0d08183038530c61a5818b023a048407f86b0985703bc15e437986be0de2611cfd11d8a08a48004c1d845a3dc231bd0a10c5d04b6096819f0c6d306e1ac8280982f3cc471c82291e4530160988f82980706fc08e4bb1891a42c25d7d2671e7d101e72482271c8d0e86203848302a20e825d6c3ff073d2dce2a68b72971315dc3ff4b738bd215f435242ab81520aaa5b8c0b524f118d62458634967f114c5c94b0789f2485a57dc57d0b492bbe24590b0959308cc7464905920a0cc45304a998aea0e442618dec95270e1c9ac4a91820e47fa546d0c10b9e148253ec4c508bd159e2be85670b4928d62e785d1095a320a519c10f0abd28b628281d70a3d28265488a9909162a4a4d4c49514ad266e1ed86ca930726a4516497d8b3a168c812496b81ca476c25f829892d302348564961a3ea2c8a336c32314e10f361ef804906be04bc9a2837a80270f34009866c8b0f15642c3440d881a0e924acca0d1846155460e47e98bd61fa204fc3fd07b6106c90e809e92a712ac25e845e84cf41b422e420784ce081a4a4c57d148d14c62f58530922f413c2d090189003176c40048fd97aa0ca458248fb8916125451142bb81de0d5c15d48f1834e13d216ec6e905b9230e02c8204916f0c9c1918922915b104c1e748a78fb62dcc49d48a1811e425a383c0850e0d159e1ec8566913b2c542458b0890470aa4411811310c5226e19888fc8fe3100c3f84895a0c6167c80f4283810e0a0c8c347518aee1d44970820c912310d408e41ad9fbe176c65d4175835a05d2447c4190b51222e25181209093022c13c475190921472318c6310ea225ac0868b0890cb04fc0844849837a07fc2924843a5c2455214dc0df053520960cb81951f0d0a96152889b02262162403c43119c1200e4018969021e04345834803914e209408988649003042428347fd857a09e23fdc5dd03a91fe62ee82cd22a91fd624c8c02892f325424b8c50851b0a441468fd68fe70c540ea47eb97ee0ca459245d38ba6172c3f547efa21641f23f5c5d90bbe49ea3f4c5ed16e11f8e1948b328393)) (q (ReplayFast.packedGroup 6 0x26e419888dc934326ac19789c491cb271419888e487030e049ac40e981d2096a225c44b0a7523ee35e855118910cae545877d14a60cac19089a10ab229ea29dd1e70a75210e46b85591241112e194844b0ab215445fe48338662263a418c32f120920be08884990e65200652f832515951fce197832314ed1ef699a8c3d093622923c2c32f26451d26917883317622882002c41f0ab2001459b8559000a0c8c5e2471586462e92158d29d0562234408887148e6718243a286e90d4e444416a47158c121d14374851d06e2112235eca170a9a286a2d6c5ad04011a3e1588a11092620ba158c48b09320ac22d9c9bd064627822d6c5011a41163607f8b928a77271c2a689c88a43148429285db19dd112e2258a028a7315dc42144d5818e0ae2239c8370a9a20e2225c54d13fd0e5e4c7833116590cee19888ea856322d42ac883082b741bc2ac807391f6359200acd6f0a41001603980150ade138c00285e5001a1d4400f85b50562422c30182fb062a02dc6e9815b08961ef41cb415b802a15bc03985b5000a0ac417d800d0ea211a430192090e76058c19d831519da056a225c56f094e10e409f847f09ae3dfa1cbc397089615446408c4b21ee232a225ca1f107643dc515439791de15444c8433b894e0eca183c9e1064a2692002c0150ade16d48618015000a107c2a88bbf06462cba002c6e50ade16d42fe9209000a366217fc01f072e112c1c185e5001a14742ed85d50b9e319a10dc4a309010726006820d037a1472039c0150ade179400681c900e60bfc1c592fd0706176c2ea85cf1a6a3d820f4c9fb0652270a039c0730c06005429d800d08d215bc2f285250a3e0e2c2ed85d50b9e16cc19d830703d2136c10d87f3062a12c407c81011e8e3e748259041256a25842598111186d086e2b7852507161b9410d43078b6615bc35e82f6839301cc00a856f0c060bfc1c592fd0706480c2ed85d50b9e0c1c29c81c8860f003423485e5060e1fca17fc0730c0600542c680c90e2a086c00684690ade17fc239831505fe04fc3a8913b0b6911ce06492a30bfe15bc17d8cd70b5a2e6486f816708260c1c26a84730d1d1c5606480150ade180c29285b3071e422c35e84b107651af606980c9001a320c881468f8bca003484f806b80d617e610683ae8b6715bc0068525255208322c6c01500e60bda183c00d08d215bc18382ff06a6335a17bc56f1efd07a62c681e9091e0bda2c6c4950916317c2a88a2286872b641908ac685ef30e42a88a1283d330b42a88a1080e700542b783b90bfa48240b1850125ee003423485e50c060d0c0f48315016e341417b87a50962081c03980fd020a136c10992b5209507a639d86e5036a07a21a1c1c7002a1cec00684690dca07a41a182fb0ade0ee4372838f24120804516908f24c5135626a8cd68a9302ac9098f088a7719dc2e785d50bb60e1c1d1911b001a11a42f2853b0fe616341d58549096116362b7800d15321c5429c45498cee140c2e785d50bb6179409f806b217d14ee33b85cf0baa176c1d185e505f6327c85f453981f2047402e844a889f271c1f7c33111cd0ec62ff84311b190c1e00683b11b82018465783ef060d0ec62ee83b088970034292851f072e06f21f7c56f0ded0ec639b830686a30d4488283f085ff1bdc18142f78a0217f42f2800d1a0a4af40398d4085db058c1d8410986fa32d200ac0150211048e5538325177d0426084812282e3128c95141239476154465041098a92155c52140a185da26ca00acb25172a112c59280a10ae22e54084810b05f616d42d682b30b1a07a4091812120f6131c89982f702821eac950848707de35a400a837121d21bb434d868b0e9a18242db817124d10bde5ca8b25021202842b885b50566048c301821a824715c42d6858d0b6a0acc0f4834305f6130c09191e907f1048e26185e70d1d02865ca80a1036a0bda050c10905fe113c091801f0142440c1d784e10192422a091cb9302460eba227c4a30e6610c41d9931b0f55105e90f83b485ff136c5928b950bfa003420b80d503760bde5928b9505f60bfa0f4c00d01a9042659281e90ae22e5400685b50b5a0acc2c680d503722e5459281e90ae216d4159800d0b5a163406a8343021217f4301821b02824be40d3835905ee0c0210dc4b1254507a65928b95089607a45928b95075e113c10d81a722c5086e0c482fb0b6616b4159861f2116007c10d444f821207a45928b9505f6113c1d781890bfa003420b910305fe33ec30f85b5036a1f42227c60309620eaa0f4cb25172a07a4225c2fb037e0bfa20fc9f1048f0c8c4e641e983d2091c0d384e0848f042405081e9164a2e5417d800d0192034c6a88c830c3e086e67d82fe83d317f45928b95082e0bec0f481b505fd07a617d800d01aa06ec17f41b3818e478a0b8c5570a2e45f44e64109821205c44a98da30862136a0b8c00d06fa0e346578109172a2c9417d820302e207a40d981c106ae1d242d941b389b606cc913821a83d30e1498b800d06fa0e3465780290436136c0f485db048d086e2fc8d611b4905c608484a31b01056e2fe830102761e12084cb95164a17f400682fb040604240ad834302e202fc20b9101192a16d430f84591ae2177c35e8c7e82e3056c0848b95164a0bec10185e70bfa086c0b842ff97820bb62ab926884370d0c2f3800d06fa) (q (ReplayFast.packedGroup 6 0xb0463e80772626056c4fb412d80e604b44ff8bdb17e62b845f7815983e614c2096c0730bda18143a686b309fa2ba4160839d216a13bc0968bf90bda18143a6867104221c4c0708158873b27ec03b8bec84231d1438c87970da201343958beb0e961a5c10884fd0e8607cc8bb81ed0eee27dc217842d073a446247dc8090942376a452c32d1319208e5e483bf17990aa641182a9114923ae44390d317d123561628ac0919301cc2f686050e8a1ba44408adf0222432c5f148958afa0cf243bc5ed0c0a1d1438c84c523b221d61b883290da22ca2431c94f15bd217e93684fb235e21660f5837107c5213e5e78f2915bd11ee23d8bd48d3b33f434e483995c20cc44a847f18652217c58f9235162d1fa627e91768eb312ac6b1843307a60ca48208853077e21623a4c4ab1ac610cc1e9832920822bac1df8b0a8e2b2b64198894a8b0b2c3c2c1c33112dd0e7627e8583073a14ca108c4fd0b0a0842289c4950a25163606c8758889b11342c6451f8192147a1c0c50307011826304918a88a3063422881208d7b185c8734609803e3e2430c804f00a233ea2d9c0631a25153614487f08a77130c9ab439387b60e4a28fc0cd19c111ce09884091625112e98787b088132bac2c98b0c87df0c8442743e398e24a544d343999a522cca195c5750a3d0bfe17f848b093221da17fc87509262e82158c05f073106c62fd8431094606c210ac14d1f1d056e2178214814312c482640818bf610c43208cc280e7028435e82b125c215dc03980810a760bfc19589d90bda23ec0ad83ee865714ec002854d0ab227542f68a1708e6056e08884990e66488c0ad42ff801a0e2c262838305fe099c01c415b8656276447d815b07dd0cae002854d0ab227542398a1702b717b424c90ea80e7028400282b10d7a2da498080730aee02040df815b07720dc41958b7f10721c54582432b800a1af403982b116d215dc04081bf22360ee41b893010ab216cc1f1832313d6279c4ef89e3065627921f1c9bf1666270c4dd89c106570efc20442b1814226cc2ac878480e71af4050800500e60cac2bb844b09c60ee42808b6906e20f8c47e82b1166d0f8e00287e90d7a15641f186090e8a1ba43a48a1e9087268c8f84073800a1af4050832b0aee112c9808b69077201cc47e8b7f1a6e0dc441cd0d1174901ce35e80050c060c4c195855903d2446c9808b6900e612c441c8419208920e64dd832913e50cae050832a906f25f444a47bb8c3e185c2f080fd15211bf63368a57064a2b12336c32f0cd91af60508b248d1f221c19488628d0f12ac19d869c8c4f13fc5c88ae489ff0c843dd429191020ca442e42158d5e04c46be82e303a20a4410a86870c4e13fc216862c87c715642a680a10d1e0f8c41b86bc8aa3221c34e8bde88f72b947948bde87c7129c90a895725450cee0a3930f086a38520bfc4a308f5020605085510a761544599833b014200143018b35223614044218081066623242ac89bd137626745b48577137e0ee4245837115de270437683bf0d1a1bf40bf83e28103179425584bd0796436c0408d712655154605083310aa223ac2a6855911cd1546198833b0142235425584bd1ae220e42a88d1e91ab0cc405088391a3e23242ac8b7a91930284002883116d215dc5e048398aa64cb22a8c4ab0bce0f2c28090db01024caa1f7c8c90aa220e219dc0a11272156419d83ef11aa14ec9808a4691ab2ec41f7c9390ab215341f7833b12ce4c044f8433b867647cc49c433b81420cec19889390aa61564050800512ea260446a8b6902b526060508d1e92eb001449c855906620cbc46c85ed0c121d143748967121215dc1dc88df16d20dc485888e092cf24e42a99108927302844c3893912ce20c4980853a92cf261c49c80a110620cc498088ea9273028449c8b05130e0014418833b0aee0ee45b48371185924e64c380a1000a20c41988967130224e424a85ed0c121d14374833b0aee0ee45b48371216225d2616c63516252ff6198915c93e30cc4197890891e70cc44f888f296f70cc447748eb91d615444c749d9800a2dec4ec4bc181422f045898b050a76445431a4bc18142442a1cbc33112710cee29d833b0a9a15641f7433b814214ec1cb855106752ec605086031669261e05089870aae34e25d2cc5908852b3e5678bde971b0cb44994b7f8bd617b45b74b7b8aa22dfa0dbc4bd036d2da69708b2d843a2842567c32916252a662518cc295170e2c9014a7b871a017422f40a18142299e17d8b9494c30c8c1948b8c94bf17b42f48b7a94bb0efc5204837893220da46ac331065e2352515ca2b11aa0cbc46b4a2b866228aa523c8d714570ccc4ce454980b21522050c0a1136615440914a09898a06da3a3d1a919e11cee39d83250646293a39dca67065e2ab20dbc5fb094610c43208cbc814306dc97b80a0836f284c504800d0e8e1cec0db4747942628240df874694372de424a8b6894130014050856f235648241b8838f040228b45088a1b14122886192832f15a5286e3f486090e8a1ba4958922f2162316a3bed0e50a7d1d1e545877d1366155c52e440f881e1d1a509ca1314ca0cc44844a13865e46da508c5fb1b3127c6197917a90f315e443c47858f0a29841928ace89b3136468049c78bce33fa4d2cc7b099a31b2121c3bf048602647814831920a20c4199892091bb) (ReplayFast.packedGroup 6 0x1d403b80730bda18143a58697052217b4302874b0d2e1d1437488dd0b1620e4090860306262da47a5871507ea14c2148c8dd0b164c0441c4211897a12ac25b833b0aa101d603a82110652219a108c88900eb01d4301831304220a4417082b70b0e210c170c211052201dc03985ed0c0a1d2c34b8d4b0b160ca403985ed0c0a1d0c3578b2f16d22c5419b8ad285230d0c108c21100ea01cc301831305220adc54482e10722294c14e901a8723084414889b905c317b41978a8121a62a12148cae900ea01dc10880730bda18143a586970522281c2c582e116d22ffa170c5ed0c0a1d2c34b858b05c215dc6e381eb064620bc5c342e197a23ca45ed42918bda23ac5ea421180ea180c189821105220b841c8829f073a0adc2559018873b01cc2f6860500ee0844170839106521d2c34b858b26022cba1c8c211068701d427f42e19a960842148c21100ee01cc2f686050e9a1acc3a186f30e961a5c09691991a96162c1488329098a12dc98087f108110a461c88cca842304b403b80730bda18143a586970422162c8cc857705224bd45704291a33215dc03985ed0c0a1d2c34b82110b164bd4530421193720c8c4ee412d80ea189a03bc93d025a499403985ed0c0a1d14096872b065201dc8cc885f00e617b45848c7315ed01de09680730bda18143a287190da20dc403b860306260a441088758852301cc2f686050e8a1cac42f9198842301cc2f686050c060c4c03b812d0e8a1c643688371100e1a1c3a4412d80ee01d403985ed0c0a1d2c34b812d17ee27f42c58bf3073a22043018313036e1a1c5ec412d80ea01cc2f686050e8a1c640968211105904b603980770bda18143a287190da20dc43cb81eb09f613043958603062604b41f1829103e62b548ce8ad723b21a1c56c42918bda18143a287190da20dc427d89b905c231f40f4c4231ac5056e194834280ef071c03a807702b601cc2f686050e8a1cac0f4807306524664347829110b6217c691841910a507a6194882a82b7056c03b860300ea01cc2f68313065246640f4842f1a462ca430287450e56217c216841915ed10be03985ed0c0a1d1439588fd0fd631cc42f8af283d30ca42f686050e9a1acc26288770896159c2398f8282b701dc03a80730bda18143a686b30e8a1cac0398329233207a44e489c510be164c4dd407780ea01cc2f686050e8a1c640ad80770423220444390d710a101de0398075085e01cc2f686050e8a1c64096872b04220e7442f8076873b23245e7421180e601d40ad85ed0c0a1d1438c847b0422435c1ce442f8bda18143a2871902b6180c189842e8acf0e14665442f898a4134251844b1f0604c45678bd921ae2b620adc5ed0c0a1d1438c812d0e9618cc3958743105a280c3bc89fd137213ec3cb86d110be07dc03b89f30ace056a105c329065a235a0fdc8150662214203ac20b00ea15bc301831300e610bc27185b502423d2c3ad90c3208e15bc2da84e71bc2179412c81fb04e21d443b98d2b1e2a00d406e809f07a6410a217c1c7041701d4301831300e6082c8cc85e51bc2374a133c11b023206f2105d19900e601d4301831323ca099c21781fb06524024301904d09622da471f820b227910be301807523ca099c039831303f616bc263807300ea180c1898751209a00d425883d316d2410c71f88230bda10bc1058ae11106434c5f245af84ce0c4c3a88347209a12c45b48e3f23a203e43d84267898a2a2c3a8838b25c207fc13341fb84b2482495482210a1a41349018fc91fe60ea475881fb208d10be41689b921a627e21f7c32921050c86198890282b30cbc422407582b22ca4194807482b301d4486919900ea056419480730bda18143a2872b10be0c841f7442d95fa31cc57643ef958a31cc561415982b201cc2f686050e8a1c6436883711de9056603a815912190d0e196881082b301d403985ed0c0a1d0c357815906520d0c1ce83ef0c0a1d2c30183130ae637846e981250b5e1b621cec5ed00e618143a283430e56180c258839d10aa31cc8cc885f10a50e7630183130d39056603985ed0c0a1d1438c86d106e20e740ac919887df0fbc19b8a5124de26da0acc57302b10e7603a8329098a180c189919908962c5443381311a661ada03ac0730bda18143a287190c060c4c03a88630f2e0e742178121085a243c4288ad70abf043c7a5442f80e617b430287450e3204b42b988fb038d0e7603985ed0c0a1d1403a87150dd21c643cb842f073a14c6487885114662b5a217c0730bda18143a287190da20dc4096857302b217b403a871500e618143a287190f2e10b456e86dd15b510b6198915080eb01cc2f686050e8a1c6409680750c060c4c5fc85ed0c0a1d1438c812d0e5613ec3cb86d103d60dc41f18077094e1dc46ed8dd280ef1b441b884fb0bda3bd4170807715ba2b543978ad685c327d463989f2825b2a1c3cb91690cd207c4529407580e617b430287430d5e04b403a8bd915be220409882c10ef60b8203ac57300e618143a2872b0dd21c643cb86d110be0dc40ac839d15b22b5403a8ad6873b07cc16989f50abe27da0acc8090bae358a096c073025a21f4428888110fe0564416412d80e6180c189812d014108464278bd8825b180c1898073098a112c0968527180a2f642f686050e861d14395871917d61e5c368804d15d2056e27d86af0bda)))) (q (q (ReplayFast.packedGroup 6 0xefc2ca872d1269129e25383310a4219a403985ed0c6919a6253833111de129c2f683310cd225e486988208cd3129c03985ed0c0e0cc43a586970b162644253832f066214047fc89088c6b181c3a5869712ca45942ca8668894f249459980730bda181c3da84a70efa189c199863506e2483459746359666189c31a87670eb629545788b6915d51d9e59987670ef22da4586475b8e9a1acc3ad477d8e9a1acc3be89bb0eb712542c944a79666129c4e686270eb6483448e475b864e483456545958aee371a253c7b516662734313892506e218d41998b2f1b8e187c2bb8a59094e48543ad85948f6b148459989bd0eee189c2bb8dc716010e5e1cb8abc8f630cc449547a38666293a3b8c77706620cbc3b847a186620c8c4934771a45e23fa290c38b0ee2121c29047718716367c3b847799642189c58f477180e61de41c58a8b0f4228ac90686030ee20c441118b268f4323cc8bd8a4e8ee30a5c2f686050e9618cc3b887a1065e24142d4841911f11e8659988310c4e20023bec77d13851e7e1888da08efb0cc4471477b86221bba3bcc38b095614823b3c76712311dde5fe89128ee71dcc198832f101d1dce41e833310211dc63b38901065e24623b3c3330662296a3adc41509e911ce24a84728eb3354c67b474984ae122a2b4c4970ad22d94623925b14311cc63138a6c8e5f126446641f98dde07e2391c34d19f6016427f4715853a3f02389d21f07651b66047808b01861ff2018c02f0062142a350c555132d1a760c4816704f91a3e45f88bd1182189c4384687a13e236a1a6c34d23fd19e650e8c430aaa31422b3c5f30acd19c661d8419181119a646f89630b1624aa167c3bf059d18a64e9841913a1161e2c3895b08562572167c2cf0e46162a313cffd22f2162a2d7c9ed13ce27ac4f4889513bd161e213842512d9159e35092348aa30a7435241f9a01e3d2c7c18ff31d6207e4815453198c2124c45f45078dda0efc813436986d237ca27fccfb015e031c86c44e38192165a24bcc5321c2313a245d35504f511ee9198c7a886710cc127447389322312225c57d194110de24b88ce886710cc21b8547134910de64084cd18dd10ce6488547191910be8fd86068627186430b802920b20c4a10acf55042a3b1a162c2c5148910b6107881e88472ecc21b8038881338d41138e3687eb3e340a68f5287df46fc214439d8a02341430b851c87233fbc0a88f6c86e71ed45f380d91e250d1e1a3852b0a5a40f21a3cfe90a523fd21a1c3431b6a39ec1168fc086873f845648faa86773f4481082331d890cde19b822d175d0cde79a814d1edd0cb68148f8105b63fc2189c3f90c550c3e06f828505461a8c8dd91c725e50b8601f803d00050b2641b90672046168483042c788da40f2127c24f192d0b1650683bf1451093e1278c86856f40f47fa852d20a90a7e6368493118d0a46683850719c9092e2f4829283f716ec22341e98e62092a0adc08f011609fa03ac4fb1a4e21643cb404d809a07ec026807509320a440ad8bd3065a25920adc29102b601d424d804d03d20a7c4038371097a06dc25b88a50ece0cb44c2429f9a2a25fa0f4c04d17e206dc25e880717f612dc1b881e88523013403a84991606056c03a849b009a2ccc1948075090e1314218845706e201345f881b7096e2fec0f4c76717e9056e03a8493009a01de3f18bdc809b056c026807682b7013403a849902b607a45a5832d125507a60ad80750936124c026829f058a07a415b8290858b2d345a782b7897a12da14fc15b00ea126c026807316a607a4148880706e206dc8fd8d2717190a46196893083d3124c196892c82b701d4039804d092612640ad81e884230dc40858a7c83d32d345a58a091dea47ec1b8838b1a4e2d42026c04d233104b640b848b103101360f4804d025907a6026807509322b8c0f480750926013410882910aee138a148c5ed00e6181c3a287190522201c1b886d107dd0a461948a9c842307a403a8493009a084425e84b70e2908460f480750926013403985ed0e2a0a7c43141e980ea126c4a6804d809a219c1948210809b01d4108804d09324a22026c0750926084424384c5009a07a426284b705220ca43d1429187160f2c6b1811b0bb6336c0fe80b883d312dc148404d898a01d424985ed00e6084430387450e32180c187817b090e0adc3ef82c70bda01cc194804d161e0b140f442c790ea201a026c5ed00e6181c3a286ff06760ca45878aeb0f3e1e8427d81e91a4e41dc2df82c9058e0dc402683731ac618a42198b0b0cf20f4c1df907302ca3df215bc49b0bda181c3a28719090e0a44218845706e20ca43688b1c85230ca442b4211911201d424c92cb00ea126c2498603061e17b403984c505220adc18986070e961a5c25b821113ed0a4619b85ed00e60a44170433785822352189c7df0bce374c62a8347248600a2170c07509362e2a108c4b7260208442c58bda856f12dc5eb429f9a16349a148cbf903d3181c3a284fb1a4e1cf41b881e883f71f8c442407580ea2ccc19481fa84170cbc59941fb80ea300203bc8690652213203ac07500ee056e1948abe80ef01d45578323167501d603b8075025b056c0fd407780ea23dc148812d00ea01dc03985770bda18143a586330d2e082c14f858b065a169c2bd82b70efa371a15bc32912390a4603a88f7025a) (ReplayFast.packedGroup 6 0x77e23991fc83ab01cc0ef81d5070a44c40ef8ccb0e8d0c1e0c483ae83ab44c40ef84c7037607542bc80a90c060c441fc8389211602dc6ef8094842319a43b742078ae242da0eac6050ad2180c10881d50e8a081c3aa41d58a1a1c643cb898303aa1254183421189f646c46f341df852607ac898844d090e0e640ef81bf07de16dc3038745063a084497643efa0ee17b42d88b7883bf113430281df052607ac2d784fb07dd0e661cc8292889b1814226856a8cd300dc877456b852607ac2b54605837e44c20efc6030fea077a2eec20305250db61c28c551ac6254c1b691e907e116c683b8de70bda126c43945afa0ee379c2f68a1a873307ac80a83988ad741d459945578cd2439a2a9c2931279111e1bb84468a632174198881c8a4329641998914813307d404c8efc804f29d401345138a961a7a27fca3521a9086e218821a82e303240b8440f852a103a260c05718610a960bd82a4891f0b2c3fc42afa3a21cea149c0730526003c1578bb9089b4ae40f98323240e2edc27d8de7093621ea1f7cc930a26313a157c1bf128e0a4a0f4c71903d10a4e3a3800f1652273457b8557225a0fbc59185131612219c24d860b0e8a1d3438c86b305262cdc7a68b330da20dc477a896085270abc3e587a90d6e49040c4829287df06fc896429387de134a133c531091e126c4594247848e154c95242479356156455041e986ee07a2103c607065e40520f3c3770a3107564c181f103e626a20d7c31106b502e64c583311651028659981f31479003e00785950d1d003e2d781e7001e1a3c050838b23ca15aa050c1af03ce028400780730c0616443de8293062a1812050c1af0d1e15dc0078073014202e428285b1052e1b92050c68f03ce180c00781af00e6091c2f2838f0db23fe405081bc835f1a3c00781e7048e1794301900b06161d442e781af09fe081a0d7c00f0d1e0c2c3a8900b03ce091c03985e50c0602862e7844d062a04fc050413b827e0752007c5af0982079c1238603001e0e2c1e584b71ac60c546e592ad039d003e29081e7048e1794301868f0aee1a9405c85dd0b9e14143ac8315089a099c007813b035d1b9612b827a8d4b16bc34781e70c0614842608247071e36147fc81bd1ff2173c2bb85e5062a11343ac800f027704ec1a4409f81ba027a290c5210b5d1a3e0f391988ce330348588c108cd3015c3a445af83ce24f227fc13f089b0c543344267843e17fc33492c5001d079e12385af03ce140490682e91b8e3fe430f861706fe0e2c2fe85010bca36146728caf089a1eec27f923883cf16bc0f3838b0e8e15dc0ad856a8497176c1338f6083cf16bc039874705f6079c14b875b049616bc3a382fb03ce1d6c14b80730b63182c3a586330b61079e0f387468b6316c43388323173e223c5db467196662dcc59745b1978a0c8c59b424b84960a4c3de85b10d4919a62ed85d50ff5181682a85b1892e15f439745af942615dc2d78dc7055e0a5c56687ef16e60c9e4c88327177d16be50981e78aee079c13d40cf8b62033a2c5c4c5003e046c67d45698ee22cca224cf2f1e8208cc72243978e9618cc2b48784848f091c55f83231691091e026858b072e11242bb85af00e617b4303874b0c66166c6e382468b5f0bec5254247848e16ba2b4c56906460cbc53a87f314f2225453745699666009c372889510010e5e1cb85e5098215a42c5c449136515a62bb872d0c4111261cb84490cd215a43968b888ad7131405c82671bd515a6197832314fd11262248779072e1d1c2bb85e50ad21cb461480731b8e17b43b2874b0c661d1439584970d4a169414b867104f6189c11f8c070ad630d2224c7470aee371c1cb87470aee17943968c290892125424c87790d1d15a622487470aee0e5c3bc85e50ad202e42ea8c290f7915a63bc84490e8e15dc1cb80730bca1ef461487af073511263a384490172140427b877d00e617b4302874b0d2e1d1439585770ef2162c2b48497047e455c352458b80e617b430287450cd20b043a38449017213dc39e85010bca15dc1cb872d0efa30a4213858b0f3e30543138c128f3f17b403986050e9a1acc2c9458b98f2189c63b444986e21df41cb87470aee179433480730bda1cb461487791b8e4b842c882210892125c3528fd5044e4012224c5ed0c0a1d2c34b87450dd21124917879f1826162c60a479f8bda18143a686b305a63eb4107859318ed1df63a386690ef201cc2f686050e8a0b043be8371017213dc39e8c87084e314a3bec0730bda18143a286e9190e48bc629477995161de417d804c8ef3482433480730ef20b0419783230fe629cc8a58a708ef319a43b8c32f24491d9e1c5920c8cd319a43a385771666371c59b8627165d1d6e2bb85e518521cb62ea8ff88dcb29541928ac28cd3013431ac2fb0e8d14862b785e5185217548054027804e296a1cbc6350a420e5c90492a9044201343018669055e1ea407283310f3e2362334c63511e614862908635809a0e5c3729203171e1ea48dc4521872e18d40268521072e01cc2f686050e8a1ba490182fb06e21dc231ac04d090e129e37292a2872f129c1cb8521094e18d48878b048c6b129c59b84a70662264c49082c100e620c42bb897b084e37446e3898e894f129c31a8331136a2ac459983310f462adc1df85950e5a2aea31ac937121624a446c88f3125e)) (q (ReplayFast.packedGroup 6 0x49a02ac07f006e3db46c3809f00323f9c1d48e87029a3ccc88b8fe50336019477f80dd1b1207140bd818319ea3e6407b80551fe2042620087ed1fae09ac880405581ba020c04f8fe907fe1fb47eb88a105163fd47f5829523223442023d11705f900de01b8055008e3a1a02ac1a3028a007c32540479fd200dc6e58f331dfe06a47cc817d00fe068c0a2802d080601140a4809f1fe600140238feb02ee0d1c29f8cb10c2a23d42d7404787b60e4c023854f009100de77f81a3006e01fc0a1802d080603747f4806903460d0479983351f3205f40a180f1006601547f287ed021101560d18143005a0d5c8628c98806f01fc88b8eff00323f9c03f803702e605ec79980450d1e11840d1867b05963fcc006809f1fd24cfc7f58cb90d2a01543778e8716820d1c0bbc41304a505ce799868f05ae068c04f81c3069e0d5c7f2867b02ee0b2c7cc817d249a042612b8fd6806f00647f3805f0d1e01fc7f9800d02e600dc07c90ab02122e4a0b9c05f222e0c120aec74f042101fe0ae817b1dfe027c00c8fe702f23a1c01e8fdd02e63e9c6d0807f246e1ee20b9c15d02f63bfc04f80191fce05e4743803d1fba037403087dd0c7646842c6809b1fae096492440f981f22cfa0aecff3013e00647f381791fba3bfc041809f1d0e4a9c01e87b90766190c136867f0e5a1eb427381c5032606941b982871fc9036e3de9085086d012606e875d0139011e01e87b90c76468406e809d0e4205ec6a140199dfe0f7c1b88019008e036c88b804881b7100c743806307be03740418d871b12445c7f280db04b224ec32791a10cfe1b6c20e84e70b3630ac0ae91850326068c9238f6d07220a340a6826b1e661144310415d84b224ec3228fe50806361c6c481b5198a05cc146829504d63fd43108cf5197e104c0c38f331fe23fac0ae8f9882e73f9406e80830d72066c0cb8f6d21ea3e6206dc40307be037404f817302f61ce4327867f01b505ce88b8fe508063a1c03183df01ba027c06d86e10dbe19fc8d08739063e0ae420180dd0106361c6c483c51fea0a5435c819b032e3db40b98f98878b32fc23584f30fc50c7e6c391171fca3a1c03180831b1246147fd8193034613547cc9293072205f414a8f331fea114423540db883a166c15c40499fca023404780911f323f5c1f8831f0f7d011e00c8e871fba3bfc02383df0c92201c36540479fba0f1474340199dfe0f7c024864b003a007c0298fa71fe614441e68fdd164e036c023864900321f521e6cfe907be01241af83cd06f60d1c35f8cbf223e3fc43ed846d08c220067d18f6c8807100c2008ff5197e3fc2325c09f2115156e1ef855a81af062477f40c7a23e1f6c7f440c39b0e3624310409f81d6039c77f8fed1fd20ffc04f80c901863a1c6528fdd01ae031a128c4610fb5035e1eb809f01ce3bfc7f683db1fd60f7c98b8fe6818f3fb406b8ff30fba168c68e409f813e3fa406380c91fda3fc45d48eff04a23fac32580c701922ea477f80ef1fba200406380c917523bfc0758e8701de3f743658649078b46ec3ee42519fda03bc7ee80c701922ea477f80eb1d0e10041b183db1002266c324864523021ad498384cd0789027e7f880e71dfe03ac0778251013e3faa128c0eb1d0e00f40778fdd1fda100406b881108361c843708da123421b2c12c825f04a120467f680c90c970f5c1ef864b1fcd203e20d83d70c951d4e7438da10ea63e9a405c8ad1fe91f763ee87c89013054c799409f9d0e00f47ee8fed08020f6c04f872104b2097c1288da0900309641328800900f036c12c880184be3e9c128c2511fad1ff623a8f6c8ff717948e747f9851600423fac59120a90c1665783048a3b17542bb83870a3907ee28b869b03f51fce3409054858f414c1638f848fe31edc1cc88028fd7446c89247e389ea187c2da80ef25451f7e44b88d1083223123dac4af07651e962f48b0722a51e060109332810f021c3c047a3840635fc2acca3f0ab228dc8de8a628ab328e451b8aa2858b0a4c16245518ab215423cfc5bd0ed10cae195800e85c30b8493c477d93de272a3bcc069011210148c346f584561bd23b8ca95142a2bfa3b7c06100b6439a3b2c32903e6280223dc47b18d914de2a584f90a6d0d863ad928506c11d6e1fe83d90db51c0e332911f08da102c3818df08eb3319484f434d8e4e0d323aac1470292007c063908a87e7054c1f981511e35089e7e89021044e40023a8cf3b1d3605347ba430b81864b6418582bc885b10b44094749826a1d243a8814f02a639341178e488ea30cdc746822f1d4d1d2610a814f02a6397239ec9d30262288a22dceb508b51cbe03180691d5515c62e885708a8b10542a2472d9fd2102c7f845238a460832281c38b0496147209dc5e50bb6175428185ff195e04ec01c4523843e1a3a0fec5770a0a07f429146e58bb6432463f468f8bfe1a3a239c2cd08e5033e2b785e5019e18822bdc57b24291a8635088ec8d4b2a5c08989068d3f177c16582cd1a8a1164084811c8ad315a441481f310791a3e16692e8839f05040d381cf198d0f4e40583d28bdb128c08485b182360e347b045afa55e47e22b8c5db0bbe1e922b5c8b715a20cc44a245638ac6298c1928ad08ac70cbc2b1448b83ca122a2b4c1f524bd11ce21c8864889b023c42441098212336a1f7c6b1112202fa1ccc1d50099) (q (ReplayFast.packedGroup 6 0x3fb42748e87080200640218f33007e49e4321867f101d01167f387c71fd1005e9a392788017006400b807b00c20344743800b1fba194468d82590105002e068809d04b23a1c00b807b00c2010c799807901ea3e6404680f31eda002c07880491fda03740228019013e01543e683d707b646ec7f58367197248640ec8ff11fae10040bb82bb1fea3f940cf808681a3005c03d8061211901ee00b87af009201ec04ece8700321b52041c25f24923f5a03dc259013e0ae408f40799fda005c03c8fef00f6010c799804500323fa404183d7013a045c3318683262e3fc423184e9093902767f6804900f201ec00b836701060f5c04e8ff301a2167440540d19fda3fa41ff80dd00863ccc022801908421b8c39a86e0813b10f47f784e70832036a041cfed1fd20ffc03c8fef00f603740218f33008a027c04e864f0cfe106c27480f880f701e47f680dd00863ccc02280191fd60f6c04e86490cc2045c0218f33008a3fb47f78feb07b6037404e864f0cfe0ff420d8489267e3fa203cc0791d0e3fb406e80431e660114049801905c2034436a40798752005e7f68fe70e72192433091810032010c7998045002e10fc03c81151fd21ce432486c3230219141ef808300d203dc1af87db025e0dec31185ef03da151c1618ce280f3010c79980f301ea3db47cc81a904a23fa200bc7390c92198406e80450ab6005c08b40499fda03740218f33008a006403c8fef00923f9c22087390ab6192400b807a809301e42cd8fed00863ccc0228fe907fe01241eb83db1fd60d9c90c8fed1fd20ffc7f7859b0032027c7f884e90ed605e474340f787fe03da03ccfe90b363fb40218f33008a0ffc03c8fe701ef0f7c024407987523fb40218f33008a006474387e51fce1f3402a863907ae0f6c7f581091fd201e400c87031eda3e8c08080f6823f3a1c7d380191fba368494b410988c2024400c809f07523fa47438fed1fe61f341ff8639223e0e7c1d28017068e042420982531ed9042600c862f214203fe04f8df101f30a2c7f840f787be3f9c06e80431e663e640be80f5008a006404f81791d0e1b5493c80d18c76197c3f340bb8f8e48ec39440b5a4e637143ad40b18df60eb202fc1950032199406886b90cae059419c82d7068a3f9202ac7cd01b21f82021c7131fda010c00c809f00aa3f9c02f83a91d0e3fa4058826d023e42247f880f11eda11b431b8df081633fb474380e11fd200640bd818b1dfe00f43e686390c76468404e8d1107ae3fac07c8f6d0e0601e698b8ff080ab015490f8e8680ab010c090801902f6062c3f28efe8087010c1d9804300aa0eaa021cfed087a027c2298fe700f20f5c02186fb1d0d010e00c804324e618ec32c83791fd101e62298fe71fda10f400c8fe906be02c405a8e87008601e493940b5813e1bea058c4531fce0f7c1a58efe80f336a431d40578032136c95a8ff0808f048408e80ff08ad00667f68019008e0624743404780ae011c00c809f00f2071427984bf1fde096c4044079808e00646c481a5034603dc7b681c7029a0d6c4518f3280af011c7f483ff0032027c6c38d8900ae139c07b81c3018a01e474380b50162027c023805701ee070c03c80b501760d3c6c48d870032031412c86210e4e09d47ee8da125021d4a07bc0190312068c7b680471d0e0e440a68f330956048203cc05709ce011c7f483ff0032361c6c481b9018a3a1c0708079016347a4058918f1e660f5c00f805b029a106c7f38f6d0dc60d7c0a2918108c20e7a03ccd891b0e006402380c51d0e03841a78fe907fe01a439386211f4e09bc13a8078818b039484391da80af00640c48fe9013e011c0e281a31eda069c7f8846d03423e6404281a51fca064c85281c707fe01a400c8d891d0e03840a68f33069647a445183d7018a3f742a682871fea461c2cb91810fb1011e7f483ff00d2006404f818b030a063c7998f99008e3a1c0a681531eda3fbc0d18057039603dc03f83ae81ef06647f8847509b501fe1a78e8701c2361c6c4862100b6027c38483ed1f4e354467c826f00f33f746d093211fad015e00c818b1e66011c74381531fde03840c28f99031e3fa41ff8069013e361c6c484f11fe218840cc80571fce016c38483ed19f202bc3a98fdd04de46ec1418fd680af00640c28f9903163ccc0238e8702a63fbc2788ff10332139c0a68f6d034600fc07a80851fd2015c03c8feb09660d8203ccd890032063c6c38621008e3a1c070818b1e6606147cc80f502f63fa41ff806907d23d9c1a68fd71b421fb488b8fe480af0d7c07083ff00f22f9c39085b30c860f645a3867f17523fac21084130b023fd2023c189003100de8f4805703160d2c0e6829880333bfc02381a71fe2042401b8f6d00323f9c7438391029a3ccc22981a51fca01fc03280dd0106361c6c48ff301ee04840c681b508d630aa084c0191fce015604f8178808f00dc7b6807f1dfe011c02a8fef07223a1c7f981091a5a3f92084cfe908ce0034201806501ba020c0cd81091fe232fc7fa8347107e460420641099fd2037404184e901ee05bc7f583db20fd03de7fa83470b3a103a02ac0191fce01fc01b8f6d00ca3bfc06e809f1b0e36241d48e87029a3ccc88b8fe500aa070c3358c3f02f606342788f990c423fc407b810880ab00647f380371eda0ea4743814d1e66114c02f8055037e) (ReplayFast.packedGroup 6 0x211442e81ef106900ae3508988802f462403e8968801700fc50890c70002002c0218005196214b402580171e1e00fc01a8a11008600148638001196214b47558043007e00048638a11000a32c429582d70a1a00ac024859b0b224042021c00b007e000416b80351d62005c0258f150092403a005c035016e00fc00580430d1e17fc2f28059037a14e486f8caf009e0c0a025c035007e2844005804303b2148c1d740178096050401f80350ca2010c347801708d2445c33d4017809600d405b800b0bca005c0ee81db009f11dc1d94017808600fc3478a110016005c0ff813b0a71005e01f8a11000200d432891e10b2e005c091404b807e00d432880430d1e17fc97d830305fa14e423482ba80931c943e44043807e28440218001002e033401f8a110b31010e048800d2086022c78a816d07b6411a01fc00b006a11840eb803f0a4e2cb416b872f00860234047808b0122003478a8eb1201e410c81d8f9f01b24c9c20286cd2302428444f8f8305f240ac022c1970f9d010e2f2803f0a02002c0eb8b2d006a02dc95e85f8807f1cdc005c03f006a482486380432016141400582210ef5002e01f9203071e402c1d1800f218e20340de8c271966482465885050b9e176c09f8045043e121498b84150015011601f920905ed010e1d1800f218e010c4d8803f05f62812021c3a3001e431c19789ca807f0e8c00790c70ac6431c1d1803525c23fe4280821f001e293434285910635001e006808b011e355c0038792806b00d41c7908c806b058c1d18d9f218e003c2b1401b8bd201cc1cb86068033000400bc3c9056d002e52e8c8880132444191893e8003005c0bd800b1dfe3fb4000800901c200d2004c0091fd6006c7f4930724a2190c00b817b00163bfc00080431e660064959803585b23a1a00bc01b00023fa40048feb00863ccc00c8fed006a4244743803f01c2005a01acfed00363fa40048feb1b0e36242738035008a3bfc06e83db2685011607280c507d625aa01acfed00123fac7f4840500923a1a00dc0010346027c00d81c5006a006c23080010346361c6c481490ae20112024c0091fd6010c7998019007e038405a92791fce190c33f841b07ae0f6c3c38efe808b010c70a8fef03463ccc00c809f038605240d490cf1f32200c09688ab02c20bfa01ac01b08c200040d180091fd6010c7998019013e06a413681c51f323fc4259881b09560a9200dc461000200247f580431e6600640bd801b1d0e00fc01a805503523e6402b84f11fe23fb40cc84b301c24b9201ac3b30037118412080019fd2027c7b68001003611b42338ff11fde09b40bd818900163bfa00dcf6d00123fac7f4930700863ccc00c86cd214204dc3b6933d05ae3e648f78fe480033db47f480091fd6010c79980191d0e00fc000801b260d000674380011eda3fa4230846d08ce3fc47f784f1034e010c799803f00123fac7f48363080a00647f680e124f218e4321911f0d6a19fc99383c7083a15f49278ff480033db40008fec80371b3492890a10c862dc4969400187ae010c79980f300123fac7f4836300d2022400c809f07b60f6477f8fe700b61e1c6a8878302f6063c7cc8195006a03840718e871fba0ea413482711fde3f5c7d384670002074c00d4035832a010c79980f31fd200247f580350cce457c893877902d612cc7f881a7175210547fa8289051e3f741348fd6806b06540218f3301e600247f58fe9080a01a4044801925a637c42338ff11fde069c1d48e87007e49e403f805f0c7100267f68fe9003200247f3804b1d0e49cc321867f0c72447c8dd80e100c6013c0248eff006a04bc03c8f6d1f4606a40d1801f1f32021403d8199008901ee1ff8091013e461c06a84131fea021c2c082891fae15747ee83d71a7901e60278055003200247f3804b1d0e49cc31c866501fd01560218f3301e203cc400404f80123f9c00c804f0c7249cc0258e86809f118400480c71fcd012e06b804980123f9c0218f33009211840258fe91fda002c06e83df0fb60ffc0bd817d23023e64371927f0499012e02480931d0e0364743846100123f9c01a80431e6600647f482e10c72447c332873f017a1cb496987fc8093010c79980491f3205f40054049806a06a47b6814b1fe2010c79980f300123f9c00c8fed1fd20ffc6f8846d0cde494439f4009806a010c799801900123bfc0848fe91fda002c06e817d1f320ea474382e10c7206a47b68703008b052c7f8403580923bfc022804f00aa3fc47f780431e66027c7f48463006a02b41eb83e51fda3f9c3ed9345009500d602a8ff11fde3fa40218f33006a3e6407a80491dfe00640bd80bb00123f9a022c0551fe20edc0228fec80ab490c0248eff07d20f9c061403580aa3fc403c817b1f5200d484e40799fda3fbc0248eff00aa3fc4208867d1fce010c799801921ea3db407987290cba447c9848fe880ab012477f818500aa012477f83b71fda01147f784e90996010c79980e507ca0f9c7f38a49088213d44af40559fda012477f817b076e011407283e723b615e406140459d0e0384022404980863ccc0c0800a808b3fbc7f580431e663a1c01f806300323fb4274840124f21dac31c863f223e196c02a804900890156382911f080213a47f5801908263fa47fa84630b3a10342978bad093e160430384d106ca1c1c25d40499fde))))) (q (q (q (ReplayFast.packedGroup 6 0x3e41014027809e009c07b8202804f189402780df004e044c09b812d00be0acc951405fa19e4214111835300260c8423084d5029205147958fcb1f563da416d805e825b013c06f802702263ecc009812d028b04bc3b941378aea3352096c025025a07bc0d58f3f046a3d52096cf2b1f8206ac14e82a880ff492c03f85e0821b118426d8ec51c82396495a813100bd013e086804f02c6421486085cf15260ed41f5838906b21e22027c579009e062414080ed2545013e2bc80df004e044c009846109b633540128013219e43042fa804f0f6e04b42a5836e809f17d4012801308c2433c09b81f3044611ec0274137802611847968f2b256a04be2468491188104b623087b700be21840f985f3058213ec3cb83310e2e161c316410d8af2337206fc027210a131c38580df01520d6467d8ead0555037e0a59085004a044c38590cf0026009c2308cfd01be04341018111188212440bb8f69238604c41ac8a690e2a2d9a086c1ef03e6150c01a40df840611840868f2b1e32119426d8f2c804f044c84281210bc604b4097801301be009c248814a825f0d6415540df82260484263921f0e1600940bb80df0e3a043206fc5e3025a037c090412d824219345cc8ead0a3a0252089ceb50d6104360f9926881bf4214867817b004a0d541ac818b03063f2c1a18fc11df63e5c98e81691f6900964e68b7b002620ec0128491037e0342012c02509fe273450f80131076433c19180850262273a042c11122da3be201dceb51ab50096842810d0026433c1a7835506b206d40dd81bf0076004c23090cf210a20ec1a785e306aa0d6467e80250262276a012c25902f634fc7c38f79050e02147b481631cb202bc0128ef2815f09dc1b54085850e34fc0bd883b0df23bcc0c4818b030a0dac1378e591ebe0a6c3a8403b88c233f40bd883b0406044c7b48f871ef2260c14386f91de606240c280af1cb23d7c01d80df010a20945f383fb099e13747c64113826204dc4da410d8bc605dc04a89b28027004c8b98a2681130bbc2dd8446802718940094087865e06aa009c161210a433c8638087011207ac3698e3f1d5a051c086812f041e004c4338b0f06aa0d6404c879d1b5a0cda009c10d219e42140b090c7010e0224097820f025a3ab40a38e3f0da60514009814f06b2054a009c145010e022410181610da6063486390cf1032004c089847911320e3422d4145821a433c0b090c7010e02240f5812f041e04b47568147040638fc36991391c6e3cd478d86a902a21a5c45780131b16144a096c1eb00e204bc10780990b090436863812c8113022490f9085219e058404487810442061a044d0cf210a0584863818d0326021c0448cfd06aa04340b78ab5161e083c2a590cf044605120b7d0cf210a0584863818d0326021c67e808906aa04342c181f30a960cc4496820f013205bc7e9410d92e22c445b68c69021a07cc78c8f2705b6088c79040998a961a42044c867103222c444688af0026152c3d480991081021e86085cf0112431c7fc80868113431c0b08089210a433c71f816109fe0484863835919fa058c3a44193832603de07b90c0832742140c982030af206341ac816304fa0764102838907590146090805107dd064e842818d032615e460d4193a18e021e0b08086831b06241d94013916222bc2a58012823f0d6408f418786b2025a009c86710de22c4457801311690606033932882a7054c19b405f90da017c4958111121505f60a58866829f3a340a78cfd1c9104be0978ab4825b2c440b0812c82ef1734860417383e60ddc16a86a90d561a2c0fd416f82a2054c78c411f823e0d0a0b6c32f108d004e10782c10be213e40f987690e2e1c7c35786890d261ab416f82e30a6a14dc11d823d2272066c14a857f05420534009416b83121c6c140416581920acc963416183764a8a0a5c32310f505168018f71029e054479c921f1d1d04ee756864c826f0cbc4cf412f866224b2096c33112e103fe0c4805308f1021e290832f113501de45c867500ee021c24384bd21b6333a043c48701fe021c0968493025e06fc8fb412f865e0ca4097412d90ce0cbc4254077853e04b413380770926233203bc07716660cc40df8972825b22e427d8073026e2c54198832912ee06fc0964137892617ac43388bb0c0e41dc21585b8825f06fc541412d9112124c5f0412789e6333a04fc4b9013e12d42b3411f824e0fcc08f814f080d049e60b8409046608b4790411f87e636ba08bc4310c810456248870c82132ccc0398796820748846474047808e117a080c331102d03fe0d6800e81f30e8c0b187b481ef173c54940f58d361702072c3bf013d03760b18dc681b706940e7407f820601fa06bc5091a410356116830e8103128c04040d196460c8c5db40c7829a3e2a02ac055074503161bf83b8818710c42f640bd9ef63aa40a68f408177252452540b58ade1b5a02ac38700a902b693085a6813f472491a409d9976003a044c0891031024e2b7850281130cc44334087871612f41e584ab00ba011a041d23d062101fe173814680fb46c451d8aa503de2ca203dc5591ad500d62b4803480f317ec0d884a32401018e5b084191709017e087810d1565016e59980731a4d015e107800080ab15bc92b404f9e5a3cdc1148e4280972e145c0857d1705010e0d28fe2807f26fc0f88a58806b) (ReplayFast.packedGroup 6 0xe2c654804700460e2c01680730072007452f86070e8a1a9c08585910076128c0dd84c1035e46b41aa83c104f200c40f5832322722d0a023c02300720e2c3a08047195100b6011803b071a128c3d384bd09ea136426b804d023a00b469d404d837e00ea023c6d30aa500ee01c8ae7003a013201cc4a3003a00ec309402389460bb4011403190ce2c8c59b849b122d008e00e804f0c26007404091d90c3e1d0454c8ef5008e03a413f860f009e128c011803924320f3c1d6803108f900e607485530071013e0238a9909460ab40584047a3b2187c3a08a9906960a0201cc30d19620f74506805716bd00c606486c0805f128c00e85cd086217642ea81171b1900762188047014e0074251802f006217fc24080610bfe04fc84680be806300742f38047014e00bc2ff843119e500be8ec8a991dea186402e8761074e128c2188d490f55007605380470bfe10c42f38087003a00bc04580310d7a178200ec087009e3bd41be84310b62017c08c801d012217fc2f38039012e354c0f083150c2e357c05b4097803a024402385ff251e00740488047028217fc1a492aa810f013c77a837d086216c402f8119010e035c01c4087803a0c2c226404f80be128c21880871a8a013a043c05f0e8217fc21885e70c3e186404b405f89461d0405380470bfe10c42f38cbd010e2a641d8927d0c3e18641c6805f02b6271c04c401d89461d0405380470bfe10c42f3801d01561d840618cbd010e49f430f8098818710c42ff84a30902179c05585ff0e82011c1e98431003a029c3b08031074e030c0f287cb03c602440dd86c10e820a4c06540ab8946011c2ff84310c2e175430c8d8d08ae351402781190146120436080be803b128c3a080470bfe10c43d5817f027e00742ea8d8d248602ac07586c0803b128c21887ab027e1d0402385ff0bce341c3c580db003a030c1488d450c3e025a00ec4a308621eac0a0813f02fe0074066811d037e138206dccbd1532187c1c6815b0071032e2c88cb10d0a0064520831b058a0c5205fc0ab06ce1b1204bc0970aad02ae05b90f90051029e2ff87c507163bd4053878f0435029e1c58ef50f8a1d0402380a70ec214142bb8556814f186425b404f809e047204cc50b0d0e025e010848a812312942ff90c0808f0b2c02380970946024204bc4310af2029c175805d21cd02462188d450c3e13143b78cc30ca6155a023c0470122128425e869e81230b2c02380910186071a048c0970132429404880db09c2379204cc0470596030a04bc09705960b3402380390bb221e42ff83590cd2026430f80c30862179c08e845d0f0e1c4204cc2cb0bb217fc21885e724f6353204bc577008e0b3416583830071011e2ec8879012e128c06680cb0862138423f82f505ce011a04bc5d9059a179c3d384bd0c42333c2b98c03059a17642ff84310bce057436c409182820bd4173825c810f0df454c405f809e11cc2ff8439027e05d4242404f827e17fc4459200808f0034048808f011a0b941229042806b0c8c16a86fd022221ea019c38f06fe32bc2f2850101ae108a013cd171a321882009c625002500960eb88c2802742141ac83b3253e433c00980250066009c01d812f006a11840d984e304460b241279065200208bc8104035894e00d484283b30312011c3d48013006600ec013812f004a05948458021009e152c1ac825509062a9a027c3b3094e062402387a924d100d600980330076009c09790cf08c20ecc3aa803502623e3a01ac3b3006a011e07f8202806b004c019803b004e04bc1d98189004a433c3d48a6b1fa5009e1d9818900e200ec01290cf10ce009c0b286fb02f21c6c02787a9006a05640b6854b01323f4c7e68f2f041e0c62013c033004e1f7c023404f82f2013a023d0cf002611841d98755004a011c8308f8b08ce4172023c8cb0a9e234201dc05f0076011a02fc04723aa1c4c93e404780be0ecc0c4805302ce13fc3c486d3008e475422c405f80be105c22d405fa10a0d6402f90cf010d017e3d780970049013e38d8a8c806707049514027804a004c23090cf004e219c02f8033009e33f405f81bf01561ebc52480f921ba132c06f890314d611c49a440df8c621e62055c0bf210a009c43390cf002611840198cfd03820d64012805f009e047c98e81bf25060884532802101560e8205fc05f006602fc1b68120817f06fc0194051834e3f8a019c01308c2136c01984c700a2062490f8cfb003e4232028c05f004e00cc385820300a1021e312822280a3004c842886716461244012846106b2258419d40338026421401388671646124402f8025219e00cc3c086c700a20d6410e83428067009c0198013210a219c5918491004a1184867835902c642344b08d93044d00ce009802710ce2c8c248805f004a11848678033017e0432019c14700662e644b0821d1845017e013801308c2433c02f8087098e130c06f80f719fa0436090801310ce2c8c2488461219e25841fa810c81ef42142bc818902c6306a06fc05f0d9e004a043c013004e219c02f8b230922118438e896109b6385a02fc579097e021c8974027804e12fc02f871d010f004c230908509ea23c42728355082200a202fd0cf002611840138cfd004a013c02f80df21ba132c1b680f70242021c3cc40f783e6240c01a8a6b08e21dc206fc1bf004d017e07c8026809f)) (q (ReplayFast.packedGroup 6 0x343a78d7f1b5634241318794802f021c00b801f0fa2147c6fe401f8bce021c07686c1024a18742f285e3040601b41d490af0312007c93882b50bba156467d8d7f005a343a036c017010e03b4036401781a6021c30e85e50bc6179c30d8081215e483c0138017005a377a040c1250346444c04085c30b96178c04140918fe2009a043c087011b049486140878bc617940928203010e049404080010bca080c0028d7f024a179403e40018bc617941018311199a35ac0008559045207544d040818e6e088c092808d000a0202046c1250bca178c043c5590ebe0d646b540819a8e377a03cc20f1e7101ae080886680bf04d40a68c1d017901560638ec280930c8c1978a6e806b017c66b8055019e00d402f8db9016a0bda01aca6719ae00d480585cf1a8e184201ad0c700be36e405a84ff14ce2e6406690df0c32088c00980490c1a26cc01a800080bf299c2b7805f0dee28b41dc9209071e080202fc06b0a02017a035ccd714ce4b5c6fb405f8bea150202ec057085d01663d08abe8077133408a40358246083c39d40098bbe0afc3c8845c800f140419580070012284c01a85df059616c41004035a5ea187c1c5911b073a10d4391811b0b59002600385010656002419182ff00ae1d1435381eb06461ba401a887b0b7e469437e40078012015c3a2850106461ba4980931f06e201dc00387c321621f02003c077000a15dc06e839b0a02031402e930100120c8c00385e519ca14e484a82f1000a0e6c301887b00760852004c05f2602446c0048a550a024bf459b92f50c3e01dc04e80570e9a1acc2d68a7b00d612ac59140098a02017c97e8b372602027488d92f50c3e01dc02b874d0d6616b453d805909562c8c03583330b160022035d1f51e99017e02f85770e8d017e02b87450dd22c5444e8b09222a42c202ec1ff072a003a019c0330771015e00293050c15013e5d3849910f500be017812a808b00bc8c34015805e0a9a005c02f21e5001e00385010029001e2fe8611071e035c005820106fe001c006838f195e17f42f2850101ae00140058163016e00cc682851b0392013c1c5803b824e12c2005c007001a48346e3861706fe179428082e9195e3fe43b38d8f000a446c2fe80d725c6083470480fd0f760f4c059803b0016475c483400b90063c940f7877c800f446c28085e50bfa378402280d725c6002c8058d8f241a371c17487671ff20dfc7048007041a32bc07e87bb1e9602cc1e9803b25b61a92005c50125c6058c81d8e0f00160eba027c10501fa084c46940459c1e140419592e320760054005c1631d62146c823800b2086104c3f5400b81c20ffc00580690a4e4c9c36691812142013c24785d305e60234807902b008a3e7a027c38b1bc214042f285fd1a0a0da46f082d701e2041408380fd1f063e7c7a58195029a04ca026c37703e605cc2de85bf0a2e44ac2234049887617943ac806a80870444399403d976a2c6a016c803000a1fc200cc03d1b72363c17d8019044600b43288a4b0b22013a016c611007a00640218d8f05f60ab43fb859106ae36e41118001005a17dc67e804d0a563acc7c29011205a3c5c11882db009101366c786110bee006401e8db919fa088c0008a43170231bc46582311b7d010e6c78db9044618442e782fb0dde3fe45258a3b0a8e290a00cc02d007a18442e785f71b72004c6c782fb04b20ea467e822302c6487c7fc84ad0c2a010c02b800100a242942cb8019009a0dbc7928f450dea3d0a02bc357000200340da87d109b610cc1fd832d20523f1c81990390456085a021c0eb21160d6c0b580430c3e47bc8c4404f809e40742d19048809f16742cf9016809b0b1c81b8f172092229c81e402d831236e46c78223005a1bbc1388650805b0bec6c786110b9a00f452580310b9e17dc6dc85e319fa20ec01681b5034a0d6c1388ff91476151c227402d81ce07140c7836b0316333c13a802d0b22136c219859f027100f601786110bee36e40098d8f04b20d3c67e8f8300ca013c1118001007a039c026826d20a2015c0ce83570ca2406c1428e3d208d015e01e8d8f1b72013c11186110bee33f42e6835b114609c413481f8809b00f4027804d1b1e36e411186110b9a178c17d80af0dde02ec3fa403d805e363c6dc804f044600040268eb10c2217dc67e8f8305f609641a78f15007a036402b83572056057c0cd861500ba05ec0da809b19ce19141fd818080bb42942cb801880af3ac406c803d0002194480d828505461a8c8dd8804809f00bc00983a9206a36e430885f719fa3e0c0328d8f04b2088c0b1921f031200047e48f4b1a563c5482381d101e640ec49d835f067d013602682ad1d62363c6dc82230c2217dc17d8cfd1f06232c0a68f4b06ae47444ea86ef0fee03ec1728b44809b3ac46c78db90446000430885f704b20d3c328901b13aa289406a813119fa3e0a023c54b19d500ee5998af512462c64568824314c500e60888c40805f00bc3eb4031895e004a017c3230f6500b679e8f77029a3a7a011c01d004605fc0db81b100f204f40b884e08047008c01c801d007600b40ea856a804700bc35b8039003a00ec01681d500460e2c342859106221fca016c03b05f6008c1c584a3086200b493e80b8805b164401d803900460e2c0178741003a179c22a802d06221a0482a868504e60a4a016c0390046) (q (ReplayFast.packedGroup 6 0x740f98d58803b013c00a801d004201b42a9806f02322cfc02b87450dfe016c5998d63164647b401e406f80d2013c010806d0aa6018402b87450e3200147b083710da21d94599406d83d601a600280570e8a1c6428c8371009e1e5c0308109063a343448f406180ae1d1438c8005009e008414981eb0a320dc40308f610212042c18e4061800a015c3a2871900420a4c0f587971599016e02d806903a9016e010919e809f0e6401092b100b6013c95b8060809f015c3a28719000a0bbc2db804e80b74ac402b87450dd21c64002806901120ddc17781e70b6e0b4c02d406980420a4c010800500ae1d1438c81eb0f2e3082033c02105250186958800500422f2c62b8888809f015c3a2800506ee07a402d402180420e6402b8745002a0184191887b004e1cac38c8005174e013c08882dd00ea2f0a030c0210732015c3a2800500c20c740f98b7a80c3009c31840218732015c3a28719021207ac3958b33002a13ec00286d106e20f8c8964015a332075402b87450e32001400a91b10f2d005600a9225166500568cc81d500ae1d14197871923620422005c0150c2e00841408189002a185c010827b24820a0405282ab04b2134c05b842900ce0a148df834f06aa1e0c01483c30c56490c89f8d9d07f6002a010c617002a028c03090e700424522030c189049100560b180b7069e0d541dd802906b218f4034825909a60a1c89f80610c56490c26f83fb0826191c00a85a10b1d018630c80270152448c1124053821e3644246916e808f12a40094001800201fa020c00107a500de0008094805b00042f0402b8be616aa013c7470af214ec1c28306804b044416e8732803f109407a8ef8802f15bc1d1911b070e0e042a48350802315dc36b400d81c613ba000c0110bca186c000805304062cf40ec869c8003005c00880010c3a17942f1861b003e0ea42da818905020fe401685590eea003200fd305002e004400085e50bc6186c6bd855903120a0200bc017002203ac000861d0bca178c30d816b031205e418a83f90bb9005e0008db11bbe35746ea85a31bbe00046d88011149608d40b18d6a802300440008d5c8023005c00885c70b86150200bc0110bca178c3408cdf1b2a178c2f286811c2200046e1822d149616842c88e1c802300042f285e30c36082400886811aa6337c6e18e11002e007c6bf827b046615644d789ad135616843d2401f8002179430d81d7003d005e2f282590406005a008c011004a1794101807d1afd00960088cdf0022380401280110a4e000430d8e11075e011c1408d7f0efe01040138e0b195637d2012c0110002370a008c001004a33246de85271b6e0ebc1d9802b0002011c6b382370bc6179459a83ff0bce18e488f83a508c20c4418a84b1000a06fc008402b800236c4012c527004a00ac2d18dfb075e00dc023c061018100de11c8001269a17942f1861b1aee01045b58e050efe340c1408265048e1562015c0250472292a012ccd90b46000430e85e50c36292c11a8cc103ae0304012820300c20fe465b8d4d19a64c741ef80050019009e119930280230cc4008401f9a9a080a00bcdab04c235fa000c5e3248a00040398dde8003178c07785e5002e156409282bd024a178c46980010c3a17942e385c30b9617142f3861b06b20d5c6ef8681166a19e40888541004e228c6e583010431005e2f188d301de18742f285e70c36005c09282bd06b2377c6b58b350cf23ab403640178bca080c00b83590ebd00462f285e3005500362f285e312b1000600080810019000600f8359001a000400f861d0bca171c2f185e70c36377c0028017024a0ab459a86792242234c0888027024244cc0da806f0022487c23740178bca178c101807a8003005c02391e109aa007c7c9800101de334200bc00d0b8e005c6cb9210802f021c1fd80d3001a005c00f82ad0a4e118430e85e50b8e170c2f185e70c36172418888d31b9e333404183a50d92449c1ab8dc9011634c43d58dfd029a151420887f9004e086489982b1006d022e041817b0c3a0cd40a183411a9e03c40c8875704d2366a043c01f269e178c6628311036a020e30e85e50bc6179c30d81210121005e006801f03aa020c14985e301024c746388311002d020e00690e50103171c908406d8c9a044401340478bca049410185e3008e377c6b580730ab1011e2f18310803f023461540178c3a17942f3861b0f6e0484013400d801a17942f18681002e003400f402d8bca178c3d1401f8bc616443428e1c802f179c00685e500e6164470e8497002e48fc6bf801f005a0e6402b87450e321cac2b28047166607cc05d404789f208fc30e861b0afa15b43688b37184a0edc1b881f507ee09a4555402d994615f4653401f80e6164470e85e5003e00b464d401f80e648fc6bf823f0bce164470e84970c3a186c1cc80570e8a1c6439580a10da24d4c5dd8371183e0edc3e983f6802f00342f380730b22387424b82971b56005c65685e5003e00b62258c9c803f179c24b80730732015c3a2874b0e3218cc9a98c1f005a007c0568b36805b01cc2b0839900ae1d1438c851503d61b441b8872b07c62a9c1978b2a803f20cc19892dc802f179400b857d194e2cdc1cc80570e8a1c640238a4a802f17946518c85084e2ccc2f48073073213e402b87430c5a0b4483b400d8bca049400b808f0116) (ReplayFast.packedGroup 6 0x1437886ad00060b5433986e70d5e004c243802a8067001400a830916f900b600280150612000c1608b7c800300140018013090e009402b91a50dda1a2c19880150612000416088d9000e24ca000c0050006004c243802500ae469437886ad0ce61b9c35782d5008e001400a800f0242000c1988013002e0c24306802d00662364472801f0262143c27b80011e3d00ce00280150612000c0098487077a24cc015c13102ae00aa016c00500060cc4009848711c20ef44b74025800a000c00984871076009401684450b7e10941de8047115d00b600280031076004c24386ed0d16001c4634025800a1d1c012800b0c0a00540098309090e15dc01e842721961b9c37886e90d5a1c3c01686d7119500b600280150612004c243802910e2164c4354029800644e48ba9176804b001400a800310760cc41848013090e003c090881305820ef42988009044610b440f854f1e7100661988002802b00146dc80050c2217dc00180191536001400c800f0dfa001400c80030646000c43d80150e75006e19180038036000c57b401b800a009400d80351651006e0028b33003600c45918013090e2cdc20c91dd007900960078b09000a006c43380311646004c243914f0dce1bcc0128027a46a00f2012c0051b722afa00dc0231629000e001800b00361e14001800b14ca000c385800b24d20014012886700061c2c0058023064a080c4db8db903e2155467e8aad02623daa012c0030016008c563832514b1006e00280172385002e005803680070014011800f0006219c0908025165200d46dc8a93074613dc71f8b3300362be448a8b1318de26fc55a810f0a9e01e200dc8670046003c00d8b01137a2c14559854f0262083c67e8f7080372494002886700622c8c0098487139a364402986ed15762af434b85ef0a9e15f400d8532804b001443380030046003c88d8db9161e2bfc48d80531571000e0028003001e42a47d98db910ce04843bb89250a1a080c011810f004a00fc1ac8f24804b014c55f4003966e219c0078121004a000c4e685550abe249200dc10f1b221bc4375867308da0552001c00510ce008c1848003137e235c02989b48007219c0118925000a15541848013001e04840188487021e006c03881890eaa01441998a9f00063d3c7a88c75114d00960078b088047011c002402180722c8a00ec005002618348b388e280370014007812106121554722801b0662219c023835919fa439402f401b86b2112200bc00f002e048400d863107a1006e00280170b9a184400984af031219548528312802f005c304908c802f00146dc80470b9a184467e839b07aa00140238013095e136c2c4819d00ca0d541ac83bb0052134c143913f0c7a102c236804523020e7c1d2835d0a52438c209858e801f003c0024015800a04c400984870109001e3cf83bc800b001c1918004802310ac01d400f895a004a004cdb9002100160028bc6800f2ce4002c015000a003c0048007014e1d1a007c005002a44c45ca800f0f1a024a007c03d0012001400a9131004203443a391370dba03440208323065e2eac053801b14ed002600a8b9500420014039841f0c060e2c013800f03d6005c3a382fb00460164300805d0e8a1a9c0048331132a264401989988013002c262800902be07f412586e50059005e0398005002a009c007801d2602180c20f8b990622051c87281630ca234bc1574015804200546208005002e1d1c2bb8073004a01dc30587450dd2015c88a8442804b005c002802516d21d1a00ac04f000a00845ca8025002e1d1c00a85771b8e07ac17d805b25361ef4629804311a1016e2bb807316d2446c1dc807706e2182c3a286bb0dd219c420c83e10079013e0028021004a005c3a3807316462c2424a860b0e8a1ba42bb8b69077214f458a401580e6471430387450dd2313c00a803c803b2cb40eb8a10802f005c0918017009e001489b8326802f013c0128b95000a107c00b82fb226e1fbc0198acc802f47ec00b805b15520074555405b841647ec00e83251789005e00b82070ced013e0128021172a107c02782fb024628840398aa914fe2a3c27e805d0e861abc3a2872b007a35cc18b870114d9013e02c8323176e4ac424a807300ba1d34359874b0c66016c0278b310b262e72027c04f1789016e5de859317350166039805d0e9618cc5918b37166601840278af080af109c01e404f8c4e018c57d40338c4e016200ec01d0e6100968988021009e2e54002805b0e8e015c3a5874500e615dc89b800b001e07ac068817d00ce001c0128b3700d21e6c01940698c6615ec19e4025804a4ac2033c0570e8a034495880250083015c3a5863300e62cdc599804100c3498419e405b8042077a027c6351729010696a8af6804344c40df8b94803b15f42a840158aee2da41dc8077246100166928399000a015c3a28719004200542a981eb0f2e250c08440158732015c3a28719000a013c00e8435002a1314034804102120c74085806104ee33ea020c01d0bbe07ac2eb85d1004201041cc8005007a016c301806723460efc18a904280d300742eb87ff009d018600e804f086201dc1cc80570e9a1acc3a28719000a00f43cb851902120dc418e83290216254c0338be109da2fc200ec39900c2015c3a28719000a013c010806d0aa600746ad83710da2468a00ec06100d2)))) (q (q (ReplayFast.packedGroup 5 0x400786051882004c00a8017003200243fd830916aa1064243803d008e2d948ee8b6280330014000800f002a0c2400187b1000a000c160801f001e003400480010c0a310400c8955007a011c549895b09ee027a00fc001001e1ddc1eb8605001e005c00484c9199d0026000800f0012007c016806a803f001401180090002003c3028c41002a0c240018025005a007c198892b058200f404f84fb214d00b6000800f00161bf2012c001001e3112004c001001e30340028009008e00040078c32803f0004007934b00050026000800f188a0004007860518821064004800d8002003c45440098012155400181f308c200347e7800f025204ec7a8816300a9003600280090aaa000c0f9801506123f3c75681471f150026000800f143d000600180010222001e0a58002800300140018013090e0cc43a38025000215dc003800d001600f421381bf21961bb437386f10dd21a6431986ad0e1e002400e801f1e9a1334016804718dd00b600285770b360054184854f0052012c19e401f8aee166c00f8005002a0c240018b75191e44e41df81eb1ff2040c8e9401f800a00541848029245a2dda004c0050026121c86586f10d5a1b9c2138577002a0c2400f8b59001200a460c401f800a109c00187630dce1bc437486ad0e1e011c00286f30aee166c00a83090026121c00e801f00522d5c266806309d5007e637923516b50076002801506121b5a006c0050aee0054184800d008e1b5c00280150612000c49a8c6f058200ac77c400d800a0054007812125c2166c18485270a9e088403c89370afa16447ad4007800a000c003801d001a007c01e800911d21d8c21388e70fd21b9a00fc0050aee000c005803d0ec6109c00486e70de2007c505401d800a15dc0098487003a06fc01e84272196002437386f1145e007e3568028803b007400a400d800e106401e857700061d8c21386ed0dce1bc434686ad227200a40f585250b2a0dc41f08a3c800f001400a8309000623640df800b007a00244e989d113ae1d8c28389d4800300140128747000600541848013090e015c8d28001037e002c003800d0c52001400580030026121c8d28a3b008e1bc43569139003e1064507401f837e000c62e801f09f628c2006c0050e8e00040df800b00060094009848700ae469400386e90e1e28ec3768633001a0014023802500ae005418489db000a000c0098487234a1bc435691390a1e007c513400d800a011c00a83090026000c243800f1ea216942d4930f226604ec1448f8b05623f3c39e905703ee07b42c99315001a0dd401789d0800f0014376868b0026000c2438007005a00cc0238c6d0057) (ReplayFast.packedGroup 3 0x14004800300220b040068001003a04440b9802b0035007600280110dce1bcc000800f0033011c0138c2e8023004400c401b808e31aa00cc005000200541848003001e2d9c0888d79008e2dba008c005001a00f4023800f000200446208c63004235e2008c0010006003c3b18c4d01ca30ba006c005001e0004001800d1816224c08880191af2004200cc0050006000400a830916ba0b04449800f18160444004802b0023011c607400d85f6012400140098002292c17d89b28003001400f8017003200243fd800d0002003c3028c410006006c4f08b9717460cbc20c8a710aee00f400e804700220b3c637401f800a)) (q (ReplayFast.packedGroup 2 0x1c088800d0012013400882fb006a49a200cc00f00220bec33680028023001c0028001002a0c245c280110de21ab4373800d00120004001800f05820064620802102e600746454019800a004437886ad0dce1bcc000800f0036006400ec0010006044489c832303d61e142bb8595007a109c0148bbc8037) (q (ReplayFast.packedGroup 1 0x5400083090026000c2438ce906461bc443d867302aa04c43d04007800a011c70d8001800a00c400280070016005c8e180010f09001e00280190006) (ReplayFast.packedGroup 0 0x172a003c00080031282001401880d10002000c4138005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34555 : (runProg 6 (evenMask 217) (s34555,get4 s34555 0) p34555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h63 h64 h76 h80 h84 h87 h90 h93 h99 h100 h104 h109 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s34555 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4708 u63 63) u127 127),Z7627,(R u1 Z3 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5123 u84 84) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3069 u127 127),(R (R Z6646 u99 99) u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z194,(R Z4832 u76 76),Z194,Z194⟩,⟨(R Z1128 u94 94),Z5237,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2239 u99 99),(R (R (R Z5831 u63 63) u109 109) u127 127),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3491,Z6805,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z424 65),Z4930,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,(R Z5377 u90 90),Z1390,Z1390⟩,⟨(R u121 Z2535 121),Z6080,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3737,(R Z6964 u99 99),Z3737,Z3737⟩⟩,⟨⟨(R u30 Z669 30),Z5039,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1744,(R (R Z5502 u63 63) u127 127),Z1744,Z1744⟩,⟨Z2832,Z6400,Z2832,Z2832⟩,⟨(R Z4171 u84 84),(R Z7254 u28 28),(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4747 u76 76) u117 117),Z7727,(R u65 Z22 65)⟩,⟨(R Z967 u84 84),(R (R Z5157 u84 84) u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2055 u36 36),(R (R (R Z5749 u63 63) u117 117) u127 127),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6713,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z271,(R Z4863 u76 76),Z271,Z271⟩,⟨Z1201,Z5300,Z1201,Z1201⟩,⟨Z2269,(R (R Z5856 u63 63) u127 127),Z2269,Z2269⟩,⟨Z3546,Z6830,Z3546,Z3546⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4949 u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5400 u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R Z2610 u116 116),(R Z6152 u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3784,Z7082,Z3784,Z3784⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5059 u84 84) u93 93),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1788 u36 36),(R Z5542 u93 93),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2888,Z6464,Z2888,Z2888⟩,⟨(R Z4279 u90 90),Z7367,(R Z4279 u90 90),(R Z4279 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4775 u76 76),(R Z7755 u28 28),(R u1 Z38 1)⟩,⟨Z1027,(R Z5185 u84 84),Z1027,Z1027⟩,⟨Z2151,(R (R Z5773 u63 63) u127 127),Z2151,Z2151⟩,⟨Z3357,Z6744,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z317 7),(R Z4886 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1239 57),(R (R Z5327 u90 90) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2390 126),Z5974,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3633,Z6871,Z3633,Z3633⟩⟩,⟨⟨Z538,(R Z4969 u93 93),Z538,Z538⟩,⟨(R Z1579 u63 63),(R (R Z5423 u93 93) u109 109),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2663 u99 99) u116 116),Z6224,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3854,(R Z7126 u116 116),Z3854,Z3854⟩⟩,⟨⟨(R u80 Z804 80),(R (R (R Z5080 u84 84) u90 90) u109 109),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1885,(R (R Z5581 u93 93) u117 117),Z1885,Z1885⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6524,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4384 u93 93),Z7518,(R Z4384 u93 93),(R Z4384 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4795 u76 76) u90 90) u117 117),(R (R Z7844 u104 104) u116 116),(R u65 Z71 65)⟩,⟨(R u30 Z1081 30),(R Z5205 u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2189,(R Z5798 u117 117),Z2189,Z2189⟩,⟨Z3415,Z6767,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z341 7),(R Z4912 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1364 u28 28),(R Z5347 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6024 u116 116),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3690,Z6895,Z3690,Z3690⟩⟩,⟨⟨Z609,Z5015,Z609,Z609⟩,⟨(R u1 Z1666 1),(R (R Z5463 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2732,Z6292,Z2732,Z2732⟩,⟨(R (R Z3996 u76 76) u93 93),Z7185,(R (R Z3996 u76 76) u93 93),(R (R Z3996 u76 76) u93 93)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5105 u84 84) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5624 u63 63) u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2964 121),(R (R Z6564 u28 28) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4524 u109 109),Z7584,(R Z4524 u109 109),(R Z4524 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4725 u63 63) u127 127),(R Z7638 u104 104),(R u1 Z7 1)⟩,⟨Z917,(R (R Z5140 u84 84) u109 109),Z917,Z917⟩,⟨(R u7 Z1993 7),(R Z5713 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6664,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),Z5244,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2243,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2243,Z2243⟩,⟨Z3501,(R Z6811 u99 99),Z3501,Z3501⟩⟩,⟨⟨Z436,(R (R Z4936 u63 63) u127 127),Z436,Z436⟩,⟨Z1427,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1427,Z1427⟩,⟨(R u121 Z2548 121),(R Z6094 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3754,Z6988,Z3754,Z3754⟩⟩,⟨⟨Z683,Z5045,Z683,Z683⟩,⟨(R u100 Z1751 100),(R (R Z5513 u93 93) u109 109),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2849 u63 63),(R Z6412 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩,⟨(R Z4184 u84 84),Z7262,(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4751 u76 76) u84 84),(R Z7738 u28 28),(R u65 Z26 65)⟩,⟨Z973,(R (R Z5170 u84 84) u109 109),Z973,Z973⟩,⟨(R u57 Z2093 57),(R Z5753 u109 109),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3321,Z6719,Z3321,Z3321⟩⟩,⟨⟨Z293,(R (R (R Z4867 u63 63) u76 76) u127 127),Z293,Z293⟩,⟨Z1207,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1207,Z1207⟩,⟨(R u100 Z2276 100),(R (R Z5862 u63 63) u127 127),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3568,(R Z6837 u116 116),Z3568,Z3568⟩⟩,⟨⟨Z493,Z4955,Z493,Z493⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2619,Z6180,Z2619,Z2619⟩,⟨Z3800,(R Z7088 u99 99),Z3800,Z3800⟩⟩,⟨⟨(R u71 Z742 71),(R Z5066 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1859 100),(R (R Z5551 u93 93) u109 109),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6484,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,⟨(R Z4292 u90 90),Z7492,(R Z4292 u90 90),(R Z4292 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4782 u76 76),(R (R Z7762 u28 28) u104 104),(R u1 Z42 1)⟩,⟨Z1044,(R Z5190 u84 84),Z1044,Z1044⟩,⟨(R (R Z2162 u46 46) u58 58),Z5780,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3375,Z6751,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z322 71),(R Z4895 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1251 57),(R (R Z5333 u90 90) u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2396 u109 109),Z5986,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3644,Z6882,Z3644,Z3644⟩⟩,⟨⟨(R Z544 u76 76),Z4981,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z5430 u63 63) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2668,Z6244,Z2668,Z2668⟩,⟨Z3861,(R Z7134 u28 28),Z3861,Z3861⟩⟩,⟨⟨(R u80 Z808 80),(R (R Z5085 u84 84) u90 90),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1895,Z5598,Z1895,Z1895⟩,⟨(R u121 Z2952 121),(R Z6534 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4400 u93 93),(R (R Z7529 u28 28) u116 116),(R Z4400 u93 93),(R Z4400 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4800 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,Z5212,Z1105,Z1105⟩,⟨Z2200,Z5802,Z2200,Z2200⟩,⟨Z3425,(R Z6774 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4917 u84 84) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1372,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1372,Z1372⟩,⟨Z2459,Z6036,Z2459,Z2459⟩,⟨Z3708,(R Z6899 u116 116),Z3708,Z3708⟩⟩,⟨⟨Z620,Z5019,Z620,Z620⟩,⟨(R u65 Z1694 65),(R (R Z5472 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6360,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4084,Z7211,Z4084,Z4084⟩⟩,⟨⟨Z859,(R (R Z5110 u84 84) u93 93),Z859,Z859⟩,⟨Z1960,(R Z5629 u109 109),Z1960,Z1960⟩,⟨(R u57 Z3020 57),Z6580,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4640 u109 109),(R (R Z7590 u28 28) u99 99),(R Z4640 u109 109),(R Z4640 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4735 u76 76) u90 90),(R Z7651 u28 28),(R u1 Z13 1)⟩,⟨Z935,(R Z5148 u84 84),Z935,Z935⟩,⟨(R u71 Z2018 71),(R (R Z5724 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z6682 u104 104) u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4853 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),Z5268,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2249,(R (R Z5846 u63 63) u127 127),Z2249,Z2249⟩,⟨Z3509,Z6817,Z3509,Z3509⟩⟩,⟨⟨Z456,(R Z4941 u90 90),Z456,Z456⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5385 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2576,Z6120,Z2576,Z2576⟩,⟨Z3760,(R Z6995 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5050 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1755,(R Z5518 u93 93),Z1755,Z1755⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z6432 u104 104),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨(R Z4200 u93 93),Z7291,(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4759 u76 76) u84 84),(R (R Z7743 u28 28) u104 104),(R u65 Z30 65)⟩,⟨Z980,(R (R Z5174 u84 84) u117 117),Z980,Z980⟩,⟨(R u121 Z2112 121),Z5759,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3328,Z6725,Z3328,Z3328⟩⟩,⟨⟨Z297,(R Z4871 u76 76),Z297,Z297⟩,⟨Z1224,(R Z5316 u90 90),Z1224,Z1224⟩,⟨(R Z2291 u76 76),(R (R Z5868 u63 63) u127 127),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3579,(R (R Z6846 u28 28) u116 116),Z3579,Z3579⟩⟩,⟨⟨Z503,Z4959,Z503,Z503⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5412 u90 90) u117 117),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2632,(R Z6194 u28 28),Z2632,Z2632⟩,⟨Z3818,Z7096,Z3818,Z3818⟩⟩,⟨⟨(R u71 Z749 71),(R Z5071 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R u100 (R Z1868 u99 99) 100) u116 116),(R (R (R Z5562 u93 93) u109 109) u117 117),(R (R u100 (R Z1868 u99 99) 100) u116 116),(R (R u100 (R Z1868 u99 99) 100) u116 116)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6494 u28 28),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,⟨(R (R (R Z4310 u63 63) u90 90) u127 127),Z7501,(R (R (R Z4310 u63 63) u90 90) u127 127),(R (R (R Z4310 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4786 u76 76) u90 90),(R (R Z7766 u28 28) u116 116),(R u65 Z63 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5194 u90 90) u93 93),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2175,Z5786,Z2175,Z2175⟩,⟨Z3382,Z6755,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4902 u63 63) u76 76) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u30 Z1293 30),(R (R Z5338 u90 90) u93 93),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R Z2422 u63 63),Z5996,(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3651,Z6887,Z3651,Z3651⟩⟩,⟨⟨Z555,Z4986,Z555,Z555⟩,⟨(R u30 Z1608 30),Z5437,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2675,(R Z6256 u28 28),Z2675,Z2675⟩,⟨Z3866,(R (R Z7165 u104 104) u116 116),Z3866,Z3866⟩⟩,⟨⟨(R u1 Z814 1),(R Z5091 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5612,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2956 121),(R (R Z6544 u28 28) u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4412 u93 93),Z7561,(R Z4412 u93 93),(R Z4412 u93 93)⟩⟩⟩,⟨⟨⟨Z141,(R Z4806 u76 76),Z141,Z141⟩,⟨Z1114,(R Z5225 u93 93),Z1114,Z1114⟩,⟨Z2212,(R (R (R Z5813 u63 63) u117 117) u127 127),Z2212,Z2212⟩,⟨Z3437,Z6795,Z3437,Z3437⟩⟩,⟨⟨Z387,(R Z4921 u90 90),Z387,Z387⟩,⟨Z1377,(R Z5368 u90 90),Z1377,Z1377⟩,⟨(R u80 Z2487 80),Z6052,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3715,Z6906,Z3715,Z3715⟩⟩,⟨⟨Z626,Z5024,Z626,Z626⟩,⟨Z1712,(R (R Z5480 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u126 Z2812 126),Z6370,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4132 u84 84),(R Z7225 u116 116),(R Z4132 u84 84),(R Z4132 u84 84)⟩⟩,⟨⟨Z877,(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),Z877,Z877⟩,⟨(R Z1972 u104 104),(R Z5634 u117 117),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z3033 57),Z6600,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4656,(R Z7594 u28 28),Z4656,Z4656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4742 u76 76),(R Z7693 u28 28),(R u1 Z17 1)⟩,⟨Z943,(R (R Z5153 u84 84) u117 117),Z943,Z943⟩,⟨Z2044,Z5733,Z2044,Z2044⟩,⟨(R u126 Z3198 126),(R Z6704 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z267,(R Z4859 u76 76),Z267,Z267⟩,⟨Z1183,Z5278,Z1183,Z1183⟩,⟨Z2258,(R (R Z5852 u63 63) u127 127),Z2258,Z2258⟩,⟨Z3521,Z6823,Z3521,Z3521⟩⟩,⟨⟨Z473,(R Z4945 u90 90),Z473,Z473⟩,⟨(R u30 Z1450 30),(R (R Z5395 u90 90) u109 109),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6132 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3776,Z7039,Z3776,Z3776⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5055 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1763,(R (R Z5534 u93 93) u109 109),Z1763,Z1763⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6452,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨(R (R Z4260 u90 90) u93 93),(R Z7322 u28 28),(R (R Z4260 u90 90) u93 93),(R (R Z4260 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4765 u76 76) u84 84),(R (R Z7751 u28 28) u99 99),(R u65 Z34 65)⟩,⟨Z989,(R Z5181 u84 84),Z989,Z989⟩,⟨(R u121 Z2125 121),Z5769,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3351,Z6737,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z311 7),(R (R (R Z4875 u63 63) u76 76) u127 127),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5321 u90 90),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5956,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3611,Z6853,Z3611,Z3611⟩⟩,⟨⟨Z519,Z4963,Z519,Z519⟩,⟨Z1564,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1564,Z1564⟩,⟨Z2652,(R Z6208 u99 99),Z2652,Z2652⟩,⟨Z3830,(R Z7105 u116 116),Z3830,Z3830⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z5075 u84 84) u90 90),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1874,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1874,Z1874⟩,⟨(R u57 Z2940 57),(R Z6508 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4352,(R Z7512 u28 28),Z4352,Z4352⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4791 u76 76) u90 90) u109 109),(R (R Z7821 u99 99) u116 116),(R u65 Z67 65)⟩,⟨Z1076,(R Z5199 u90 90),Z1076,Z1076⟩,⟨Z2185,(R Z5793 u109 109),Z2185,Z2185⟩,⟨Z3388,Z6760,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z335 7),(R Z4906 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1352,(R Z5343 u90 90),Z1352,Z1352⟩,⟨Z2434,(R Z6010 u104 104),Z2434,Z2434⟩,⟨Z3668,(R Z6891 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z5011 u63 63) u127 127),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u80 Z1649 80),Z5457,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2684,Z6272,Z2684,Z2684⟩,⟨(R Z3918 u93 93),Z7171,(R Z3918 u93 93),(R Z3918 u93 93)⟩⟩,⟨⟨(R u65 Z843 65),(R Z5099 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1925,Z5619,Z1925,Z1925⟩,⟨(R u121 Z2960 121),(R Z6554 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R (R Z4420 u63 63) u93 93) u127 127),(R Z7571 u99 99),(R (R (R Z4420 u63 63) u93 93) u127 127),(R (R (R Z4420 u63 63) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z4818 u76 76) u93 93) u109 109),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1123 u94 94),(R (R Z5231 u93 93) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2228,(R (R Z5819 u109 109) u117 117),Z2228,Z2228⟩,⟨Z3445,Z6800,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z415 65),Z4926,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,(R Z5373 u90 90),Z1384,Z1384⟩,⟨(R u57 Z2509 57),(R Z6064 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3729,(R Z6949 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z5032 u109 109) u117 117),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R Z1734 u36 36),(R (R Z5493 u63 63) u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u126 Z2818 126),(R Z6384 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4139 u84 84),Z7244,(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩,⟨⟨Z885,(R (R Z5119 u84 84) u109 109),Z885,Z885⟩,⟨(R Z1976 u104 104),(R (R Z5642 u63 63) u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z3048 121),(R Z6632 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4696 u117 117),(R (R Z7613 u99 99) u104 104),(R Z4696 u117 117),(R Z4696 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4716 u117 117),(R Z7628 u116 116),(R u1 Z4 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5124 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),Z5710,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3071,(R Z6652 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4833 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),Z5238,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2240 u99 99),(R (R Z5832 u109 109) u117 117),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3495,Z6806,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z427 65),Z4931,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,(R (R Z5378 u90 90) u117 117),Z1391,Z1391⟩,⟨(R u121 Z2541 121),(R Z6082 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3738,Z6976,Z3738,Z3738⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z5041 u63 63) u127 127),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1746,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1746,Z1746⟩,⟨Z2837,Z6404,Z2837,Z2837⟩,⟨(R Z4172 u84 84),(R (R Z7255 u28 28) u116 116),(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4748 u76 76),(R Z7728 u116 116),(R u65 Z23 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5158 u84 84),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z2083,Z5750,Z2083,Z2083⟩,⟨Z3317,Z6714,Z3317,Z3317⟩⟩,⟨⟨Z287,(R (R Z4864 u76 76) u117 117),Z287,Z287⟩,⟨Z1203,Z5301,Z1203,Z1203⟩,⟨(R u100 Z2270 100),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3547,(R Z6832 u99 99),Z3547,Z3547⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4950 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2611,Z6160,Z2611,Z2611⟩,⟨Z3786,Z7084,Z3786,Z3786⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5060 u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1789 u36 36),(R (R Z5547 u93 93) u117 117),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2897,(R Z6468 u99 99),Z2897,Z2897⟩,⟨(R Z4280 u90 90),Z7489,(R Z4280 u90 90),(R Z4280 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4777 u76 76),(R (R Z7757 u28 28) u116 116),(R u1 Z39 1)⟩,⟨Z1032,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1032,Z1032⟩,⟨(R (R Z2157 u46 46) u58 58),Z5777,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3359,Z6745,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z318 71),(R Z4887 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1244 57),(R (R Z5329 u90 90) u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2391 126),Z5976,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3635,(R (R Z6876 u104 104) u116 116),Z3635,Z3635⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4975 u93 93) u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1585,(R Z5425 u93 93),Z1585,Z1585⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6228 u116 116),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3858,(R Z7129 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z5081 u84 84) u90 90),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1888,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z1888,Z1888⟩,⟨(R u121 Z2949 121),(R Z6526 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4388 u93 93),(R Z7520 u116 116),(R Z4388 u93 93),(R Z4388 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4796 u76 76) u90 90),(R Z7845 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R Z5206 u90 90),Z1082,Z1082⟩,⟨Z2194,Z5799,Z2194,Z2194⟩,⟨Z3420,Z6770,Z3420,Z3420⟩⟩,⟨⟨(R u7 Z344 7),(R Z4914 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1365 u28 28),(R (R Z5348 u90 90) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2452 u127 127),Z6028,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3691,(R Z6896 u104 104),Z3691,Z3691⟩⟩,⟨⟨Z612,Z5016,Z612,Z612⟩,⟨(R u1 Z1672 1),Z5464,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2735,Z6352,Z2735,Z2735⟩,⟨(R Z4012 u76 76),Z7203,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5106 u84 84) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5626 u109 109),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6568 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4536,(R Z7586 u116 116),Z4536,Z4536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4728 u63 63) u127 127),Z7639,(R u1 Z9 1)⟩,⟨Z919,(R Z5143 u84 84),Z919,Z919⟩,⟨(R u7 Z1995 7),Z5714,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6666 u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4849 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5246 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2245,Z5840,Z2245,Z2245⟩,⟨Z3503,Z6812,Z3503,Z3503⟩⟩,⟨⟨Z440,(R Z4937 u90 90),Z440,Z440⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5382 u90 90) u109 109),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2556 u117 117),Z6100,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3756,(R Z6990 u116 116),Z3756,Z3756⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z5046 u63 63) u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u100 Z1752 100),(R Z5514 u93 93),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2850 u63 63),Z6416,(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨(R (R (R Z4188 u63 63) u84 84) u127 127),(R (R Z7285 u104 104) u116 116),(R (R (R Z4188 u63 63) u84 84) u127 127),(R (R (R Z4188 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4752 u76 76) u84 84) u90 90),(R (R Z7739 u28 28) u116 116),(R u65 Z27 65)⟩,⟨Z974,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),Z974,Z974⟩,⟨(R u57 Z2095 57),Z5754,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3322,Z6720,Z3322,Z3322⟩⟩,⟨⟨Z294,(R (R Z4868 u76 76) u109 109),Z294,Z294⟩,⟨Z1208,(R (R Z5311 u63 63) u127 127),Z1208,Z1208⟩,⟨(R u100 Z2279 100),(R Z5863 u117 117),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3569,(R (R Z6841 u28 28) u99 99),Z3569,Z3569⟩⟩,⟨⟨Z496,Z4956,Z496,Z496⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5408 u90 90) u117 117),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2620,Z6184,Z2620,Z2620⟩,⟨Z3803,Z7091,Z3803,Z3803⟩⟩,⟨⟨(R u71 Z745 71),(R Z5067 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116),(R (R (R Z5558 u63 63) u93 93) u127 127),(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116)⟩,⟨Z2908,(R Z6486 u116 116),Z2908,Z2908⟩,⟨(R (R Z4300 u90 90) u117 117),Z7497,(R (R Z4300 u90 90) u117 117),(R (R Z4300 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4783 u63 63) u76 76) u127 127),(R Z7763 u28 28),(R u1 Z44 1)⟩,⟨Z1046,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1046,Z1046⟩,⟨Z2164,(R (R Z5782 u63 63) u127 127),Z2164,Z2164⟩,⟨Z3376,Z6752,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),(R (R Z5335 u90 90) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2401,Z5988,Z2401,Z2401⟩,⟨Z3645,(R Z6883 u116 116),Z3645,Z3645⟩⟩,⟨⟨Z545,Z4982,Z545,Z545⟩,⟨(R (R Z1604 u87 87) u127 127),Z5433,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2670,Z6248,Z2670,Z2670⟩,⟨Z3862,(R (R Z7135 u28 28) u116 116),Z3862,Z3862⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R Z5086 u84 84) u90 90),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1897,(R (R Z5607 u63 63) u127 127),Z1897,Z1897⟩,⟨(R u121 Z2953 121),(R Z6536 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4402 u93 93),Z7535,(R Z4402 u93 93),(R Z4402 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4802 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1106,Z5216,Z1106,Z1106⟩,⟨Z2206,Z5804,Z2206,Z2206⟩,⟨Z3427,Z6776,Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4918 u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1373,(R Z5364 u90 90),Z1373,Z1373⟩,⟨(R (R Z2475 u46 46) u64 64),Z6040,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3710,Z6900,Z3710,Z3710⟩⟩,⟨⟨Z621,(R (R Z5020 u63 63) u127 127),Z621,Z621⟩,⟨(R u65 Z1695 65),(R Z5473 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6362 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z4124 u84 84),(R Z7213 u116 116),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩,⟨⟨Z864,(R (R (R Z5111 u84 84) u93 93) u117 117),Z864,Z864⟩,⟨Z1968,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1968,Z1968⟩,⟨(R u57 Z3021 57),(R Z6584 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4644 u109 109),(R Z7591 u28 28),(R Z4644 u109 109),(R Z4644 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4736 u76 76),(R Z7672 u99 99),(R u1 Z14 1)⟩,⟨Z938,(R Z5150 u84 84),Z938,Z938⟩,⟨(R u71 Z2019 71),(R Z5727 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3120 u128 128),(R (R Z6684 u104 104) u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z247,(R Z4856 u76 76),Z247,Z247⟩,⟨(R u7 Z1148 7),Z5270,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2252,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2252,Z2252⟩,⟨Z3515,Z6818,Z3515,Z3515⟩⟩,⟨⟨Z459,(R Z4942 u90 90),Z459,Z459⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5387 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6124,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3762,(R (R Z6996 u28 28) u104 104),Z3762,Z3762⟩⟩,⟨⟨Z705,(R Z5051 u117 117),Z705,Z705⟩,⟨Z1756,(R Z5519 u93 93),Z1756,Z1756⟩,⟨(R (R Z2874 u87 87) u117 117),Z6440,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨Z4248,Z7308,Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4760 u76 76) u84 84) u109 109),(R Z7745 u28 28),(R u65 Z31 65)⟩,⟨Z982,(R (R (R Z5177 u63 63) u84 84) u127 127),Z982,Z982⟩,⟨(R u121 Z2117 121),(R (R Z5760 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3335,Z6728,Z3335,Z3335⟩⟩,⟨⟨Z298,(R (R Z4872 u76 76) u117 117),Z298,Z298⟩,⟨Z1228,(R Z5317 u90 90),Z1228,Z1228⟩,⟨Z2310,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2310,Z2310⟩,⟨Z3608,(R Z6847 u28 28),Z3608,Z3608⟩⟩,⟨⟨Z514,Z4960,Z514,Z514⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2634,(R Z6196 u28 28),Z2634,Z2634⟩,⟨Z3823,(R Z7097 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116),(R (R Z5563 u93 93) u109 109),(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6496 u28 28),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,⟨(R (R (R Z4311 u63 63) u90 90) u127 127),Z7503,(R (R (R Z4311 u63 63) u90 90) u127 127),(R (R (R Z4311 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4788 u76 76) u90 90),(R Z7767 u28 28),(R u65 Z64 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5195 u90 90),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2177,(R (R Z5787 u63 63) u127 127),Z2177,Z2177⟩,⟨Z3384,(R Z6757 u99 99),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4903 u63 63) u76 76) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u30 Z1305 30),(R (R (R (R Z5339 u63 63) u90 90) u93 93) u127 127),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2423,Z5998,Z2423,Z2423⟩,⟨Z3661,Z6888,Z3661,Z3661⟩⟩,⟨⟨Z561,(R Z4987 u117 117),Z561,Z561⟩,⟨Z1637,(R (R Z5442 u63 63) u127 127),Z1637,Z1637⟩,⟨Z2677,Z6260,Z2677,Z2677⟩,⟨Z3868,Z7167,Z3868,Z3868⟩⟩,⟨⟨(R u1 Z817 1),(R Z5095 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5613 u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2957 121),(R Z6548 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4416 u93 93),(R Z7562 u116 116),(R Z4416 u93 93),(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨Z158,(R (R (R Z4812 u63 63) u76 76) u127 127),Z158,Z158⟩,⟨Z1115,(R (R Z5227 u93 93) u109 109),Z1115,Z1115⟩,⟨Z2219,(R (R Z5815 u63 63) u127 127),Z2219,Z2219⟩,⟨Z3439,(R Z6796 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u1 Z389 1),Z4922,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1378,(R Z5370 u90 90),Z1378,Z1378⟩,⟨(R u80 Z2493 80),Z6056,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3716,Z6913,Z3716,Z3716⟩⟩,⟨⟨(R Z646 u93 93),(R Z5025 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1718,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1718,Z1718⟩,⟨(R u126 Z2813 126),(R Z6376 u99 99),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R (R Z4133 u84 84) u93 93),Z7227,(R (R Z4133 u84 84) u93 93),(R (R Z4133 u84 84) u93 93)⟩⟩,⟨⟨Z879,(R Z5116 u84 84),Z879,Z879⟩,⟨(R Z1973 u104 104),Z5638,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z3034 57),(R Z6604 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4684,(R (R Z7595 u28 28) u116 116),Z4684,Z4684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4743 u76 76) u109 109),(R (R Z7695 u28 28) u116 116),(R u1 Z18 1)⟩,⟨Z958,(R Z5154 u84 84),Z958,Z958⟩,⟨(R Z2052 u36 36),(R (R Z5737 u63 63) u127 127),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z3204 126),Z6708,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z268,(R (R Z4860 u76 76) u109 109),Z268,Z268⟩,⟨Z1193,(R (R Z5284 u63 63) u127 127),Z1193,Z1193⟩,⟨Z2261,(R Z5853 u117 117),Z2261,Z2261⟩,⟨Z3522,Z6825,Z3522,Z3522⟩⟩,⟨⟨Z484,(R Z4946 u90 90),Z484,Z484⟩,⟨(R u30 Z1455 30),(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2605,Z6136,Z2605,Z2605⟩,⟨Z3780,Z7040,Z3780,Z3780⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5056 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1779,(R Z5537 u93 93),Z1779,Z1779⟩,⟨Z2878,(R Z6454 u28 28),Z2878,Z2878⟩,⟨(R Z4272 u90 90),(R Z7325 u99 99),(R Z4272 u90 90),(R Z4272 u90 90)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127),(R (R (R Z7752 u28 28) u99 99) u116 116),Z35⟩,⟨(R Z992 u28 28),(R (R (R Z5182 u63 63) u84 84) u127 127),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z2131 u109 109),(R Z5770 u117 117),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3352,(R Z6738 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1232 u87 87),(R Z5322 u90 90),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5960,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3613,(R Z6863 u99 99),Z3613,Z3613⟩⟩,⟨⟨Z531,(R (R Z4965 u63 63) u127 127),Z531,Z531⟩,⟨Z1574,(R Z5418 u93 93),Z1574,Z1574⟩,⟨Z2657,Z6212,Z2657,Z2657⟩,⟨Z3833,Z7114,Z3833,Z3833⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z5077 u84 84) u90 90),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1876,(R (R Z5577 u93 93) u117 117),Z1876,Z1876⟩,⟨(R u57 Z2945 57),Z6512,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4356 u117 117),Z7513,(R Z4356 u117 117),(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4792 u76 76) u90 90),(R Z7822 u99 99),(R u65 Z68 65)⟩,⟨Z1077,(R Z5201 u90 90),Z1077,Z1077⟩,⟨Z2186,(R (R (R Z5795 u63 63) u109 109) u127 127),Z2186,Z2186⟩,⟨Z3390,Z6761,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4907 u84 84) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1358,(R (R Z5344 u90 90) u109 109),Z1358,Z1358⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6012 u104 104),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3672,Z6892,Z3672,Z3672⟩⟩,⟨⟨Z599,Z5012,Z599,Z599⟩,⟨(R (R Z1654 u94 94) u128 128),Z5459,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2687 u36 36),(R Z6276 u104 104),(R Z2687 u36 36),(R Z2687 u36 36)⟩,⟨(R Z3976 u76 76),(R Z7172 u116 116),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1928,Z5620,Z1928,Z1928⟩,⟨(R u121 Z2961 121),(R Z6556 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4448,Z7577,Z4448,Z4448⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R (R (R Z4825 u63 63) u76 76) u93 93) u127 127),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1124 u94 94),(R Z5232 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2236 u99 99),(R (R (R Z5827 u63 63) u109 109) u127 127),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3446,Z6802,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z418 65),Z4927,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1387,(R (R Z5374 u90 90) u109 109),Z1387,Z1387⟩,⟨(R u57 Z2512 57),Z6068,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3732,Z6955,Z3732,Z3732⟩⟩,⟨⟨Z652,(R Z5033 u109 109),Z652,Z652⟩,⟨(R Z1735 u36 36),Z5494,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2825,Z6386,Z2825,Z2825⟩,⟨(R Z4140 u84 84),(R Z7246 u116 116),(R Z4140 u84 84),(R Z4140 u84 84)⟩⟩,⟨⟨Z887,(R Z5120 u84 84),Z887,Z887⟩,⟨Z1977,(R Z5643 u117 117),Z1977,Z1977⟩,⟨(R u121 Z3058 121),(R (R Z6634 u99 99) u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨Z4700,(R Z7617 u99 99),Z4700,Z4700⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4720 u63 63) u117 117) u127 127),(R Z7632 u116 116),(R u1 Z5 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5125 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z5711,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6654 u104 104),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4834 u76 76) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5239 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2241 u99 99),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3498,Z6807,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z428 65),Z4934,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1392,(R Z5379 u90 90),Z1392,Z1392⟩,⟨(R u121 Z2542 121),(R Z6084 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3750,Z6978,Z3750,Z3750⟩⟩,⟨⟨(R u80 Z680 80),(R Z5043 u117 117),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u100 Z1749 100),(R (R Z5507 u63 63) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2838,Z6408,Z2838,Z2838⟩,⟨(R (R Z4176 u84 84) u117 117),(R Z7256 u28 28),(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4749 u76 76),Z7729,(R u65 Z24 65)⟩,⟨(R Z969 u87 87),(R Z5160 u84 84),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u57 Z2086 57),(R (R Z5751 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3318,Z6715,Z3318,Z3318⟩⟩,⟨⟨Z290,(R Z4865 u76 76),Z290,Z290⟩,⟨Z1205,(R (R Z5302 u63 63) u127 127),Z1205,Z1205⟩,⟨Z2271,Z5860,Z2271,Z2271⟩,⟨Z3550,(R Z6834 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4951 u63 63) u90 90) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5405 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R Z2612 u116 116),Z6168,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3789,(R Z7085 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5063 u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1790 u36 36),(R Z5548 u93 93),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6472,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨(R (R Z4284 u90 90) u109 109),Z7490,(R (R Z4284 u90 90) u109 109),(R (R Z4284 u90 90) u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4778 u76 76),(R (R Z7759 u28 28) u104 104),(R u1 Z40 1)⟩,⟨Z1038,(R (R Z5188 u84 84) u117 117),Z1038,Z1038⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5778 u63 63) u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3372,(R Z6746 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1248 57),(R (R Z5330 u90 90) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2393 126),Z5980,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3641,Z6878,Z3641,Z3641⟩⟩,⟨⟨(R Z541 u76 76),(R Z4977 u93 93),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5426 u93 93),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R Z2665 u99 99),Z6232,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3859,(R (R Z7130 u28 28) u99 99),Z3859,Z3859⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z5082 u84 84) u90 90),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1893,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1893,Z1893⟩,⟨(R u121 Z2950 121),(R Z6528 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4392 u93 93) u109 109),(R Z7525 u28 28),(R (R Z4392 u93 93) u109 109),(R (R Z4392 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4797 u76 76) u90 90),(R Z7849 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R (R (R Z5207 u63 63) u90 90) u127 127),Z1088,Z1088⟩,⟨Z2196,Z5800,Z2196,Z2196⟩,⟨Z3422,(R Z6772 u99 99),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z361 71),(R Z4915 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1369,(R Z5349 u90 90),Z1369,Z1369⟩,⟨(R (R Z2453 u109 109) u127 127),Z6030,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3696,Z6897,Z3696,Z3696⟩⟩,⟨⟨Z615,(R Z5017 u117 117),Z615,Z615⟩,⟨(R u1 Z1674 1),(R Z5469 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2738,Z6356,Z2738,Z2738⟩,⟨(R Z4060 u90 90),Z7204,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1957,(R Z5627 u109 109),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6572,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4603,(R Z7588 u28 28),Z4603,Z4603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4732 u63 63) u127 127),(R Z7641 u116 116),(R u1 Z11 1)⟩,⟨Z922,(R Z5146 u84 84),Z922,Z922⟩,⟨(R u7 Z1996 7),(R (R Z5716 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3107,Z6672,Z3107,Z3107⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4850 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5260 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2246,(R (R Z5842 u63 63) u127 127),Z2246,Z2246⟩,⟨Z3505,Z6814,Z3505,Z3505⟩⟩,⟨⟨Z452,(R (R Z4938 u90 90) u93 93),Z452,Z452⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5383 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2560,Z6104,Z2560,Z2560⟩,⟨Z3758,(R Z6993 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u80 Z691 80),(R Z5047 u117 117),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u100 Z1753 100),(R Z5516 u93 93),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2857,(R Z6424 u99 99),Z2857,Z2857⟩,⟨(R Z4192 u90 90),Z7287,(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4755 u76 76) u84 84),(R Z7740 u28 28),(R u65 Z28 65)⟩,⟨Z976,(R Z5172 u84 84),Z976,Z976⟩,⟨(R u57 Z2097 57),Z5756,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3323,Z6722,Z3323,Z3323⟩⟩,⟨⟨Z295,(R Z4869 u76 76),Z295,Z295⟩,⟨Z1222,(R (R Z5313 u90 90) u93 93),Z1222,Z1222⟩,⟨(R u100 Z2282 100),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3570,(R Z6842 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z499,Z4957,Z499,Z499⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5409 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2623,Z6188,Z2623,Z2623⟩,⟨Z3805,Z7092,Z3805,Z3805⟩⟩,⟨⟨(R u71 Z746 71),(R Z5068 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R u100 (R Z1866 u99 99) 100) u104 104),(R (R Z5560 u93 93) u109 109),(R (R u100 (R Z1866 u99 99) 100) u104 104),(R (R u100 (R Z1866 u99 99) 100) u104 104)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6488 u116 116),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,⟨(R Z4304 u90 90),(R Z7499 u116 116),(R Z4304 u90 90),(R Z4304 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4784 u76 76) u90 90),(R (R Z7764 u28 28) u116 116),(R u1 Z45 1)⟩,⟨Z1047,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1047,Z1047⟩,⟨Z2171,(R Z5783 u117 117),Z2171,Z2171⟩,⟨Z3378,Z6753,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2402,(R Z5990 u28 28),Z2402,Z2402⟩,⟨Z3647,Z6884,Z3647,Z3647⟩⟩,⟨⟨Z548,Z4984,Z548,Z548⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z5434,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2671,Z6252,Z2671,Z2671⟩,⟨Z3863,Z7141,Z3863,Z3863⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z5609 u109 109),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u121 Z2954 121),(R Z6538 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4404 u93 93),(R Z7544 u116 116),(R Z4404 u93 93),(R Z4404 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4803 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R (R Z5221 u63 63) u127 127),Z1108,Z1108⟩,⟨Z2207,(R (R Z5806 u63 63) u127 127),Z2207,Z2207⟩,⟨Z3428,Z6793,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z366 71),(R Z4919 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1375,(R Z5366 u90 90),Z1375,Z1375⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6046,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3712,Z6903,Z3712,Z3712⟩⟩,⟨⟨Z623,(R Z5021 u109 109),Z623,Z623⟩,⟨(R u65 Z1703 65),Z5476,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6364 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R (R Z4128 u84 84) u90 90),(R Z7217 u28 28),(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨Z873,(R (R Z5112 u84 84) u93 93),Z873,Z873⟩,⟨Z1969,Z5632,Z1969,Z1969⟩,⟨(R u57 Z3022 57),Z6592,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R (R Z4646 u63 63) u109 109) u127 127),(R (R Z7592 u28 28) u104 104),(R (R (R Z4646 u63 63) u109 109) u127 127),(R (R (R Z4646 u63 63) u109 109) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4738 u76 76),(R Z7691 u28 28),(R u1 Z15 1)⟩,⟨Z940,(R Z5151 u84 84),Z940,Z940⟩,⟨(R u71 Z2023 71),(R (R Z5728 u109 109) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6688 u104 104),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z262,(R Z4857 u76 76),Z262,Z262⟩,⟨(R u7 Z1149 7),Z5271,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2254,Z5850,Z2254,Z2254⟩,⟨Z3517,Z6820,Z3517,Z3517⟩⟩,⟨⟨Z461,(R Z4943 u90 90),Z461,Z461⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5389 u63 63) u90 90) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6128,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3763,(R (R Z6999 u28 28) u116 116),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1757,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1757,Z1757⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z6442 u116 116),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨(R (R Z4252 u63 63) u127 127),Z7309,(R (R Z4252 u63 63) u127 127),(R (R Z4252 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4762 u76 76) u84 84),(R (R Z7746 u28 28) u116 116),(R u65 Z32 65)⟩,⟨Z983,(R Z5178 u84 84),Z983,Z983⟩,⟨(R u121 Z2119 121),(R Z5763 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3337,Z6734,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z304 7),(R Z4873 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5318 u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2313,(R (R Z5872 u63 63) u127 127),Z2313,Z2313⟩,⟨Z3609,(R Z6849 u99 99),Z3609,Z3609⟩⟩,⟨⟨Z515,Z4961,Z515,Z515⟩,⟨Z1553,(R Z5415 u90 90),Z1553,Z1553⟩,⟨Z2635,Z6200,Z2635,Z2635⟩,⟨Z3824,Z7103,Z3824,Z3824⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z5073 u84 84) u90 90),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6500,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,⟨(R (R (R Z4312 u63 63) u90 90) u127 127),Z7508,(R (R (R Z4312 u63 63) u90 90) u127 127),(R (R (R Z4312 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4789 u76 76) u90 90),(R (R Z7768 u28 28) u116 116),(R u65 Z65 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5197 u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2180,(R Z5791 u109 109),Z2180,Z2180⟩,⟨Z3385,Z6758,Z3385,Z3385⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4904 u84 84),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5341 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2427 u63 63),(R Z6004 u99 99),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3663,Z6889,Z3663,Z3663⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z5002,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u80 Z1638 80),Z5454,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2679,Z6264,Z2679,Z2679⟩,⟨Z3875,(R Z7168 u116 116),Z3875,Z3875⟩⟩,⟨⟨(R u1 Z823 1),(R Z5097 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5614,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2958 121),(R (R Z6550 u28 28) u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R (R Z4418 u63 63) u93 93) u127 127),(R Z7566 u116 116),(R (R (R Z4418 u63 63) u93 93) u127 127),(R (R (R Z4418 u63 63) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4816 u76 76) u93 93),Z162,Z162⟩,⟨Z1118,(R Z5228 u93 93),Z1118,Z1118⟩,⟨Z2222,(R (R Z5816 u63 63) u127 127),Z2222,Z2222⟩,⟨Z3441,Z6797,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z392 1),(R Z4923 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1379,(R Z5371 u90 90),Z1379,Z1379⟩,⟨(R (R Z2501 u104 104) u128 128),Z6060,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3719,Z6918,Z3719,Z3719⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z5026,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1720,Z5489,Z1720,Z1720⟩,⟨(R u126 Z2815 126),Z6380,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R Z4136 u84 84) u93 93),Z7234,(R (R Z4136 u84 84) u93 93),(R (R Z4136 u84 84) u93 93)⟩⟩,⟨⟨Z882,(R Z5117 u84 84),Z882,Z882⟩,⟨(R Z1974 u104 104),(R Z5639 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z3046 121),Z6620,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨Z4688,(R Z7596 u28 28),Z4688,Z4688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4745 u76 76),(R Z7696 u28 28),(R u65 Z20 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5155 u84 84),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z2053 u36 36),Z5741,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 Z3205 126),(R Z6710 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z269,(R Z4861 u76 76),Z269,Z269⟩,⟨Z1195,Z5292,Z1195,Z1195⟩,⟨(R Z2264 u36 36),Z5854,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3524,Z6826,Z3524,Z3524⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4947 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1458,(R Z5397 u90 90),Z1458,Z1458⟩,⟨(R Z2607 u116 116),(R Z6144 u99 99),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3782,(R Z7043 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5057 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1782,(R (R Z5538 u93 93) u117 117),Z1782,Z1782⟩,⟨Z2884,(R Z6456 u28 28),Z2884,Z2884⟩,⟨(R Z4276 u90 90),(R Z7358 u28 28),(R Z4276 u90 90),(R Z4276 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4768 u76 76) u90 90),(R (R Z7753 u28 28) u99 99),(R u1 Z36 1)⟩,⟨(R Z994 u28 28),(R (R Z5183 u84 84) u117 117),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2136,Z5771,Z2136,Z2136⟩,⟨Z3353,Z6739,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z315 7),(R Z4884 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1233 u84 84) u87 87),(R Z5324 u90 90),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R u126 Z2386 126),Z5964,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3620,(R Z6866 u99 99),Z3620,Z3620⟩⟩,⟨⟨Z532,(R Z4966 u93 93),Z532,Z532⟩,⟨(R Z1577 u63 63),(R Z5420 u93 93),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z6216 u104 104),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3835,(R Z7118 u28 28),Z3835,Z3835⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z5078 u84 84) u90 90),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1877,(R Z5578 u93 93),Z1877,Z1877⟩,⟨(R u57 Z2946 57),(R Z6514 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4360,(R Z7515 u99 99),Z4360,Z4360⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4793 u76 76) u90 90),(R (R (R Z7825 u99 99) u104 104) u116 116),(R u65 Z69 65)⟩,⟨(R u30 Z1078 30),(R Z5202 u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2187,Z5796,Z2187,Z2187⟩,⟨Z3412,(R Z6762 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z338 7),(R Z4908 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1359,(R Z5345 u90 90),Z1359,Z1359⟩,⟨(R Z2449 u109 109),Z6020,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3675,Z6893,Z3675,Z3675⟩⟩,⟨⟨Z603,(R Z5013 u109 109),Z603,Z603⟩,⟨Z1659,Z5461,Z1659,Z1659⟩,⟨(R Z2689 u36 36),Z6284,(R Z2689 u36 36),(R Z2689 u36 36)⟩,⟨(R (R Z3980 u76 76) u84 84),Z7179,(R (R Z3980 u76 76) u84 84),(R (R Z3980 u76 76) u84 84)⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5102 u84 84) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1931,(R Z5621 u117 117),Z1931,Z1931⟩,⟨(R u121 Z2962 121),(R Z6560 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4452,(R Z7578 u28 28),Z4452,Z4452⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4829 u76 76),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1126 u94 94),(R Z5233 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2237 u99 99),(R (R Z5828 u109 109) u117 117),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3447,Z6803,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z421 65),Z4928,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1388,(R Z5375 u90 90),Z1388,Z1388⟩,⟨(R u57 Z2518 57),Z6072,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3733,(R Z6957 u116 116),Z3733,Z3733⟩⟩,⟨⟨Z657,(R (R (R Z5035 u63 63) u109 109) u127 127),Z657,Z657⟩,⟨(R u100 Z1740 100),(R (R Z5498 u63 63) u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2826,Z6392,Z2826,Z2826⟩,⟨(R Z4156 u84 84),(R Z7251 u28 28),(R Z4156 u84 84),(R Z4156 u84 84)⟩⟩,⟨⟨Z897,(R Z5121 u84 84),Z897,Z897⟩,⟨(R u7 Z1981 7),Z5644,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3059 121),(R (R Z6636 u99 99) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨Z4704,(R Z7621 u116 116),Z4704,Z4704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4724,Z7637,(R u1 Z6 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5126 u63 63) u84 84) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),Z5712,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6656 u104 104),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4835 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),Z5241,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2242,(R (R (R Z5836 u63 63) u109 109) u127 127),Z2242,Z2242⟩,⟨Z3500,(R Z6808 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z431 65),Z4935,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,(R Z5380 u90 90),Z1393,Z1393⟩,⟨(R u121 Z2547 121),Z6092,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3752,(R Z6980 u116 116),Z3752,Z3752⟩⟩,⟨⟨(R u80 Z682 80),Z5044,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u100 Z1750 100),(R Z5511 u93 93),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2848,(R Z6410 u28 28),Z2848,Z2848⟩,⟨(R Z4180 u84 84),Z7261,(R Z4180 u84 84),(R Z4180 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4750 u63 63) u76 76) u127 127),(R Z7735 u28 28),(R u65 Z25 65)⟩,⟨Z971,(R (R (R Z5164 u63 63) u84 84) u127 127),Z971,Z971⟩,⟨(R u57 Z2089 57),(R (R Z5752 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3319,Z6717,Z3319,Z3319⟩⟩,⟨⟨Z292,(R Z4866 u76 76),Z292,Z292⟩,⟨Z1206,(R (R Z5306 u63 63) u127 127),Z1206,Z1206⟩,⟨(R u100 Z2273 100),(R (R Z5861 u63 63) u127 127),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3564,Z6835,Z3564,Z3564⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4952 u93 93),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5406 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2613,Z6172,Z2613,Z2613⟩,⟨Z3799,Z7086,Z3799,Z3799⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5065 u84 84) u109 109),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1791,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1791,Z1791⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6476 u104 104),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R Z4288 u90 90),(R Z7491 u28 28),(R Z4288 u90 90),(R Z4288 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4779 u76 76),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u1 Z41 1)⟩,⟨Z1041,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z1041,Z1041⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5779 u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3373,Z6750,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1250 57),(R (R Z5331 u90 90) u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u126 Z2394 126),Z5984,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3642,(R Z6879 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R Z4978 u63 63) u93 93) u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R Z5427 u93 93) u117 117),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2667,Z6240,Z2667,Z2667⟩,⟨Z3860,(R Z7133 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z5083 u84 84) u90 90),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1894,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1894,Z1894⟩,⟨(R u121 Z2951 121),Z6532,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4397 u93 93),(R Z7528 u28 28),(R Z4397 u93 93),(R Z4397 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z4798 u63 63) u76 76) u90 90) u127 127),(R Z7851 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R Z5208 u93 93),Z1103,Z1103⟩,⟨Z2198,(R (R Z5801 u63 63) u127 127),Z2198,Z2198⟩,⟨Z3424,Z6773,Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4916 u84 84),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1370,(R Z5350 u90 90),Z1370,Z1370⟩,⟨Z2454,Z6032,Z2454,Z2454⟩,⟨Z3707,Z6898,Z3707,Z3707⟩⟩,⟨⟨Z618,Z5018,Z618,Z618⟩,⟨(R u65 Z1692 65),Z5470,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6358,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4068 u93 93),(R Z7205 u28 28),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5108 u84 84) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1959,(R (R Z5628 u109 109) u117 117),Z1959,Z1959⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6576 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R Z4619 u63 63) u127 127),(R Z7589 u28 28),(R (R Z4619 u63 63) u127 127),(R (R Z4619 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4734 u76 76),(R (R Z7650 u28 28) u116 116),(R u1 Z12 1)⟩,⟨Z926,(R (R (R Z5147 u63 63) u84 84) u127 127),Z926,Z926⟩,⟨(R u7 Z1997 7),Z5722,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6680 u104 104),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4852 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5267 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2248,(R Z5843 u117 117),Z2248,Z2248⟩,⟨Z3506,(R Z6816 u116 116),Z3506,Z3506⟩⟩,⟨⟨Z453,(R Z4939 u90 90),Z453,Z453⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5384 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2564,Z6114,Z2564,Z2564⟩,⟨Z3759,(R (R Z6994 u28 28) u99 99),Z3759,Z3759⟩⟩,⟨⟨(R u80 Z693 80),Z5048,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u100 Z1754 100),(R (R Z5517 u93 93) u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6428,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R Z4197 u93 93),(R Z7288 u116 116),(R Z4197 u93 93),(R Z4197 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4758 u76 76) u84 84),(R Z7742 u28 28),(R u65 Z29 65)⟩,⟨Z977,(R Z5173 u84 84),Z977,Z977⟩,⟨(R u57 Z2099 57),Z5758,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3326,(R Z6724 u99 99),Z3326,Z3326⟩⟩,⟨⟨Z296,(R Z4870 u76 76),Z296,Z296⟩,⟨Z1223,(R Z5314 u90 90),Z1223,Z1223⟩,⟨(R u100 Z2285 100),Z5866,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3572,(R Z6844 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z500,(R Z4958 u109 109),Z500,Z500⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2630,Z6192,Z2630,Z2630⟩,⟨Z3806,(R Z7093 u116 116),Z3806,Z3806⟩⟩,⟨⟨(R u71 Z748 71),(R Z5070 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116),(R (R Z5561 u93 93) u109 109),(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6492,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R Z4308 u90 90),Z7500,(R Z4308 u90 90),(R Z4308 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4785 u76 76) u90 90) u93 93),(R Z7765 u28 28),(R u65 Z62 65)⟩,⟨Z1049,(R Z5193 u90 90),Z1049,Z1049⟩,⟨Z2173,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2173,Z2173⟩,⟨Z3380,(R Z6754 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z327 71),(R Z4901 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5337 u90 90) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2406,(R Z5992 u28 28),Z2406,Z2406⟩,⟨Z3649,Z6885,Z3649,Z3649⟩⟩,⟨⟨Z550,Z4985,Z550,Z550⟩,⟨Z1606,Z5436,Z1606,Z1606⟩,⟨Z2673,(R Z6254 u28 28),Z2673,Z2673⟩,⟨Z3864,(R (R Z7156 u99 99) u116 116),Z3864,Z3864⟩⟩,⟨⟨Z811,(R (R Z5088 u84 84) u93 93),Z811,Z811⟩,⟨(R Z1920 u117 117),Z5611,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2955 121),(R (R Z6542 u28 28) u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4408 u93 93) u117 117),(R (R Z7559 u104 104) u116 116),(R (R Z4408 u93 93) u117 117),(R (R Z4408 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4804 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1112,(R Z5224 u93 93),Z1112,Z1112⟩,⟨Z2210,(R (R Z5810 u63 63) u127 127),Z2210,Z2210⟩,⟨Z3430,Z6794,Z3430,Z3430⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1376,(R Z5367 u90 90),Z1376,Z1376⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6048,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3713,Z6905,Z3713,Z3713⟩⟩,⟨⟨Z625,Z5023,Z625,Z625⟩,⟨(R u65 Z1704 65),Z5478,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2809 126),Z6368,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4131 u84 84),Z7223,(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩,⟨⟨Z875,(R (R Z5113 u84 84) u93 93),Z875,Z875⟩,⟨(R Z1971 u104 104),Z5633,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z3032 57),(R Z6596 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R (R Z4648 u63 63) u109 109) u127 127),(R Z7593 u28 28),(R (R (R Z4648 u63 63) u109 109) u127 127),(R (R (R Z4648 u63 63) u109 109) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4741 u76 76),(R (R Z7692 u28 28) u104 104),(R u1 Z16 1)⟩,⟨Z942,(R Z5152 u84 84),Z942,Z942⟩,⟨(R (R Z2024 u99 99) u104 104),(R (R (R Z5731 u63 63) u109 109) u127 127),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u126 Z3197 126),Z6692,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z265,(R (R (R Z4858 u63 63) u76 76) u127 127),Z265,Z265⟩,⟨Z1182,Z5275,Z1182,Z1182⟩,⟨Z2255,(R (R Z5851 u63 63) u127 127),Z2255,Z2255⟩,⟨Z3519,(R Z6822 u99 99),Z3519,Z3519⟩⟩,⟨⟨Z462,(R (R Z4944 u90 90) u109 109),Z462,Z462⟩,⟨(R u30 Z1449 30),(R (R Z5392 u90 90) u109 109),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6130 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3775,(R Z7000 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u7 Z719 7),Z5054,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1758,(R Z5532 u93 93),Z1758,Z1758⟩,⟨(R (R Z2876 u87 87) u127 127),Z6448,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨(R Z4256 u90 90),Z7316,(R Z4256 u90 90),(R Z4256 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4763 u76 76) u84 84),(R Z7747 u28 28),(R u65 Z33 65)⟩,⟨Z986,(R Z5180 u84 84),Z986,Z986⟩,⟨(R u121 Z2123 121),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3339,Z6735,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z309 7),(R Z4874 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1230 u84 84) u87 87),(R (R Z5319 u90 90) u109 109),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5954,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3610,Z6850,Z3610,Z3610⟩⟩,⟨⟨Z517,(R Z4962 u117 117),Z517,Z517⟩,⟨Z1554,(R (R (R Z5416 u63 63) u90 90) u127 127),Z1554,Z1554⟩,⟨Z2637,Z6204,Z2637,Z2637⟩,⟨Z3829,Z7104,Z3829,Z3829⟩⟩,⟨⟨(R u80 Z788 80),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1871,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1871,Z1871⟩,⟨(R u57 Z2939 57),(R Z6506 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4316 u93 93),(R Z7510 u116 116),(R Z4316 u93 93),(R Z4316 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4790 u76 76) u90 90),(R (R Z7810 u104 104) u116 116),(R u65 Z66 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5198 u90 90),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2183,(R (R Z5792 u109 109) u117 117),Z2183,Z2183⟩,⟨Z3386,(R Z6759 u104 104),Z3386,Z3386⟩⟩,⟨⟨Z334,(R (R Z4905 u84 84) u90 90),Z334,Z334⟩,⟨Z1341,(R Z5342 u90 90),Z1341,Z1341⟩,⟨Z2432,Z6008,Z2432,Z2432⟩,⟨Z3665,Z6890,Z3665,Z3665⟩⟩,⟨⟨(R Z570 u28 28),Z5006,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u80 Z1640 80),Z5455,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2681,(R Z6268 u99 99),Z2681,Z2681⟩,⟨Z3881,(R Z7170 u116 116),Z3881,Z3881⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5098 u84 84) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,Z5618,Z1924,Z1924⟩,⟨(R u121 Z2959 121),(R (R Z6552 u28 28) u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R (R Z4419 u63 63) u93 93) u127 127),(R Z7568 u28 28),(R (R (R Z4419 u63 63) u93 93) u127 127),(R (R (R Z4419 u63 63) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4817 u76 76) u93 93),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1121,(R Z5230 u93 93),Z1121,Z1121⟩,⟨Z2225,(R Z5818 u109 109),Z2225,Z2225⟩,⟨Z3443,(R Z6799 u99 99),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z398 1),Z4924,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1381,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1381,Z1381⟩,⟨Z2507,(R Z6062 u28 28),Z2507,Z2507⟩,⟨Z3722,Z6948,Z3722,Z3722⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z5028 u63 63) u127 127),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1729,(R Z5490 u117 117),Z1729,Z1729⟩,⟨(R u126 Z2816 126),(R Z6382 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4137 u84 84),(R Z7238 u28 28),(R Z4137 u84 84),(R Z4137 u84 84)⟩⟩,⟨⟨Z884,(R Z5118 u84 84),Z884,Z884⟩,⟨Z1975,Z5640,Z1975,Z1975⟩,⟨(R u121 Z3047 121),Z6628,(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R (R Z4692 u63 63) u127 127),(R Z7612 u99 99),(R (R Z4692 u63 63) u127 127),(R (R Z4692 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4746 u76 76),(R Z7723 u104 104),(R u65 Z21 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R (R Z5156 u63 63) u84 84) u127 127),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2054,(R (R Z5746 u63 63) u127 127),Z2054,Z2054⟩,⟨(R u126 Z3207 126),(R Z6712 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z270,(R Z4862 u76 76),Z270,Z270⟩,⟨Z1200,Z5296,Z1200,Z1200⟩,⟨(R Z2267 u36 36),Z5855,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3545,(R Z6829 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4948 u90 90) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1461,(R Z5398 u90 90),Z1461,Z1461⟩,⟨(R Z2608 u116 116),Z6148,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3783,(R Z7051 u116 116),Z3783,Z3783⟩⟩,⟨⟨(R u7 Z725 7),(R Z5058 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1787 u36 36),(R (R (R Z5541 u63 63) u93 93) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2885,Z6460,Z2885,Z2885⟩,⟨(R Z4277 u90 90),(R (R Z7360 u28 28) u116 116),(R Z4277 u90 90),(R Z4277 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4774 u76 76),(R (R Z7754 u28 28) u104 104),(R u1 Z37 1)⟩,⟨Z1023,(R Z5184 u84 84),Z1023,Z1023⟩,⟨Z2145,Z5772,Z2145,Z2145⟩,⟨Z3355,Z6742,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4885 u76 76) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1235,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1235,Z1235⟩,⟨(R u126 Z2388 126),Z5968,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3632,(R Z6868 u99 99),Z3632,Z3632⟩⟩,⟨⟨Z535,(R Z4968 u93 93),Z535,Z535⟩,⟨(R Z1578 u63 63),(R Z5422 u93 93),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2662 u99 99) u116 116),Z6220,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3840,Z7124,Z3840,Z3840⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z5079 u84 84) u90 90),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1879,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1879,Z1879⟩,⟨(R u57 Z2947 57),(R Z6516 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4380 u93 93),Z7516,(R Z4380 u93 93),(R Z4380 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4794 u76 76) u90 90),(R Z7842 u116 116),(R u65 Z70 65)⟩,⟨Z1079,(R Z5203 u90 90),Z1079,Z1079⟩,⟨Z2188,Z5797,Z2188,Z2188⟩,⟨Z3413,Z6765,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z340 7),(R Z4911 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1363 u28 28),(R Z5346 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6022 u116 116),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3689,(R Z6894 u99 99),Z3689,Z3689⟩⟩,⟨⟨Z606,Z5014,Z606,Z606⟩,⟨(R u1 Z1663 1),Z5462,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2692 u36 36),(R Z6288 u116 116),(R Z2692 u36 36),(R Z2692 u36 36)⟩,⟨(R (R Z3988 u76 76) u90 90),Z7184,(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5104 u84 84) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1937,Z5622,Z1937,Z1937⟩,⟨(R u121 Z2963 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4464,(R Z7581 u99 99),Z4464,Z4464⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4831 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1127 u94 94),(R (R (R Z5234 u63 63) u93 93) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2238,(R Z5829 u109 109),Z2238,Z2238⟩,⟨Z3488,(R Z6804 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z422 65),(R Z4929 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1389,(R Z5376 u90 90),Z1389,Z1389⟩,⟨(R u57 Z2524 57),(R Z6076 u99 99),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3735,(R Z6961 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u30 Z660 30),(R Z5038 u117 117),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u100 Z1741 100),Z5500,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2831,(R Z6394 u116 116),Z2831,Z2831⟩,⟨(R Z4168 u84 84),(R Z7253 u28 28),(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩,⟨⟨Z909,(R Z5122 u84 84),Z909,Z909⟩,⟨(R u7 Z1984 7),(R (R Z5646 u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3060 121),(R Z6644 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨(R (R Z4707 u63 63) u127 127),Z7622,(R (R Z4707 u63 63) u127 127),(R (R Z4707 u63 63) u127 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34555 ok34555)
