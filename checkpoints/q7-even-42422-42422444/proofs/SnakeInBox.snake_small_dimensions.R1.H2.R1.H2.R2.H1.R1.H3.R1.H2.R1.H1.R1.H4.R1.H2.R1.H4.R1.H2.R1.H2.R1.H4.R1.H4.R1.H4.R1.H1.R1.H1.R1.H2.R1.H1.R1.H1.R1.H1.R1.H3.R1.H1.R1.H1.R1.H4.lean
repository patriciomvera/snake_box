import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s28184 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008923973604081750) (lf 155653) (lf 155653)) (node (lf 58827026571307) (lf 900825484630753344) (lf 58827026571307) (lf 58827026571307)) (node (lf 16040714443) (lf 1130507971483648042) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 747685501624156192) (lf 1728691) (lf 1728691))) (node (node (lf 253963) (lf 963880277192015896) (lf 253963) (lf 253963)) (node (lf 8855301943827497320592) (lf 123158993305676) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332287332425) (lf 999880487445102600) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162383) (lf 855785096081817648) (lf 3162383) (lf 3162383))) (node (node (lf 100066162565266) (lf 900805693421453340) (lf 100066162565266) (lf 100066162565266)) (node (lf 864796144030826654) (lf 136354475212896) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332689952801) (lf 107757508788232) (lf 53332689952801) (lf 53332689952801)) (lf 3391835)) (node (node (lf 10805829787) (lf 8855446056262632734764) (lf 10805829787) (lf 10805829787)) (node (lf 15503909065) (lf 1130507970007253012) (lf 15503909065) (lf 15503909065)) (node (lf 61030076604459) (lf 6493974571253223391252) (lf 61030076604459) (lf 61030076604459)) (lf 1026906486276390940))) (node (node (node (lf 1597587) (lf 1080989264223535204) (lf 1597587) (lf 1597587)) (node (lf 33538124898341) (lf 123158187999296) (lf 33538124898341) (lf 33538124898341)) (node (lf 14430134467) (lf 972874284790382640) (lf 14430134467) (lf 14430134467)) (node (lf 16577650871) (lf 855785095008075808) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214731789) (lf 14227767320) (lf 2214731789) (lf 2214731789)) (node (lf 34638307680295) (lf 8412679184486756958292) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709622493385) (lf 87963346403336) (lf 123709622493385) (lf 123709622493385)) (node (lf 3490077) (lf 909834882237677636) (lf 3490077) (lf 3490077))) (node (node (lf 10330573011789929414664) (lf 9150548916650155622428) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115288670369) (lf 16643981418) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913040483) (lf 666609716033650700) (lf 6913040483) (lf 6913040483)) (lf 3285391)) (node (node (lf 87045020344130017658339344) (lf 12214288438) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5973352521) (lf 1130525562327777302) (lf 5973352521) (lf 5973352521)) (node (lf 16175177957) (lf 8191264177221939052564) (lf 16175177957) (lf 16175177957)) (lf 11543863340))) (node (node (node (lf 319495) (lf 954848888546885656) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 116561655005256) (lf 4228259887) (lf 4228259887)) (node (lf 972894631594852500) (lf 1130534361507938372) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 14020074998952721350716) (lf 972868784883023908) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 1812127763) (lf 15301640216) (lf 1812127763) (lf 1812127763)) (node (lf 105015642742935) (lf 8855473099850629562452) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321755) (lf 122052099211272) (lf 6510321755) (lf 6510321755)) (lf 3408183)) (node (node (lf 1286173) (lf 136349911810076) (lf 1286173) (lf 1286173)) (node (lf 14161633475) (lf 138000118136840) (lf 14161633475) (lf 14161633475)) (node (lf 15369781444) (lf 7969687071156861091852) (lf 15369781444) (lf 15369781444)) (lf 3375485)) (node (node (lf 1008911880453062800) (lf 8855464076158700388406) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 99740291233317385788735498) (lf 1130496975696117792) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080995317645164718) (lf 8191120063133374562326) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 125353654517818))) (node (node (node (lf 42334217674757) (lf 918834384642424856) (lf 42334217674757) (lf 42334217674757)) (node (lf 16040452263) (lf 9150666034429723279432) (lf 16040452263) (lf 16040452263)) (node (lf 14967038163) (lf 747674506507681800) (lf 14967038163) (lf 14967038163)) (node (lf 3195139) (lf 999917870841004068) (lf 3195139) (lf 3195139))) (node (node (lf 14295408787) (lf 900805692213379100) (lf 14295408787) (lf 14295408787)) (node (lf 4362575931) (lf 136353804124246) (lf 4362575931) (lf 4362575931)) (node (lf 1008927826794610844) (lf 1071950177184858120) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3260747)) (node (node (lf 720662262378037388) (lf 900814490588217388) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 117111478853765) (lf 1130496974353940492) (lf 117111478853765) (lf 117111478853765)) (node (lf 8121016393) (lf 909828289194442764) (lf 8121016393) (lf 8121016393)) (lf 116557561364504)) (node (node (lf 127005875298467) (lf 14227767354) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793800333) (lf 138001460477988) (lf 121509793800333) (lf 121509793800333)) (node (lf 140753663525040) (lf 828750302701420570) (lf 140753663525040) (lf 140753663525040)) (lf 954875280517398604)))) (node (node (node (node (lf 286739) (lf 123154631229530) (lf 286739) (lf 286739)) (node (lf 90068884478223274941366282) (lf 8265060184905422045248) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750395977) (lf 1130522265135022122) (lf 53331750395977) (lf 53331750395977)) (node (lf 958549) (lf 999887084515000352) (lf 958549) (lf 958549))) (node (node (lf 1302673) (lf 13422362648) (lf 1302673) (lf 1302673)) (node (lf 3959873587) (lf 9150611993433217990732) (lf 3959873587) (lf 3959873587)) (node (lf 48933972287513) (lf 747680004065902600) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293455) (lf 972874282441506864) (lf 3293455) (lf 3293455))) (node (node (lf 963870386419851410) (lf 109961632350236) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 105015575691422) (lf 1080989262411546724) (lf 105015575691422) (lf 105015575691422)) (node (lf 12986944728738600452128) (lf 972888576092618760) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3318163)) (node (node (lf 10671579287) (lf 9150611975841031946284) (lf 10671579287) (lf 10671579287)) (node (lf 117661570236610) (lf 1130488178931875862) (lf 117661570236610) (lf 117661570236610)) (node (lf 109412288167125515646877738) (lf 792714901499183124) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 10470121500))) (node (node (node (lf 1409359877) (lf 131950724382826) (lf 1409359877) (lf 1409359877)) (node (lf 90673421238059478307651620) (lf 9150666030031676768320) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 102762974726248130400632852) (lf 104465953628222) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775325369) (lf 7969849211738563002400) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3288473609) (lf 1117010363385823256) (lf 3288473609) (lf 3288473609)) (node (lf 65425170161687) (lf 1008922871206723668) (lf 65425170161687) (lf 65425170161687)) (node (lf 1008925627905638600) (lf 101165807435784) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3244321)) (node (node (lf 50029725442067) (lf 10469720092) (lf 50029725442067) (lf 50029725442067)) (node (lf 1153027620231119024) (lf 138000118751274) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15369789635) (lf 6124994649384040972300) (lf 15369789635) (lf 15369789635)) (lf 3391859)) (node (node (lf 106113677910173) (lf 109963377180726) (lf 106113677910173) (lf 106113677910173)) (node (lf 14564270277) (lf 1130494776270176282) (lf 14564270277) (lf 14564270277)) (node (lf 15906676909) (lf 828747003898052630) (lf 15906676909) (lf 15906676909)) (lf 1008906381418037302))) (node (node (node (lf 1138699) (lf 1026906483658555416) (lf 1138699) (lf 1138699)) (node (lf 7449468971) (lf 13422510152) (lf 7449468971) (lf 7449468971)) (node (lf 52232641470487) (lf 1130534361910591562) (lf 52232641470487) (lf 52232641470487)) (node (lf 2105581) (lf 855777391849848868) (lf 2105581) (lf 2105581))) (node (node (lf 14161191059) (lf 868376) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 131955623329876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321749) (lf 101166210138120) (lf 6510321749) (lf 6510321749)) (lf 3391803)) (node (node (lf 15944730714125) (lf 94564040261676) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505183301) (lf 138001863180296) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449927719) (lf 6493974566855176880140) (lf 7449927719) (lf 7449927719)) (lf 3473789)) (node (node (lf 2886000675) (lf 12214681654) (lf 2886000675) (lf 2886000675)) (node (lf 113263322349706) (lf 138001058627616) (lf 113263322349706) (lf 113263322349706)) (node (lf 7584210993) (lf 855785094336987158) (lf 7584210993) (lf 7584210993)) (lf 1138746))) (node (node (node (lf 81000834017446539126980612) (lf 6040272920) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583703085) (lf 8265096220299510841420) (lf 7583703085) (lf 7583703085)) (node (lf 9076798002144061571222) (lf 909804095508938760) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3285391) (lf 7010555472807673069606) (lf 3285391) (lf 3285391))) (node (node (lf 14295408773) (lf 10469457948) (lf 14295408773) (lf 14295408773)) (node (lf 4362575901) (lf 15301640282) (lf 4362575901) (lf 4362575901)) (node (lf 12913153249393756454942) (lf 999895880608120840) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3375445)) (node (node (lf 990879889489035404) (lf 918828889097732140) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125907840311429) (lf 1130514566540247052) (lf 125907840311429) (lf 125907840311429)) (node (lf 8121000009) (lf 6493929535256949604372) (lf 8121000009) (lf 8121000009)) (lf 9329000472)) (node (node (lf 126456052433063) (lf 131948912263226) (lf 126456052433063) (lf 126456052433063)) (node (lf 1062970472097464460) (lf 138004682096676) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 974899) (lf 765696601867190298) (lf 974899) (lf 974899)) (lf 112159515033676)))) (node (node (node (node (lf 1138821) (lf 131950724382810) (lf 1138821) (lf 1138821)) (node (lf 783720904639398026) (lf 7896161332227578953792) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 101553901283135817486237712) (lf 101166881923120) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7986798679) (lf 8781415878990712094752) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433739) (lf 1080976068271767576) (lf 1433739) (lf 1433739)) (node (lf 12282388643) (lf 126457528238156) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769369) (lf 855766396733407240) (lf 66526963769369) (lf 66526963769369)) (node (lf 3277079) (lf 972885284000301124) (lf 3277079) (lf 3277079))) (node (node (lf 18143619768329) (lf 112160655638556) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356162593) (lf 131956697071716) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345441441) (lf 5682263784414951669772) (lf 141302345441441) (lf 141302345441441)) (lf 3490145)) (node (node (lf 14966579351) (lf 1080958476085968940) (lf 14966579351) (lf 14966579351)) (node (lf 126458200178882) (lf 1130496975025029142) (lf 126458200178882) (lf 126458200178882)) (node (lf 7315742797) (lf 7010555462912068419604) (lf 7315742797) (lf 7315742797)) (lf 954857688331354156))) (node (node (node (lf 4630618117) (lf 16107266160) (lf 4630618117) (lf 4630618117)) (node (lf 96768634470540) (lf 8486421118188385828936) (lf 96768634470540) (lf 96768634470540)) (node (lf 119311307530389) (lf 138003608961118) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153058410315055288) (lf 999887084515360800) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 5436219409) (lf 1035951066443415576) (lf 5436219409) (lf 5436219409)) (node (lf 11437512780695877238806) (lf 8855446078252865290324) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1117015867454554312) (lf 999887084514967560) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3309863)) (node (node (lf 85232590831888008332066826) (lf 123155772080156) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 137998104625160) (lf 1597507) (lf 1597507)) (node (lf 1035953273856082082) (lf 5903651734897633214476) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3375481)) (node (node (lf 123705863938193) (lf 9150539923744552026166) (lf 123705863938193) (lf 123705863938193)) (node (lf 50032947060803) (lf 138001058578458) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856929895) (lf 7969714098252183502870) (lf 62129856929895) (lf 62129856929895)) (lf 1080963975456096310))) (node (node (node (lf 614411) (lf 10469212184) (lf 614411) (lf 614411)) (node (lf 11879702699) (lf 1026930673317609544) (lf 11879702699) (lf 11879702699)) (node (lf 12618104419557713788950) (lf 1130525566756962392) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17249018097) (lf 855780690384781348) (lf 17249018097) (lf 17249018097))) (node (node (lf 12013756563) (lf 774704901707366428) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 9150593984532266614870) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241820701) (lf 972868784883023880) (lf 6241820701) (lf 6241820701)) (lf 3277119)) (node (node (lf 85837127663781805736280076) (lf 8412580083304722071596) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117111478853827) (lf 138003608223752) (lf 117111478853827) (lf 117111478853827)) (node (lf 16040911015) (lf 765688905285795852) (lf 16040911015) (lf 16040911015)) (lf 85771235328007)) (node (node (lf 12013887651) (lf 900825483422728250) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 137999447359520) (lf 42336231399437) (lf 42336231399437)) (node (lf 7583965233) (lf 7453367393773962166294) (lf 7583965233) (lf 7583965233)) (lf 1026926277485690944))) (node (node (node (lf 95118293049477) (lf 475160) (lf 95118293049477) (lf 95118293049477)) (node (lf 132503030849709) (lf 9150539935839179931724) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426882133) (lf 693635708220506120) (lf 66526426882133) (lf 66526426882133)) (node (lf 3383707) (lf 8191210143922015158310) (lf 3383707) (lf 3383707))) (node (node (lf 84022336846697872777953286) (lf 864776896402423836) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356211759) (lf 16107044954) (lf 35738356211759) (lf 35738356211759)) (node (lf 123160269340878) (lf 12348686344) (lf 123160269340878) (lf 123160269340878)) (lf 3490133)) (node (node (lf 4228128799) (lf 8265096202707324796972) (lf 4228128799) (lf 4228128799)) (node (lf 8412634141899923931268) (lf 1130485979774369812) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 991345) (lf 6125012668180596998164) (lf 991345) (lf 991345)) (lf 819740903416971292)) (node (node (lf 319525) (lf 15301640250) (lf 319525) (lf 319525)) (node (lf 5436465227) (lf 1130507971215212582) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 828753601236353050) (lf 2023651) (lf 2023651)) (lf 963886877818667092)))) (node (node (node (node (lf 1204363) (lf 123154631311456) (lf 1204363) (lf 1204363)) (node (lf 95668988559498) (lf 117660629778496) (lf 95668988559498) (lf 95668988559498)) (node (lf 6107619411) (lf 1130507971886301232) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 7453277327278972731424) (lf 16712130775) (lf 16712130775))) (node (node (lf 1695919) (lf 1026937269984591896) (lf 1695919) (lf 1695919)) (node (lf 12349489300) (lf 9150666036628746534988) (lf 12349489300) (lf 12349489300)) (node (lf 136903762043093) (lf 765696601867108360) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195163) (lf 8191237178713918963774) (lf 3195163) (lf 3195163))) (node (node (lf 48930482233365) (lf 8412670146501176623132) (lf 48930482233365) (lf 48930482233365)) (node (lf 1441187618913386528) (lf 9150666050922397696102) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1153045214564941984) (lf 6493920523659648335884) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3457381)) (node (node (lf 35736342732825) (lf 136350985551916) (lf 35736342732825) (lf 35736342732825)) (node (lf 44535120437257) (lf 1130507970141470742) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584194605) (lf 7969849205141493235732) (lf 7584194605) (lf 7584194605)) (lf 1026915282369413164))) (node (node (node (lf 13221666949) (lf 85765799510040) (lf 13221666949) (lf 13221666949)) (node (lf 129754184654988) (lf 954873078205808712) (lf 129754184654988) (lf 129754184654988)) (node (lf 119311307415701) (lf 138001460625470) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007723) (lf 792724797103849508) (lf 1007723) (lf 1007723))) (node (node (lf 96767761850508) (lf 15033171992) (lf 96767761850508) (lf 96767761850508)) (node (lf 105015777091751) (lf 1026937270387376212) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608357357961290) (lf 12348325896) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3391789)) (node (node (lf 711654513434574986) (lf 1080949679992946716) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235326147) (lf 87969184874504) (lf 15235326147) (lf 15235326147)) (node (lf 107598678076771388835266596) (lf 6493947545257412608012) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3506553)) (node (node (lf 1008894837821505680) (lf 12214550582) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 58829979607107) (lf 1130525562596212762) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507192058031) (lf 7010510428015306260502) (lf 132507192058031) (lf 132507192058031)) (lf 116557561364538))) (node (node (node (lf 1663115) (lf 1008900880973791256) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 8855473093253559795784) (lf 11745452199) (lf 11745452199)) (node (lf 135804653084887) (lf 675616911396012040) (lf 135804653084887) (lf 135804653084887)) (node (lf 17248952513) (lf 972881979022753828) (lf 17248952513) (lf 17248952513))) (node (node (lf 46731190542357) (lf 7084369465202851627036) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576050203) (lf 126458199326806) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101304989) (lf 855777391849848840) (lf 15101304989) (lf 15101304989)) (lf 3506497)) (node (node (lf 121506840682651) (lf 7527172396562072010796) (lf 121506840682651) (lf 121506840682651)) (node (lf 125908377182403) (lf 1130488178260787212) (lf 125908377182403) (lf 125908377182403)) (node (lf 8121016421) (lf 7453250294686092181516) (lf 8121016421) (lf 8121016421)) (lf 9328607256)) (node (node (lf 1368103) (lf 12885426234) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947140) (lf 137999849668644) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1153054011731837104) (lf 8191327228716233981974) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 109960491647048))) (node (node (node (lf 7527046280383705464964) (lf 1026926274868150296) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132504104607889) (lf 13690945612) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332287348761) (lf 792714901499052040) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195149) (lf 7969786166841337839658) (lf 3195149) (lf 3195149))) (node (node (lf 84023517546408279781031942) (lf 105563585773596) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11732417495893667069982) (lf 126458870415456) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122609909481630) (lf 972881979022753800) (lf 122609909481630) (lf 122609909481630)) (lf 3424599)) (node (node (lf 6375596059) (lf 116559775957036) (lf 6375596059) (lf 6375596059)) (node (lf 14430052547) (lf 1130496974890811412) (lf 14430052547) (lf 14430052547)) (node (lf 61030211084331) (lf 7969687075554907602964) (lf 61030211084331) (lf 61030211084331)) (lf 954848892238331932)) (node (node (lf 3288637449) (lf 16643981370) (lf 3288637449) (lf 3288637449)) (node (lf 7449731147) (lf 1130525563401519142) (lf 7449731147) (lf 7449731147)) (node (lf 2056403) (lf 7453250302382673575962) (lf 2056403) (lf 2056403)) (lf 116557561544788))))) (node (node (node (node (node (lf 286725) (lf 117657073172566) (lf 286725) (lf 286725)) (node (lf 58827831877675) (lf 8265042170506912530496) (lf 58827831877675) (lf 58827831877675)) (node (lf 1827023) (lf 1130511270018580522) (lf 1827023) (lf 1827023)) (node (lf 1126035161941164210) (lf 765699900402073632) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 647215) (lf 1008916274136809496) (lf 647215) (lf 647215)) (node (lf 1080969475564880016) (lf 8486529206778466173004) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 66526963769429) (lf 693636807732150280) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211535) (lf 855780691592855600) (lf 3211535) (lf 3211535))) (node (node (lf 117658348609682) (lf 8265042150715703230492) (lf 117658348609682) (lf 117658348609682)) (node (lf 105565935550638) (lf 8855473108646722584676) (lf 105565935550638) (lf 105565935550638)) (node (lf 53332287299617) (lf 972885277557686280) (lf 53332287299617) (lf 53332287299617)) (lf 3440987)) (node (node (lf 10805829783) (lf 123156845821996) (lf 10805829783) (lf 10805829783)) (node (lf 15503843523) (lf 1130514567077117972) (lf 15503843523) (lf 15503843523)) (node (lf 58830516477995) (lf 7010483405318030360596) (lf 58830516477995) (lf 58830516477995)) (lf 85771235967004))) (node (node (node (lf 1597603) (lf 1117018061242564708) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 125357211287616) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134419) (lf 1130522265537675312) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 972878685319921696) (lf 2039929) (lf 2039929))) (node (node (lf 3288473613) (lf 1008923970718318616) (lf 3288473613) (lf 3288473613)) (node (lf 34638307680279) (lf 8855401042256591503444) (lf 34638307680279) (lf 34638307680279)) (node (lf 136904298930389) (lf 747685501624123400) (lf 136904298930389) (lf 136904298930389)) (node (lf 3522845) (lf 972885277557784644) (lf 3522845) (lf 3522845))) (node (node (lf 10330573015638421454856) (lf 117658213859356) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 141300197695665) (lf 136355548954736) (lf 141300197695665) (lf 141300197695665)) (node (lf 7181475939) (lf 7969660049559096819724) (lf 7181475939) (lf 7181475939)) (lf 3309935)) (node (node (lf 87046200935750735069642768) (lf 7379562420672666271798) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 48933703852041) (lf 1130534358420930582) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177933) (lf 972858889278717972) (lf 16175177933) (lf 16175177933)) (lf 918834388870463542))) (node (node (node (lf 1677860873) (lf 963856087935844376) (lf 1677860873) (lf 1677860873)) (node (lf 7449485359) (lf 8265105225299742343240) (lf 7449485359) (lf 7449485359)) (node (lf 990909030104334484) (lf 138002265931850) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2105595) (lf 999890383049900068) (lf 2105595) (lf 2105595))) (node (node (lf 10134659219) (lf 1080990361923141656) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 126458065109076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869909) (lf 130849265975304) (lf 6241869909) (lf 6241869909)) (lf 3424567)) (node (node (lf 18143888236565) (lf 100067101294636) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235375299) (lf 138000520839176) (lf 15235375299) (lf 15235375299)) (node (lf 129757741859012) (lf 720652908609404940) (lf 129757741859012) (lf 129757741859012)) (lf 3391869)) (node (node (lf 1335331) (lf 125356540198966) (lf 1335331) (lf 1335331)) (node (lf 927853687049044106) (lf 792721503199559712) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407076245678) (lf 8781415873493153955862) (lf 131407076245678) (lf 131407076245678)) (lf 9329000506))) (node (node (node (lf 42334217805837) (lf 12214255640) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040583343) (lf 131954818023496) (lf 16040583343) (lf 16040583343)) (node (lf 14430134423) (lf 765688905285599240) (lf 14430134423) (lf 14430134423)) (node (lf 3219847) (lf 6494019617145101828134) (lf 3219847) (lf 3219847))) (node (node (lf 10537312389) (lf 954848888547131420) (lf 10537312389) (lf 10537312389)) (node (lf 4094124077) (lf 1117015860944044122) (lf 4094124077) (lf 4094124077)) (node (lf 1826911) (lf 101166881308680) (lf 1826911) (lf 1826911)) (lf 3457357)) (node (node (lf 990879889489084564) (lf 109962706092076) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125907571875973) (lf 1130500272888872972) (lf 125907571875973) (lf 125907571875973)) (node (lf 991335) (lf 5682272796012252938260) (lf 991335) (lf 991335)) (lf 9328869400)) (node (node (lf 100067236438178) (lf 14362001466) (lf 100067236438178) (lf 100067236438178)) (node (lf 1062970472097464516) (lf 138002265882660) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1007735) (lf 7010483408616565243930) (lf 1007735) (lf 1007735)) (lf 112159514902604)))) (node (node (node (node (lf 548883) (lf 125353654517850) (lf 548883) (lf 548883)) (node (lf 90068884532267570048622602) (lf 8412634137495366893632) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 62127843418185) (lf 1130525563669954602) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147495) (lf 6494001599448057430048) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433745) (lf 1008918473160097816) (lf 1433745) (lf 1433745)) (node (lf 1499315) (lf 125358016593996) (lf 1499315) (lf 1499315)) (node (lf 66526426865689) (lf 765694402843820040) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227925) (lf 972881985465417790) (lf 3227925) (lf 3227925))) (node (node (lf 18143619768341) (lf 918820091930968092) (lf 18143619768341) (lf 18143619768341)) (node (lf 1581121) (lf 1117018059967381604) (lf 1581121) (lf 1581121)) (node (lf 12986944728738332016672) (lf 118753162035208) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3375457)) (node (node (lf 12819095707) (lf 125355869110316) (lf 12819095707) (lf 12819095707)) (node (lf 126457663258818) (lf 1130491477466808342) (lf 126457663258818) (lf 126457663258818)) (node (lf 1941613) (lf 7010510426915794632724) (lf 1941613) (lf 1941613)) (lf 94567328596012))) (node (node (node (lf 2483101701) (lf 136348770959466) (lf 2483101701) (lf 2483101701)) (node (lf 90673421238057828838834188) (lf 131954281152576) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 102762974726246480931749908) (lf 138001461477438) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303956054201) (lf 8191210140623480274976) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5435957257) (lf 14362001432) (lf 5435957257) (lf 5435957257)) (node (lf 11437260579116744491030) (lf 116555346821204) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1117015867454570708) (lf 855771894291628040) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3277089)) (node (node (lf 50031738724379) (lf 8412724189696705167388) (lf 50031738724379) (lf 50031738724379)) (node (lf 1153027620231119008) (lf 138001460928574) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15369789603) (lf 7231799293808627335180) (lf 15369789603) (lf 15369789603)) (lf 3506547)) (node (node (lf 123705863954589) (lf 918834385582129206) (lf 123705863954589) (lf 123705863954589)) (node (lf 14497161412) (lf 765696606900404250) (lf 14497161412) (lf 14497161412)) (node (lf 15906480301) (lf 6493974572352735019030) (lf 15906480301) (lf 15906480301)) (lf 1026920779927552054))) (node (node (node (lf 106507) (lf 85769020735512) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 9150593976835685220424) (lf 4228243495) (lf 4228243495)) (node (lf 65427317907479) (lf 138003205521488) (lf 65427317907479) (lf 65427317907479)) (node (lf 2105565) (lf 909820588183601188) (lf 2105565) (lf 2105565))) (node (node (lf 10403111059) (lf 1117024657037197336) (lf 10403111059) (lf 10403111059)) (node (lf 12953526455) (lf 136353669906516) (lf 12953526455) (lf 12953526455)) (node (lf 6510321741) (lf 855775192826560520) (lf 6510321741) (lf 6510321741)) (lf 3440955)) (node (node (lf 18143888187405) (lf 1116987273641410604) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042054213) (lf 138002265882632) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911075) (lf 7010483400919983849484) (lf 16040911075) (lf 16040911075)) (lf 3506557)) (node (node (lf 11476983971) (lf 9150666024534118629430) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 1130507970812559392) (lf 1679437) (lf 1679437)) (node (lf 62129856716849) (lf 101165136740374) (lf 62129856716849) (lf 62129856716849)) (lf 918839886428602432))) (node (node (node (lf 86321394720901) (lf 123151745237016) (lf 86321394720901) (lf 86321394720901)) (node (lf 62126769446957) (lf 8412670172889455689804) (lf 62126769446957) (lf 62126769446957)) (node (lf 1777753) (lf 76971182751752) (lf 1777753) (lf 1777753)) (node (lf 3318163) (lf 7969786164642314584102) (lf 3318163) (lf 3318163))) (node (node (lf 954848892909928580) (lf 7379562406379015110684) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094009373) (lf 15435874394) (lf 4094009373) (lf 4094009373)) (node (lf 12913148743045081579550) (lf 1071953475719790600) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3391829)) (node (node (lf 1302559) (lf 8855355984270085161004) (lf 1302559) (lf 1302559)) (node (lf 125908377182341) (lf 137998105182220) (lf 125908377182341) (lf 125908377182341)) (node (lf 991333) (lf 7010438369321756573716) (lf 991333) (lf 991333)) (lf 131950724382744)) (node (node (lf 1035927981531652258) (lf 737338) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8707854107422429315212) (lf 1130496976098770982) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007699) (lf 792718200034066458) (lf 1007699) (lf 1007699)) (lf 1080976070084001868)))) (node (node (node (node (lf 1204357) (lf 136348770959450) (lf 1204357) (lf 1204357)) (node (lf 783720904639398026) (lf 8412670166292385923136) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1728595) (lf 138001058758704) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 828759099197227040) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695883) (lf 13690830872) (lf 1695883) (lf 1695883)) (node (lf 12282388627) (lf 1080976068272013388) (lf 12282388627) (lf 12282388627)) (node (lf 66526426767385) (lf 82468740972552) (lf 66526426767385) (lf 66526426767385)) (node (lf 3375385) (lf 118759604551760) (lf 3375385) (lf 3375385))) (node (node (lf 48930482233367) (lf 7896161312436369653788) (lf 48930482233367) (lf 48930482233367)) (node (lf 1441187619047702576) (lf 136354743648356) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1153045214564942040) (lf 666609713080860684) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3514795)) (node (node (lf 14966841503) (lf 11543593004) (lf 14966841503) (lf 14966841503)) (node (lf 1646665) (lf 792716006044074006) (lf 1646665) (lf 1646665)) (node (lf 7315742765) (lf 7969786154746709934100) (lf 7315742765) (lf 7315742765)) (lf 94564040146951))) (node (node (node (lf 4630814725) (lf 16644137080) (lf 4630814725) (lf 4630814725)) (node (lf 129754184655018) (lf 9150503904843137646664) (lf 129754184655018) (lf 129754184655018)) (node (lf 117112149942421) (lf 138004682702958) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905708208312) (lf 1071944679627030560) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10805715085) (lf 123152416636952) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503480342) (lf 9150593983432754987092) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52233044189211) (lf 91262015537160) (lf 52233044189211) (lf 52233044189211)) (lf 3195179)) (node (node (lf 85232590957989897477251082) (lf 125354795368476) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1614019) (lf 137998641561608) (lf 1614019) (lf 1614019)) (node (lf 6778806341) (lf 693631310845132812) (lf 6778806341) (lf 6778806341)) (lf 3408249)) (node (node (lf 123708011454621) (lf 116560447045686) (lf 123708011454621) (lf 123708011454621)) (node (lf 58829040083011) (lf 1130507970409906202) (lf 58829040083011) (lf 58829040083011)) (node (lf 62129856929871) (lf 765694402843934742) (lf 62129856929871) (lf 62129856929871)) (lf 12214951990))) (node (node (node (lf 1155211) (lf 94561892663320) (lf 1155211) (lf 1155211)) (node (lf 11879702695) (lf 8855464086054305038408) (lf 11879702695) (lf 11879702695)) (node (lf 122610110882003) (lf 1130534362850115672) (lf 122610110882003) (lf 122610110882003)) (node (lf 17249018081) (lf 972874282441244708) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161240211) (lf 7084324429206577840156) (lf 14161240211) (lf 14161240211)) (node (lf 34638710399003) (lf 123159664394326) (lf 34638710399003) (lf 34638710399003)) (node (lf 6241755165) (lf 999890383049900040) (lf 6241755165) (lf 6241755165)) (lf 3375425)) (node (node (lf 85837127663780156267462668) (lf 8855301941074556616748) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125907571876035) (lf 138004682096648) (lf 125907571876035) (lf 125907571876035)) (node (lf 16577781927) (lf 855760899175383052) (lf 16577781927) (lf 16577781927)) (lf 85771235328024)) (node (node (lf 15235113123) (lf 954868679756480570) (lf 15235113123) (lf 15235113123)) (node (lf 51132458688525) (lf 1130522264463933472) (lf 51132458688525) (lf 51132458688525)) (node (lf 132507192107185) (lf 882787995705966614) (lf 132507192107185) (lf 132507192107185)) (lf 1080969473014235200))) (node (node (node (lf 112711552966797) (lf 900825483422728216) (lf 112711552966797) (lf 112711552966797)) (node (lf 132504104607919) (lf 117661435084876) (lf 132504104607919) (lf 132504104607919)) (node (lf 48934106603545) (lf 720657306387382280) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178761) (lf 882796791798988838) (lf 3178761) (lf 3178761))) (node (node (lf 84023517438318590189256710) (lf 8412580074508629049372) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638576148527) (lf 16643981402) (lf 34638576148527) (lf 34638576148527)) (node (lf 123160269340830) (lf 118759604551688) (lf 123160269340830) (lf 123160269340830)) (lf 3539285)) (node (node (lf 6375612447) (lf 8412670155297269645356) (lf 6375612447) (lf 6375612447)) (node (lf 8412670170696942895236) (lf 1130488178797658132) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 925769) (lf 6272586620770541846548) (lf 925769) (lf 925769)) (lf 85771235573788)) (node (node (lf 3288653833) (lf 15435874362) (lf 3288653833) (lf 3288653833)) (node (lf 6376005711) (lf 1130514568285077542) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 6494019610548032061466) (lf 2023635) (lf 2023635)) (lf 116557561413716)))) (node (node (node (node (lf 1335435) (lf 1080987065200279648) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 12885639232) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 1130514568956166192) (lf 14430150867) (lf 14430150867)) (node (lf 16712130743) (lf 792721500716531744) (lf 16712130743) (lf 16712130743))) (node (node (lf 927837191354318986) (lf 1035944469373550616) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1458324) (lf 131955086458956) (lf 1458324) (lf 1458324)) (node (lf 123709622509769) (lf 882790193923571720) (lf 123709622509769) (lf 123709622509769)) (node (lf 3244315) (lf 972881979022901310) (lf 3244315) (lf 3244315))) (node (node (lf 48929945329673) (lf 8486457122796149047324) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691389105) (lf 131956831289446) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214564909216) (lf 7010429357724455305228) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3506533)) (node (node (lf 53328528777241) (lf 918834384642457654) (lf 53328528777241) (lf 53328528777241)) (node (lf 5973286981) (lf 1130514567211335702) (lf 5973286981) (lf 5973286981)) (node (lf 7315693645) (lf 7453367392674450538516) (lf 7315693645) (lf 7315693645)) (lf 94567328989228))) (node (node (node (lf 107762072780933) (lf 864776894657298456) (lf 107762072780933) (lf 107762072780933)) (node (lf 1433647) (lf 8265096218100487585864) (lf 1433647) (lf 1433647)) (node (lf 121510330671253) (lf 1130522266477199422) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007707) (lf 101166210138148) (lf 1007707) (lf 1007707))) (node (node (lf 1204243) (lf 1035953265466703896) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 8855464092651374805076) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608357357961242) (lf 104457765683208) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3457325)) (node (node (lf 86871888846986) (lf 10469851164) (lf 86871888846986) (lf 86871888846986)) (node (lf 1663171) (lf 137999446966280) (lf 1663171) (lf 1663171)) (node (lf 130307497681093) (lf 828747003226963980) (lf 130307497681093) (lf 130307497681093)) (lf 3539321)) (node (node (lf 1008911880453079196) (lf 9150593966940080570422) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 99739700883462732043010058) (lf 1130534358689366042) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957436235982) (lf 7969741119849947774998) (lf 131957436235982) (lf 131957436235982)) (lf 117657073008698))) (node (node (node (lf 1155085) (lf 1026915279751708696) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 9150620998433449492552) (lf 12819226795) (lf 12819226795)) (node (lf 122610110881943) (lf 693631310173929480) (lf 122610110881943) (lf 122610110881943)) (node (lf 17248821441) (lf 999903577189629988) (lf 17248821441) (lf 17248821441))) (node (node (lf 10182728842672787832836) (lf 9150404801462079504412) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 94905178124558541550665770) (lf 14362165334) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832804045) (lf 909820588183601160) (lf 14832804045) (lf 14832804045)) (lf 3522881)) (node (node (lf 86322065875085) (lf 7822320301741961707564) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747322053) (lf 1130491476795719692) (lf 117111747322053) (lf 117111747322053)) (node (lf 843877) (lf 7969759128750899150860) (lf 843877) (lf 843877)) (lf 105562444922904)) (node (node (lf 3691307043) (lf 13422362682) (lf 3691307043) (lf 3691307043)) (node (lf 100344827939107644646129676) (lf 138000118136868) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507124990128) (lf 720660605190799386) (lf 132507124990128) (lf 132507124990128)) (lf 1008916277022687304))) (node (node (node (lf 7527046286980976582794) (lf 1080969471201902616) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 864788446912544912) (lf 8412724216084984234060) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882121) (lf 855765297221763080) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244301) (lf 909828291207708714) (lf 3244301) (lf 3244301))) (node (node (lf 100615985488019) (lf 7527172387765978988572) (lf 100615985488019) (lf 100615985488019)) (node (lf 11732412989545260630046) (lf 15033253984) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1843297) (lf 999903577189629960) (lf 1843297) (lf 1843297)) (lf 3490135)) (node (node (lf 4228112407) (lf 117659287601196) (lf 4228112407) (lf 4228112407)) (node (lf 15503794371) (lf 792714906532446228) (lf 15503794371) (lf 15503794371)) (node (lf 59930564976683) (lf 720657306655916052) (lf 59930564976683) (lf 59930564976683)) (lf 963856091493089308)) (node (node (lf 401445) (lf 7527172407557188288576) (lf 401445) (lf 401445)) (node (lf 7449862223) (lf 1130534359494672422) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 765696604417376282) (lf 2056371) (lf 2056371)) (lf 1080980468130512980))))) (node (node (node (node (node (lf 548869) (lf 1080981567642140758) (lf 548869) (lf 548869)) (node (lf 58827831894059) (lf 900825485704495168) (lf 58827831894059) (lf 58827831894059)) (node (lf 1958095) (lf 1130514568553513002) (lf 1958095) (lf 1958095)) (node (lf 991349) (lf 855771894291660832) (lf 991349) (lf 991349))) (node (node (lf 81605370723245044590002182) (lf 1080973869248479256) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1080969475564863632) (lf 1026932872340865100) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 53332287332377) (lf 720658405899026440) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244303) (lf 7969849220534656024624) (lf 3244303) (lf 3244303))) (node (node (lf 117659959222418) (lf 8412616103305648078876) (lf 117659959222418) (lf 117659959222418)) (node (lf 105565935550622) (lf 9150621013826612281444) (lf 105565935550622) (lf 105565935550622)) (node (lf 12986944728738600517712) (lf 999906875724562440) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3473755)) (node (node (lf 12819112095) (lf 1026915280154820652) (lf 12819112095) (lf 12819112095)) (node (lf 15503909059) (lf 1130525562193559572) (lf 15503909059) (lf 15503909059)) (node (lf 109412288176133265261609034) (lf 7453205263087864905748) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 1080949681804935196))) (node (node (node (lf 873787397950750852) (lf 15301959780) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 59926403964941) (lf 126456722931776) (lf 59926403964941) (lf 59926403964941)) (node (lf 963886882651390098) (lf 1130525564072607792) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1693419988264583256) (lf 7231979448788838760480) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5435957261) (lf 1026938369496236056) (lf 5435957261) (lf 5435957261)) (node (lf 34638307581975) (lf 9150548947436481200212) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762026697) (lf 765699900402040840) (lf 136903762026697) (lf 136903762026697)) (node (lf 3178785) (lf 999906875724660804) (lf 3178785) (lf 3178785))) (node (node (lf 10330573015638421438472) (lf 1008892084881145884) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 141300197695649) (lf 137998776573974) (lf 141300197695649) (lf 141300197695649)) (node (lf 7181492323) (lf 5682272791614206427148) (lf 7181492323) (lf 7181492323)) (lf 3482023)) (node (node (lf 87046201075363972919820304) (lf 105565330604086) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5436416009) (lf 1130491477735243802) (lf 5436416009) (lf 5436416009)) (node (lf 16175177901) (lf 5903651740395191353366) (lf 16175177901) (lf 16175177901)) (lf 954863185889493046))) (node (node (node (lf 4899151881) (lf 85767946993688) (lf 4899151881) (lf 4899151881)) (node (lf 3154468903) (lf 9150548940839411433544) (lf 3154468903) (lf 3154468903)) (node (lf 990910679573102740) (lf 1130522267282505802) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2056429) (lf 1071947978161569828) (lf 2056429) (lf 2056429))) (node (node (lf 10403094675) (lf 15435874328) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 14227947604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869901) (lf 765703198936973320) (lf 6241869901) (lf 6241869901)) (lf 3522871)) (node (node (lf 18143888236557) (lf 864785690750566444) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 16845832200) (lf 1613893) (lf 1613893)) (node (lf 15839568068) (lf 6125039685380314759180) (lf 15839568068) (lf 15839568068)) (lf 3416479)) (node (node (lf 2617548835) (lf 8855473083357955145782) (lf 2617548835) (lf 2617548835)) (node (lf 927853687049044106) (lf 792721503602212896) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1974385) (lf 7010555464011580047382) (lf 1974385) (lf 1974385)) (lf 131950724382778))) (node (node (node (lf 80999653353768227677749252) (lf 105557411708952) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 136352864600136) (lf 1450033) (lf 1450033)) (node (lf 16577716439) (lf 792710503452475400) (lf 16577716439) (lf 16577716439)) (node (lf 3227907) (lf 7453250308979743342630) (lf 3227907) (lf 3227907))) (node (node (lf 117108525670533) (lf 85767947239452) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094124061) (lf 15033172058) (lf 4094124061) (lf 4094124061)) (node (lf 53332690034775) (lf 855780690384781320) (lf 53332690034775) (lf 53332690034775)) (lf 3490125)) (node (node (lf 990879889489084556) (lf 7822338316140471222316) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125908377247941) (lf 138001058463756) (lf 125908377247941) (lf 125908377247941)) (node (lf 843849) (lf 5903633724897170210836) (lf 843849) (lf 843849)) (lf 123154631229464)) (node (node (lf 126455515504802) (lf 123151745499194) (lf 126455515504802) (lf 126455515504802)) (node (lf 990904631520952460) (lf 16844980260) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974947) (lf 7453205266386399789082) (lf 974947) (lf 974947)) (lf 1008918476045942860)))) (node (node (node (node (lf 548899) (lf 126453166162010) (lf 548899) (lf 548899)) (node (lf 90068884532267569981440010) (lf 8486421113790339317824) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62128917192781) (lf 1130534359763107882) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147479) (lf 6494019613846566944800) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695889) (lf 1026932871938015256) (lf 1695889) (lf 1695889)) (node (lf 1466531) (lf 1035940071595622476) (lf 1466531) (lf 1466531)) (node (lf 66526963769417) (lf 792716001010696200) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211543) (lf 999903583229689918) (lf 3211543) (lf 3211543))) (node (node (lf 13745439023113) (lf 8412634117704157593628) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356260913) (lf 15301689444) (lf 35738356260913) (lf 35738356260913)) (node (lf 12986944727638820388896) (lf 122052099571720) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3408225)) (node (node (lf 14966579355) (lf 9150620983040286703660) (lf 14966579355) (lf 14966579355)) (node (lf 126458200129730) (lf 137998775910422) (lf 126458200129730) (lf 126458200129730)) (node (lf 7584194667) (lf 828755799856988180) (lf 7584194667) (lf 7584194667)) (lf 864785695783780396))) (node (node (node (lf 1409392645) (lf 1138794) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292621) (lf 136352327729216) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726248130400518164) (lf 138002266783818) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140754200477912) (lf 909815091028377632) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 3288604689) (lf 737304) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503578662) (lf 14227816532) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1117012018962530504) (lf 882793492458504200) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3227943)) (node (node (lf 50031738707987) (lf 8855446047466539712540) (lf 50031738707987) (lf 50031738707987)) (node (lf 1153027620231053472) (lf 138002266234954) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15504007363) (lf 7453160222693544607756) (lf 15504007363) (lf 15504007363)) (lf 3539315)) (node (node (lf 123708011454623) (lf 112162400469046) (lf 123708011454623) (lf 123708011454623)) (node (lf 1663051) (lf 1130496975293464602) (lf 1663051) (lf 1663051)) (node (lf 1080994217999302828) (lf 828750302432985110) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1035927979182309430))) (node (node (node (lf 221195) (lf 1080949679992307736) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 123158724870216) (lf 7449468967) (lf 7449468967)) (node (lf 12618104422856315822162) (lf 138003608223824) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1941725) (lf 972870983906312228) (lf 1941725) (lf 1941725))) (node (node (lf 12013723795) (lf 16107044888) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 14362034262) (lf 16711622839) (lf 16711622839)) (node (lf 6510321693) (lf 882796790993436680) (lf 6510321693) (lf 6510321693)) (lf 3506491)) (node (node (lf 33537319477269) (lf 11543199788) (lf 33537319477269) (lf 33537319477269)) (node (lf 55531042086981) (lf 16844980232) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007335) (lf 7453205258689818394636) (lf 15504007335) (lf 15504007335)) (lf 3539325)) (node (node (lf 12013854883) (lf 131953610063926) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 1130514567882424352) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194641) (lf 972878684648833046) (lf 7584194641) (lf 7584194641)) (lf 954868683447631936))) (node (node (node (lf 95118293082253) (lf 7114014744) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583834161) (lf 8486457149184428113996) (lf 7583834161) (lf 7583834161)) (node (lf 53332287348821) (lf 972854491231649800) (lf 53332287348821) (lf 53332287348821)) (node (lf 3514795) (lf 8191147093527231856678) (lf 3514795) (lf 3514795))) (node (node (lf 1237015) (lf 7822284264148849655836) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 131948912394330) (lf 1564735) (lf 1564735)) (node (lf 123710025162959) (lf 104465953177608) (lf 123710025162959) (lf 123710025162959)) (lf 3424597)) (node (node (lf 2214846491) (lf 9150503889449974857772) (lf 2214846491) (lf 2214846491)) (node (lf 8412670172896167502018) (lf 1130525561656688652) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 827465) (lf 7969669061156398088212) (lf 827465) (lf 827465)) (lf 1138712)) (node (node (lf 3288653861) (lf 15033172026) (lf 3288653861) (lf 3288653861)) (node (lf 1062970472097415308) (lf 1130500274633703462) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 111830139851395718072385586) (lf 101165404815386) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1117004867103031372)))) (node (node (node (node (lf 1335429) (lf 1138778) (lf 1335429) (lf 1335429)) (node (lf 95669055742090) (lf 8855392024062220468288) (lf 95669055742090) (lf 95669055742090)) (node (lf 5839167571) (lf 855780694075883568) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 7010555469509138186272) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433759) (lf 963886874261880856) (lf 1433759) (lf 1433759)) (node (lf 12416606357) (lf 1117004865827848268) (lf 12416606357) (lf 12416606357)) (node (lf 123709622509781) (lf 972859988789870600) (lf 123709622509781) (lf 123709622509781)) (node (lf 3522841) (lf 882809985938522174) (lf 3522841) (lf 3522841))) (node (node (lf 48929945346057) (lf 954848888949997596) (lf 48929945346057) (lf 48929945346057)) (node (lf 1441187619047702560) (lf 1080990361923174502) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1013431976714764448) (lf 6124985642184786214924) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3539297)) (node (node (lf 8191210140627843104918) (lf 9150666019036560490540) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 48933703852101) (lf 1130500273559961622) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584194661) (lf 855785094202769428) (lf 7584194661) (lf 7584194661)) (lf 94567328858156))) (node (node (node (lf 10000375941) (lf 774704900767711256) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693907596) (lf 112163608428616) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510599237829) (lf 1130511271360757822) (lf 121510599237829) (lf 121510599237829)) (node (lf 140754200232120) (lf 8191327234213792120864) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 11879456909) (lf 1080987063388209176) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091763) (lf 123159530176596) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909905947) (lf 93461307228168) (lf 52232909905947) (lf 52232909905947)) (lf 3244331)) (node (node (lf 85232590957989897410068490) (lf 8855473069064303984668) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624713411) (lf 137998775795720) (lf 13624713411) (lf 13624713411)) (node (lf 7315693637) (lf 6125012663782550487052) (lf 7315693637) (lf 7315693637)) (lf 3424633)) (node (node (lf 123708011454609) (lf 8855401025763917086774) (lf 123708011454609) (lf 123708011454609)) (node (lf 58829979623499) (lf 1130514567479771162) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503521126143398363182) (lf 792716001010810902) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 105562444922938))) (node (node (node (lf 1269899) (lf 900814488306286616) (lf 1269899) (lf 1269899)) (node (lf 12819243183) (lf 9150611991234194735176) (lf 12819243183) (lf 12819243183)) (node (lf 14564384979) (lf 1130534363252768862) (lf 14564384979) (lf 14564384979)) (node (lf 17249018049) (lf 1071953475719790628) (lf 17249018049) (lf 17249018049))) (node (node (lf 7748434236364146507923) (lf 774704903854850076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576115755) (lf 8855464093750886432854) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305045) (lf 1071947978161569800) (lf 15101305045) (lf 15101305045)) (lf 3408193)) (node (node (lf 88521223397525) (lf 9150449846254446313516) (lf 88521223397525) (lf 88521223397525)) (node (lf 117111747289283) (lf 1130484879725854732) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365720846502) (lf 972854491231846412) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 94567328481304)) (node (node (lf 1017911383730471075) (lf 105560230330426) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 59928551710733) (lf 1130525562998865952) (lf 59928551710733) (lf 59928551710733)) (node (lf 141303419363505) (lf 909809593470238742) (lf 141303419363505) (lf 141303419363505)) (lf 12886040640))) (node (node (node (lf 6346382602072256233604) (lf 954868679756480536) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132504104607917) (lf 1008918473160212556) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287348809) (lf 81366276538376) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227913) (lf 7969876236634862157862) (lf 3227913) (lf 3227913))) (node (node (lf 84023517546404981246148614) (lf 8855301932278463594524) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638576148511) (lf 8855464099248444571744) (lf 34638576148511) (lf 34638576148511)) (node (lf 123160269275294) (lf 882809985133166600) (lf 123160269275294) (lf 123160269275294)) (lf 3359063)) (node (node (lf 2080595991) (lf 954857686116761644) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172895966150788) (lf 1130491477332590612) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 991305) (lf 7010456383720266088468) (lf 991305) (lf 991305)) (lf 864776899690758172)) (node (node (lf 401447) (lf 868410) (lf 401447) (lf 401447)) (node (lf 7449747535) (lf 137999850012710) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 828755800259641370) (lf 2023603) (lf 2023603)) (lf 1008922874092453972)))) (node (node (node (node (lf 1597579) (lf 15033524320) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 8412724209487914467392) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 138000521101360) (lf 14295916739) (lf 14295916739)) (node (lf 16577781975) (lf 7969786161343779700768) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187857) (lf 1080980466318344216) (lf 1187857) (lf 1187857)) (node (lf 1507476) (lf 136353133035596) (lf 1507476) (lf 1507476)) (node (lf 136904298930391) (lf 84667764260872) (lf 136904298930391) (lf 136904298930391)) (node (lf 3277083) (lf 999903577189777470) (lf 3277083) (lf 3277083))) (node (node (lf 48930482233353) (lf 8855392004271011168284) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115691389089) (lf 136354877866086) (lf 106115691389089) (lf 106115691389089)) (node (lf 1153045214430691488) (lf 7231790286609372577804) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3359083)) (node (node (lf 53330676293661) (lf 100061598400566) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933166948361) (lf 137998776270870) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693613) (lf 882786896194338836) (lf 7315693613) (lf 7315693613)) (lf 1080958477897957420))) (node (node (node (lf 73735) (lf 900805692213133336) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 8412670170690432434248) (lf 3288719403) (lf 3288719403)) (node (lf 990910679573217476) (lf 1130525565012131902) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1007675) (lf 855775192826560548) (lf 1007675) (lf 1007675))) (node (node (lf 1543675923) (lf 1080989262411497496) (lf 1543675923) (lf 1543675923)) (node (lf 135802505339063) (lf 9150611997831264501844) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584816600607743361050) (lf 5369004040) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3522861)) (node (node (lf 85772310036618) (lf 9150666010240467468316) (lf 85772310036618) (lf 85772310036618)) (node (lf 1728707) (lf 16844619784) (lf 1728707) (lf 1728707)) (node (lf 129757741859012) (lf 7010456379322219577356) (lf 129757741859012) (lf 129757741859012)) (lf 3187075)) (node (node (lf 8265006124671624773776) (lf 123157516910646) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 99740291179273090748661770) (lf 137999446999072) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957436235950) (lf 828755799991205910) (lf 131957436235950) (lf 131957436235950)) (lf 9328869434))) (node (node (node (lf 24740957921293) (lf 1080958476085461016) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040452267) (lf 126457259802696) (lf 16040452267) (lf 16040452267)) (node (lf 16577667287) (lf 720652908340805640) (lf 16577667287) (lf 16577667287)) (node (lf 1157561459784024256) (lf 1071961172301299748) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10537312403) (lf 100066027552796) (lf 10537312403) (lf 10537312403)) (node (lf 94905178124558541550665754) (lf 9150666042126304673878) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832803997) (lf 93463857414152) (lf 14832803997) (lf 14832803997)) (lf 3547567)) (node (node (lf 88521223348365) (lf 8412616112101741101100) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840344261) (lf 137998104821772) (lf 125907840344261) (lf 125907840344261)) (node (lf 8121098343) (lf 7010555458514021908492) (lf 8121098343) (lf 8121098343)) (lf 109960491499544)) (node (node (lf 6912663591) (lf 1026932871938015290) (lf 6912663591) (lf 6912663591)) (node (lf 121509793849541) (lf 138000520839204) (lf 121509793849541) (lf 121509793849541)) (node (lf 1153054011731837104) (lf 6125039693076896153626) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 109960491778120))) (node (node (node (lf 7527046286980775231620) (lf 12885426200) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1080969475564880044) (lf 8486511192379956658252) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 48934106505241) (lf 909808493555515400) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260685) (lf 7453340383171314171946) (lf 3260685) (lf 3260685))) (node (node (lf 118209782145171) (lf 7822320292945868685340) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115691372719) (lf 9150666047623862812768) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690018385) (lf 1071961172301299720) (lf 53332690018385) (lf 53332690018385)) (lf 3539287)) (node (node (lf 6375596055) (lf 94565114265644) (lf 6375596055) (lf 6375596055)) (node (lf 14430101705) (lf 1130500273425743892) (lf 14430101705) (lf 14430101705)) (node (lf 61030076801099) (lf 6125039689778361270292) (lf 61030076801099) (lf 61030076801099)) (lf 85771235835932)) (node (node (lf 303113) (lf 7822320312737077985344) (lf 303113) (lf 303113)) (node (lf 1695947) (lf 1130500274902138922) (lf 1695947) (lf 1695947)) (node (lf 1859795) (lf 999900282681540634) (lf 1859795) (lf 1859795)) (lf 14228217940))))) (node (node (node (node (node (lf 548871) (lf 14362435670) (lf 548871) (lf 548871)) (node (lf 90067113590792198824411146) (lf 109964048269376) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040845519) (lf 138000118448170) (lf 16040845519) (lf 16040845519)) (node (lf 958565) (lf 909815090625413152) (lf 958565) (lf 958565))) (node (node (lf 1187979) (lf 1117002666804314136) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 8855464088253328293964) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 82465788182536) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260687) (lf 8781505959779352690736) (lf 3260687) (lf 3260687))) (node (node (lf 117659959279767) (lf 9150485866255372320796) (lf 117659959279767) (lf 117659959279767)) (node (lf 105565935485086) (lf 126459138850916) (lf 105565935485086) (lf 105565935485086)) (node (lf 12986944728738600517664) (lf 111056043720712) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3277151)) (node (node (lf 14966595743) (lf 8855464070661142249516) (lf 14966595743) (lf 14966595743)) (node (lf 15503909071) (lf 1130534358286712852) (lf 15503909071) (lf 15503909071)) (node (lf 109412288176133265261609002) (lf 7969714097152671875092) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 1116978478823964700))) (node (node (node (lf 872488965) (lf 15436177510) (lf 872488965) (lf 872488965)) (node (lf 26941055082509) (lf 12885770304) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726248130400632900) (lf 1130534360165761072) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303956299961) (lf 855771895499833376) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 2214731785) (lf 1080981565829988376) (lf 2214731785) (lf 2214731785)) (node (lf 65425170161703) (lf 117661971955796) (lf 65425170161703) (lf 65425170161703)) (node (lf 136904298930377) (lf 792721498568917000) (lf 136904298930377) (lf 136904298930377)) (lf 3211553)) (node (node (lf 1269787) (lf 1116978477548650524) (lf 1269787) (lf 1269787)) (node (lf 869299194036617376) (lf 137999850315814) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15504023779) (lf 675616912335618060) (lf 15504023779) (lf 15504023779)) (lf 3359091)) (node (node (lf 87046201075363972919787536) (lf 9150485880549023481910) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5973286921) (lf 137999044345882) (lf 5973286921) (lf 5973286921)) (node (lf 15906676941) (lf 6272586621870053474326) (lf 15906676941) (lf 15906676941)) (lf 100064886997046))) (node (node (node (lf 79791760533807327459983364) (lf 1008892084880637976) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228243499) (lf 117661166649416) (lf 4228243499) (lf 4228243499)) (node (lf 1761367) (lf 1130525565817438282) (lf 1761367) (lf 1761367)) (node (lf 2056413) (lf 792726996127137828) (lf 2056413) (lf 2056413))) (node (node (lf 12013707411) (lf 131948912394264) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 9150666041026793046100) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241869853) (lf 792724797103849480) (lf 6241869853) (lf 6241869853)) (lf 3359035)) (node (node (lf 33537319477275) (lf 900814488306401324) (lf 33537319477275) (lf 33537319477275)) (node (lf 46734412161093) (lf 138001460477960) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 6272613637970259607564) (lf 1892455) (lf 1892455)) (lf 3441021)) (node (node (lf 2885984291) (lf 126456051843126) (lf 2885984291) (lf 2885984291)) (node (lf 113263389532298) (lf 1130500274231050272) (lf 113263389532298) (lf 113263389532298)) (node (lf 7584211025) (lf 7969786155846221561878) (lf 7584211025) (lf 7584211025)) (lf 136348770959418))) (node (node (node (lf 81000833945388945089052676) (lf 112155286781976) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4362477613) (lf 954875277229064268) (lf 4362477613) (lf 4362477613)) (node (lf 14967038103) (lf 882782497342062600) (lf 14967038103) (lf 14967038103)) (node (lf 3252619) (lf 828759099599880230) (lf 3252619) (lf 3252619))) (node (node (lf 14295474325) (lf 1116978477548388380) (lf 14295474325) (lf 14295474325)) (node (lf 4362575917) (lf 1080989262411497562) (lf 4362575917) (lf 4362575917)) (node (lf 52232909938767) (lf 972874282441244680) (lf 52232909938767) (lf 52232909938767)) (lf 3178833)) (node (node (lf 990878240020267148) (lf 8412634126500250615852) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111747289221) (lf 1130507969470382092) (lf 117111747289221) (lf 117111747289221)) (node (lf 925797) (lf 675621310382129172) (lf 925797) (lf 925797)) (lf 125353654517784)) (node (node (lf 126456052375714) (lf 7114276922) (lf 126456052375714) (lf 126456052375714)) (node (lf 1062962225558880396) (lf 138003608223780) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974931) (lf 7969714100451206758426) (lf 974931) (lf 974931)) (lf 1026932874555457612)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9329000538) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96218878664867) (lf 112163071557696) (lf 96218878664867) (lf 96218878664867)) (node (lf 62128917192777) (lf 101166881873968) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147447) (lf 7453250305681208459296) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302667) (lf 1035940071326973976) (lf 1302667) (lf 1302667)) (node (lf 1466515) (lf 8855473095452583051340) (lf 1466515) (lf 1466515)) (node (lf 53332287234073) (lf 101165136265224) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227927) (lf 107764488208452) (lf 3227927) (lf 3227927))) (node (node (lf 48929945346069) (lf 8855355975473992138780) (lf 48929945346069) (lf 48929945346069)) (node (lf 35738356260897) (lf 9150666049822886068324) (lf 35738356260897) (lf 35738356260897)) (node (lf 123709890961569) (lf 999917870841004040) (lf 123709890961569) (lf 123709890961569)) (lf 3440993)) (node (node (lf 12819095703) (lf 126455380754476) (lf 12819095703) (lf 12819095703)) (node (lf 126458200178888) (lf 1130494776001740822) (lf 126458200178888) (lf 126458200178888)) (node (lf 7315742821) (lf 7453250299084138692628) (lf 7315742821) (lf 7315742821)) (lf 900814492802809900))) (node (node (node (lf 2483134469) (lf 1117024658312331376) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577741) (lf 8265060189303468556360) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510599237843) (lf 16845832272) (lf 121510599237843) (lf 121510599237843)) (node (lf 140754200477880) (lf 972865486348484640) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 5436088337) (lf 1026943867054456856) (lf 5436088337) (lf 5436088337)) (node (lf 11437512784544503578646) (lf 8486511196778003169364) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1117015867454570696) (lf 972865486348091400) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3260711)) (node (node (lf 85231410240267290920763402) (lf 9150593952646429409308) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1153027619828400288) (lf 138004682154094) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15504007331) (lf 675616915288408076) (lf 15504007331) (lf 15504007331)) (lf 3252619)) (node (node (lf 106113677893777) (lf 7896161326730020814902) (lf 106113677893777) (lf 106113677893777)) (node (lf 58829174317131) (lf 1130500273828397082) (lf 58829174317131) (lf 58829174317131)) (node (lf 1957999) (lf 7010483406417541988374) (lf 1957999) (lf 1957999)) (lf 100064887128118))) (node (node (node (lf 352267) (lf 1116978477548142616) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 8486529204579442917448) (lf 7449600047) (lf 7449600047)) (node (lf 103367511432038939215151126) (lf 138004682096720) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140754267504860) (lf 101166881308708) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 14161207443) (lf 16643981336) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 8855446079352376918102) (lf 16711688377) (lf 16711688377)) (node (lf 6241820749) (lf 91264834125832) (lf 6241820749) (lf 6241820749)) (lf 3522875)) (node (node (lf 85837127663781805736280084) (lf 7379562415175108132908) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 112713432342723) (lf 138003205521416) (lf 112713432342723) (lf 112713432342723)) (node (lf 16577847527) (lf 7969714092754625363980) (lf 16577847527) (lf 16577847527)) (lf 3383707)) (node (node (lf 15235080355) (lf 136351656640566) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 87968782614560) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194609) (lf 7969849206241004863510) (lf 7584194609) (lf 7584194609)) (lf 105562445135936))) (node (node (node (lf 112710479126669) (lf 131948912001048) (lf 112710479126669) (lf 112710479126669)) (node (lf 106114751783085) (lf 8855392030659290234956) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106603593) (lf 675621309442588680) (lf 48934106603593) (lf 48934106603593)) (node (lf 3547567) (lf 855785095410728998) (lf 3547567) (lf 3547567))) (node (node (lf 47832447000599) (lf 7896071240443822080028) (lf 47832447000599) (lf 47832447000599)) (node (lf 35738356244535) (lf 868442) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025162911) (lf 107764488110088) (lf 123710025162911) (lf 123710025162911)) (lf 3473749)) (node (node (lf 2214846487) (lf 112161729380396) (lf 2214846487) (lf 2214846487)) (node (lf 7822338331541218279556) (lf 1130534357749841932) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8121098313) (lf 693635708891643924) (lf 8121098313) (lf 8121098313)) (lf 774704907143184412)) (node (node (lf 2617548809) (lf 1117018059967332410) (lf 2617548809) (lf 2617548809)) (node (lf 1695823) (lf 138001058676774) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 6272640667264605274138) (lf 2056439) (lf 2056439)) (lf 13691347020)))) (node (node (node (node (lf 1597573) (lf 1026943869671735392) (lf 1597573) (lf 1597573)) (node (lf 94569476931722) (lf 116561118134336) (lf 94569476931722) (lf 94569476931722)) (node (lf 6107603027) (lf 855780694478536752) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 7231916398394055458848) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695903) (lf 1008922871206674456) (lf 1695903) (lf 1695903)) (node (lf 1507506) (lf 13691076684) (lf 1507506) (lf 1507506)) (node (lf 119311441764553) (lf 720660604922314760) (lf 119311441764553) (lf 119311441764553)) (node (lf 3162395) (lf 7969876249829001691198) (lf 3162395) (lf 3162395))) (node (node (lf 18143619751945) (lf 8265096193911231774748) (lf 18143619751945) (lf 18143619751945)) (node (lf 1441187619047604256) (lf 15435907174) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9445746397716005191840) (lf 6272559594774731063308) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3424613)) (node (node (lf 1318945) (lf 131952938975276) (lf 1318945) (lf 1318945)) (node (lf 5436416069) (lf 138001058545686) (lf 5436416069) (lf 5436416069)) (node (lf 7584194637) (lf 7231979442191768993812) (lf 7584194637) (lf 7584194637)) (lf 1008900883859898412))) (node (node (node (lf 13221601413) (lf 819740897712504856) (lf 13221601413) (lf 13221601413)) (node (lf 129753983303820) (lf 7896161336625625464904) (lf 129753983303820) (lf 129753983303820)) (node (lf 121510599237781) (lf 1130514569895690302) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056315) (lf 765703198936973348) (lf 2056315) (lf 2056315))) (node (node (lf 11879587985) (lf 1117015860944044056) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957927) (lf 8486529211176512684116) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909840411) (lf 96760244764680) (lf 52232909840411) (lf 52232909840411)) (lf 3309867)) (node (node (lf 87421711769747) (lf 126454307012636) (lf 87421711769747) (lf 87421711769747)) (node (lf 14161584323) (lf 137999044263944) (lf 14161584323) (lf 14161584323)) (node (lf 6778560549) (lf 6272586616372495335436) (lf 6778560549) (lf 6778560549)) (lf 3449251)) (node (node (lf 864779649745649808) (lf 117659958689846) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 58829979639883) (lf 137999044706330) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192058063) (lf 972859988789985302) (lf 132507192058063) (lf 132507192058063)) (lf 112159514787898))) (node (node (node (lf 1400971) (lf 954857684640038936) (lf 1400971) (lf 1400971)) (node (lf 16040468655) (lf 125357748158536) (lf 16040468655) (lf 16040468655)) (node (lf 14967054551) (lf 666609712007053320) (lf 14967054551) (lf 14967054551)) (node (lf 17248952545) (lf 104465953177636) (lf 17248952545) (lf 17248952545))) (node (node (lf 1220629) (lf 9150359765465805717532) (lf 1220629) (lf 1220629)) (node (lf 34638576115739) (lf 125358687682646) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101305037) (lf 792726996127137800) (lf 15101305037) (lf 15101305037)) (lf 3440961)) (node (node (lf 88521223397517) (lf 105564659515436) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907840311491) (lf 1130485979237498892) (lf 125907840311491) (lf 125907840311491)) (node (lf 7584145509) (lf 828755799320117260) (lf 7584145509) (lf 7584145509)) (lf 100064886702104)) (node (node (lf 6778363941) (lf 1116998268757737530) (lf 6778363941) (lf 6778363941)) (node (lf 44535388872717) (lf 1130534359092019232) (lf 44535388872717) (lf 44535388872717)) (node (lf 140753663541484) (lf 972859988790345750) (lf 140753663541484) (lf 140753663541484)) (lf 918844284475113544))) (node (node (node (lf 7526974222789667537028) (lf 963875879145439256) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 132503030833297) (lf 1026932871938129996) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769431) (lf 747678904554258440) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178765) (lf 972868784883367974) (lf 3178765) (lf 3178765))) (node (node (lf 84023517546408279848181766) (lf 9150449837458353291292) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11732417495893935505438) (lf 125359358771296) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1008928926440472734) (lf 104458973855752) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3408215)) (node (node (lf 4228112411) (lf 8855392013067104190508) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172896167501956) (lf 1130494775867523092) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61030211084363) (lf 7453178241490100633620) (lf 61030211084363) (lf 61030211084363)) (lf 918820095219302428)) (node (node (lf 319497) (lf 16107044922) (lf 319497) (lf 319497)) (node (lf 6375989323) (lf 1130522264866586662) (lf 6375989323) (lf 6375989323)) (node (lf 2056419) (lf 7010528444612839030810) (lf 2056419) (lf 2056419)) (lf 1026937272601968724)))) (node (node (node (node (lf 1335443) (lf 125353654567012) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 8855446067257749012544) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 972874284387729456) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 8781442900588476366880) (lf 16577781943) (lf 16577781943))) (node (node (lf 1140957193) (lf 1117009263874179096) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 8265105231896812109908) (lf 1499191) (lf 1499191)) (node (lf 136903762043081) (lf 972862187813158920) (lf 136903762043081) (lf 136903762043081)) (node (lf 3440925) (lf 8191327250706466537534) (lf 3440925) (lf 3440925))) (node (node (lf 10330573015638421454868) (lf 9150539909450900865052) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 106115691323553) (lf 16107044970) (lf 106115691323553) (lf 106115691323553)) (node (lf 1859683) (lf 7453151215494289850380) (lf 1859683) (lf 1859683)) (lf 3457387)) (node (node (lf 53330676293657) (lf 100062672142390) (lf 53330676293657) (lf 53330676293657)) (node (lf 4899512329) (lf 1130522263792844822) (lf 4899512329) (lf 4899512329)) (node (lf 7315497005) (lf 909808493958610964) (lf 7315497005) (lf 7315497005)) (lf 1116987274916986924))) (node (node (node (lf 188423) (lf 918820090991050776) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 9150539933640156676168) (lf 3288719399) (lf 3288719399)) (node (lf 990910679573217428) (lf 1130534361105285182) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 761917) (lf 91264834125860) (lf 761917) (lf 761917))) (node (node (lf 1812111379) (lf 1117018059967332376) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669479) (lf 125358553464916) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 118753161674760) (lf 1810525) (lf 1810525)) (lf 3359031)) (node (node (lf 86871821664394) (lf 131951865233436) (lf 86871821664394) (lf 86871821664394)) (node (lf 1859779) (lf 137999849668616) (lf 1859779) (lf 1859779)) (node (lf 15839568098) (lf 7453178237092054122508) (lf 15839568098) (lf 15839568098)) (lf 3219847)) (node (node (lf 1008911880453079184) (lf 8486529194683838267446) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 99740291233317385855918090) (lf 1130494776672829472) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131957436039342) (lf 7453250300183650320406) (lf 131957436039342) (lf 131957436039342)) (lf 123154631229498))) (node (node (node (lf 42334217707533) (lf 11543085080) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819226791) (lf 13422641224) (lf 12819226791) (lf 12819226791)) (node (lf 14564384919) (lf 76968229961736) (lf 14564384919) (lf 14564384919)) (node (lf 3187075) (lf 118753162035236) (lf 3187075) (lf 3187075))) (node (node (lf 117108525670547) (lf 864776894657544220) (lf 117108525670547) (lf 117108525670547)) (node (lf 94905178115550791936065562) (lf 131955757547606) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14832738461) (lf 972870983906312200) (lf 14832738461) (lf 14832738461)) (lf 3195211)) (node (node (lf 121506840682645) (lf 8486403088396713525292) (lf 121506840682645) (lf 121506840682645)) (node (lf 125908377215173) (lf 1130494775330652172) (lf 125908377215173) (lf 125908377215173)) (node (lf 925799) (lf 7969786150348663422988) (lf 925799) (lf 925799)) (lf 112159514787864)) (node (node (lf 88859811120685952352403462) (lf 13690830906) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886871749) (lf 16845832228) (lf 130305886871749) (lf 130305886871749)) (node (lf 140753663541424) (lf 6272613645666841002010) (lf 140753663541424) (lf 140753663541424)) (lf 1080973871060746312))) (node (node (node (lf 253969) (lf 954873077803057176) (lf 253969) (lf 253969)) (node (lf 1080961229026328720) (lf 8855446073854818779212) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526426882073) (lf 972858889278226440) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293453) (lf 7453367404769078444074) (lf 3293453) (lf 3293453))) (node (node (lf 118209782210711) (lf 7896107269240841109532) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115691372703) (lf 131956428636256) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690018337) (lf 909834881834975240) (lf 53332690018337) (lf 53332690018337)) (lf 3359067)) (node (node (lf 6375858207) (lf 11543461932) (lf 6375858207) (lf 6375858207)) (node (lf 15503843529) (lf 138001058529300) (lf 15503843529) (lf 15503843529)) (node (lf 61030076801067) (lf 6272613642368306118676) (lf 61030076801067) (lf 61030076801067)) (lf 1008892087766876188)) (node (node (lf 401417) (lf 7896107289032050409536) (lf 401417) (lf 401417)) (node (lf 14966972619) (lf 138001058709546) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 882790194729222170) (lf 1859763) (lf 1859763)) (lf 117657073041494))))))
set_option maxRecDepth 524288 in
private def p28184 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b605680a916753dae0b7817517493da60a081309e7b17ec2f781851e7a0b1c1844eb988be144a393c5ed0c823ae43934f679ec631327b2c1b3065d3d8e20188d49ec305b40a2808500ce3d5e340873d0ced3d2e00f82189827096c10c4663853e198c1814b6582ae2f1a46ac46709f1198e18e8c12800f001c7a5808100fe198c46a8bfe96bb1a3c078497d87ea301a46ac8d500fe001c3318f4b16ca087c32286430bba30bc2e5899691ab01fc0038c130cc73d2c040825f0c8e0ae479e830903c6023c04b816b0326062c01181c302ca0f247ab8663178e2ebc5b18bdd17fa309460d8145096e088c46a4663807e3d844be8663043a087c5ae497d807e25f45f14f618c8e05945b08bdb175a2f046028c0b044e051425b88d49eaf063c04780811eae2e427afcf5b01093d76397868e9eb71a3c39786849eb33d645dc817d17113d660ba817917413d162c08b9a986701340278bac968b2ebc0ba8b948ccf014c0ae8f28800f001c12f85fb1866078a32fc03f0ccd001e322825f00a63d54119807f002a007c0118f3b168a022404b816b0326061403c807507920f2c0a08007031e197a003c01f1e76070c322825f1eaa08cc02782491eb200fc003897d175e309460d80c107f612dc2c083bf1e8a04c234ec7210d3925f60fc821d1696198e124804f07f216044be82090d66198c3418085015a2e9425b8bd4800f2f745d38bbd17ce2f8c06080ad000d2d1612f830905722f7c60981f916893d66322825f1eaa08cc7ab830905720b045cb4f57803e3cec01180970326063c1e48b95171a2e245cd8ba1043a160425b897c8cbf197c5c84c3385720a5a32fcbc117fa2eb46058c05015a090c02680c1000f0fec25b800680ff191403f865f00a63d3412f8c3304663d560e5821898673d347a88c329ea70c2c0d04f5186363d3e15c83029e9b2fa45fd81ef16a53cde185829f06053cc612f82c682af055c7a0465f8cbe023c798465f80fe191432f82369e6301fc7a582551e6e0c1a32fcb6f00fe3d2c7a38bd701423cc412a804b043608645f4801f004600bc79d8bbb028a019433b865f0d2e3d3418380970326063c1e48c551746312406084b702613d3603f8f371e97191411c4f4983e62fea370c6990cd31cfc341400782621a6434e86630cd21a0c3708085000e0eea7a3c18504aa0c7c183407f80fe30ca7a2c69d0e421b827a1c30701360c2c1f781a11e5b021479686a49e83015409d4f2b9e5605140298b6e9e7f022413d4f3d830a0c7418346678182021434086830d0a197c33186670d4a1a6434781a3026213940794f3b83163c624a4c0c302011e4e34887210d5d01fe79d8949059601fc0408c0d060e022413d87929e7701fc0408c0d04aa1e4a4a4c07f01023034181831b0f27309c10e8be880ff01fc4a48c3305961e4c184494980fe1e4c183407f9e7601fa3c9c25f04aa2fec61381ed17d101fe3ca879300fe020460680890326063c0c5818518aa2e8c5dd80c112923c9279dc193031631545dd8f39896e3c9279bc31b1865020602b80809e6b05143b74ed780b23b5a799c2bb020119ae35880850cd61a22040c25b042901fe7988bd700fe2eec0ba8ba318660aec18e830280ff3cc45eb816b010201fc02a813b027e05540a081570176032c5c38b6f174600b4032867b0cce1a2c06d810d16a53cc60b5816d02de2eec5d18f2f80aa032c09f4f2d8e7a1a024a4cbbb17ae3cac793804d096e25f44a4820502621a643318683010a02bc6274f2b8282050c0a28b8716de3ca601a80749e4f0fdc792cee718913c8e0fc8be89e43022478fc08b06113c76166862e9e37191c2fc835f08793c6602a813e860b100c27c4303860a02541814f17812e0c1a78ac35b0d8b136c21e466f8cde1b12789c4990c613c460e681cf0c053bd626f8ef49e1f1294316462588521bc4312866d8cda1ce2786c4cd0336141a0a7c12b029d3bee77d86c68c2318442264f0b85160a62784c61b059a18c2783c7110cda1b6418a46d38ca218b2338c6710da53c1620d84991e013c0e20d84dd1e03039c21f4eff8da61afe3a786be9dfb181431242af81de0aba34fc69f0ddb1cdc37646ff8e9e1bfa77dc74f0e611bd63a786f49def3bdc3014ef984f209cc04d4ef7803e0084298406f89be01bc0d881649deb06bc03781649de7185423c80ef089d084612d82109de3136c2d3836507c53bbe25186530c593bb629e864d08793bae009802106dd3ba619d83c29dcf01641fe833b07913b96538856b14d53b8e044808d09e93b86046809703713b7e1c5861d07113b7604980249db70ff41c44ed980b22d4476bc3ff07913b5631686170c320e42769c40701353b4606484249d9f135c1f44ecd8be217f42344ecb8caa18d2764c6170c65070626b83ec8377070404481ba9d8f129c31a45c184ae17021e1c05907fa0f0a279cb4b096e2d42278c4f3012e13c2762c64106261d0c3a286d49d87183c24886249d8317e475fc4df0c9d3af6262863b076a164425c8ebb8c821bfc75cc74f0e813ade12e82149d6b08a435dc6410d761c943a44eb38b563ac626b864e82731814306847f0c49034e06981389d5f3abc5588471159d3abe23b848315453ab6302860f0c49285650a82e712ed3aae20e841f00493aa631e828905de0b8416d4ea7898218ec27284190971) (q (ReplayFast.packedGroup 6 0x49c7aa818102d600f402d809f0cf6080411180850d021cf43528f528cf7027c1789007031605ac04b803d00ca3df433d867907261cbc39f868f0d0603dc0428447048e092461f8551071d405e7ec82f1200e06040c6818b02d6022404a808f007a30f45ea8c0b014e04440278247202e021434086850e7a1cbc33b86a50d1e3fe4078830b062202ec00080bd184a04f45c2827b0282056c10d806516d9405e0c68f759eea40267738c469eeb025c04a83f9201e3152178c2f1031a07f45f342f1a00e07640c0818b02d6025c04a808f007a40247d08bf1177e04447ba9013202a2fac7d182190436007c011813d07922f640a08bf300a20bc439f867900ca2d7c7f281f917d90bc634186a7010a0bc40d0501583b2404c7ba900703022efc088818b17e23e840b5803d009e091c04286810e7a19cc02383a517e9404e013802916be056c5bb501187f63c9c807c5510b8540361278c0ca01340240fe900b9dce2f8a804cfd9024e3d54804858117b707f45ed5009853e02540f4855103fa2fa2803cf2f03fa2e325e3c0a7015a2f1a800c1f317bb07bc5ee4ffb87f63c9a0ecc18103de06347fd8f2f031617ec2f781d905924002802cee71799400e355869102d6023c01e811101e203dc05d84e5027a05040d15001977a191c3218be717ca146428089bc9fff029c0558bd09ff305ac047803d022203c40d080bb1ff13fee0c58ffb054a3ff60f78be09ff73cbc0f78b8c9ff3050409e4ff798320a945ca4f5382d6022404a8645046e2ef47a9827a9f4b09547d24669801e021433486609feb030c14c4ff385763ec27f8c2570b7d3fbe12b85c29fd33fa45dd4fed87922f8a7f5c0d705353fa616c8c0c9fcf030c7994fe580a608b410a4fe39eae02127f0cf8f17d91b8616c80850dc204ba7efc2570bad3e86053809f177e3e845af40bf817e02f45d48f2f171d3f767ec8bda9fb72ff416c8c189fb3015c3634fd79e5a0c627dfc5fb052d3ede0868fb69f7b3efc7de4f7d807a027c7be4b7f821a2dfa7bec065008e3df433d4fd5818203c27e9c2d9040d3f46260841909ca12ea7e5c0b71f953f3e0c58fcd84aa0c1a7e5c1811e32007c79780550bf617bc7a382c904a6079404d82830b6e3f2632186450bad04ee02a864704a609ec04480b502763c6406281689f8f046c08a8b709f8b0b9c13383189eab3f0c02a85fb1eaa060409d815505353e6e12882189eab06947aa82cb1f351b263a286c89ebb00f4053816f034203c47ae86a896ab015409d86471e3203140b4805b1e5e2d527cdcfc31e5e06942fd85ef1f360b125aacb5516e23ede08b8b8a9eab3f0c0d288c91e5e01542fd85ef0c8a3f147e3811702222dc47db8f5517293f1e79780550bf617bc3228bc7171604345ba8f8d1eab056c06282c9027e094c0448f55046e09ea7e2c1f9177a04445c64fc39f862cda35bcba903de2e9a33fc6b70e1219fa7e1c1fd174d3f067a38bae9e5b1cd436b46c78396096410c451784a6078a273c6410e661d143a141a59ef21b1c4fa851700aa3cbc0ad80c5027a3c640a08155012a05ac0c688c9034a139c0888045139203bc1528adb14be2efc1c081e889cf191459889c9054a2cfc7aa8b3d168208dc1118992834b3efc7de8b5717162e8459a804b014200f402281a515b6297c24d8afb0a022e720d2cfad13920bcc57784e509ce3cb40d24fbf9f7e2e2c08e8b349f7f04540898b3a9f7b2e7c5e98111169d145e3638fad13aa145c5c488c9166e04445d88ba506423eec5d7451781860404082818303222e945dc851715f614045db45178c8e190c28b849b166e23240228a5e8c4b181420b848b09861892336c66d0de13eee0fc8ba69f630c6c18146c78d8e27d27bcc5fb05352dce2fd8f9a96573de45f647018e8a1c02363c6c7144e20b42fd8b2b11920a6c06b8fb117660c745b98ba502222cda7d8c0c51f1a04f47dc8155179604445a34b2b8bf63ec46154ac584da0c4a363c63705c2272414482dd0d8e1d3c38586e906160c0c6158fb901da2ecc59585ef0bf20b447dd84e3119203bc5778adb08d2126424f846b093a2b1452f8afb082e130c213819f072e14327ddc055187a063409f80c5170223240868b468e6b1cdc39a4fb997663cbc5cc4b739f6e063c79782bb0202030c5b94fb797123e345b84fb5972e3ece7978bb08dd71d143754fb185323e345d84fad86163eb44fa49d59f5a27527d7c31b17613eb64e482ef144d19c618986710d8d3eae0d9832c9f533b9c61b4fa7986e0fe461f4fa380aa3e8a7d2c18b06113e8e10b8215003e025478c4fa18302055a7cfc667065d3cbe0c48f2e82b701540ad4f9d80aa009c0148b671702056e062815b0279199e059866696ab04440868b7502ae2d527cdcf8d05313e665d68581176913ce2798b369f2f10341da8c429f2b190c32284071f2717842df4f91847a08fc5f54f7587ee3dd27c7c1f917b13e360628f3a9f1707ec0ff8b3c9e5302240478f289e67063c7994f6b9ed62e240b68b8a9f0f09947c34f899dce310a7c3cf7f1ef13e167738c049f072e445bc8b411f03043407840a38152028c5984f7f83da07cc59e4f7d8e5e19d27bdcee716953de60038bd903f22cfa7bbc11103413dd67738bf29ee70fd45fa4f71807e02147ad80f8816302c40424f6f8e9e1b1a7b6c0970611) (ReplayFast.packedGroup 6 0x21434086850e7a1cbc352868f170a197c5d08f3717a9197e5c2805b1fb240140008be1032a403403f82491eea30cc0b584b71dce2f345cd81110cbd2e16000805b1fb230cc7ba816b007a40145f08195201a01fc12480850d061cfc359814102562e1409581410002016c7ec8c331eea05ac01e900517c20654806807f04920214341873f0d6612dc7738bcd028605145c18b691e52086c5f44be180b63dd47ec9005000230cc0b5803d031e402c16c8247010a3e84341873f0d321acc0978009040e086c000805b1fb230cc0b5803d010a1a1c39086d10552022404a8be105ed3dd604b8095201e3fec7ba4fa18282016c7ec9005031e402c12382d9000230cc0b5803d010a1a0c343873f0e421acc368900d1f4231545c2cbd51dce050c0a28c47170a2db42c08f290436082a7d0d00b048e0b6425b8f2505ee40447738fa0a0230664438500d80b6025c04a900ea01730f477384b7186d40167c284b718153fb60608b909fbb30041248c3e8347404408881a31ea53cde08881a11e6e3f527ddc0970112023c323864500ea01ec00b803707920f8a5f4c00100b63f6461982070416071c5f4858120153e7621c84b096eb2e445ab8b8d1e52071c5ba4f53807a04440794f278a0227b25f0c30b04f5275602d8fd9000225f67aa8f9917750f062c083c085e3000402d8fd9175a05ac01e8191172204447ea82f105de06822d9c247201915f614f81e28893044417843fb9ea230c2154c05b012e025415483fb1832403c00343fb80b63f641548bfd00022ebc16c8097012a3b9c60d900f184e0ee62c089f485f3091c16c800b001a04d41dc820c8553025c04a86430c8a3e4c17c800100b63f6400385b305f23c8c154830d87f20fea154c00100b63f646198007200605ac01e80850d0e1c8436882a905ee0c340fc8fdc861b000416c8fba8553016c7ec800720060be40008c3302d600f44ea82a917762f5c7f48183030e2e8c62a80c11e4e0214341873f0d323ce409a42a9807a000402d82f9000e3f6480189d5061a3e7422485790b0215fc1fd82a90aef3b9c5da43fb9ea60fec5f042a985b227ac17c800100b63f64619816b007a18dc04286830d0e1cfc39086990da20bec2bb857d0306061c15480c1025e131c15184b5201115f67ec8645177a08cc10e894c85533b9c5cd42a385520a8c3934577812e023c2fb86450c0e2cb44f883c70792112e1ab8542889330cc0b5863717822eb4594897d0306061c0428b9118161a0c343873f0e421a643838f8505af030425b857d0aee04d409884e909d60b5c266844b08921c9a7cecfc31f3a2f040c38c0b15de12dc7c24f9d85b227d25f0c187201127567ec85b397b22ecc61f8c01187a3e747d442f9a02a09b4803805b012e02542df80070c86065c196901504d23f6480180010c8a2f8417c8bbb181a08cc80242f980b6025c04a808f03f20be40f18fdd13aa008c2c08fec85f3000402d8fd9186605ac01e85b3010a1a1c39086d1053e0be22d9c5b3144d405e1338a2a9ebb04447ae501580b6025c04a90070b7e001c3218197065a28ac1888be183f22f82809c1111fa9404661e81911731401e32186450bc1401618882d91289400e80e824118013fe67fc824d049e2fc27fccbfb049630fa7dbcbfb03de2fa25bbcb7717f10c3e5d481f3175d0a9e31b82d905ee27ac17d89f5061e12dc25a84b30afe15e45f98b2d05430a9c15087269f433e845e549e78b02279a7d0cbcd05b2160425b89e69f3b12dc7bec58115dd3d7e04a808f0386072410c8b909ea70fe48024c358b0230025ecc18703262f2a5e3c0e708851ca63a287290bd92dde0f78be696eb086c1034b5f93720bbc4f54b5d86422fba353c1ef17bd0bc6060804d05e204ba34dc19701da00040ca8c3907461a6c22b8c3a8d370e4c04b8399186a19ee199838885e31a6c34c872f0e7e1a3c35380f30347068c22381d989f613c205fc2ef10e1016e0fb81fd17b100060b58097012a023c2fd85ef1e5e062c0c6818103b2401c178800105923e845f88bf9177e404c80a8beb1f46086410d801f004604f41e4814117e6014402d831113722fb48018fe50e422d7c33e806480b704448098fa103423d7435580bf0e422ddc33e815b00ca2d7a000c097012a3f6480b805b2022000202dc04f00a23e12000cfd905e2401c0c0818b02d600f402d8c011782029c0888b75010a1a1433d872f00022d725bacfd9012e0254127900f181919ee80381811fb22f0408880a70316300480b82f102d6022404a808f007a1a04342873d0e5e19dc352868f01e23fe405d830b062204f45fe814104f6406410d806480b7401c0c0818b1e5e05ac047803d1ea6016c7db811117963df45ba8247004e0314042813d0d02050439e867700ca088c5de405b9ea60bc4803818b02d600f402d80011f3a03c41238f5e80b73d4c1789007031605ac04a808f007a016c09e801f017603c434887210d0e0214123824903ca154461f405b8302016c5e3818b00b640740a0901705e2049c7aa816b007a021434390190e4219ec368821f04060bec60c501d848e08f460c405ba02e062c0b58097012a00f402d8f532032021480dc2470492403c61f501985e2401c0c0816b007a1a14343872f0e421a3c07880bd1efa400c4564f7d96b6056c5ba4f5383023ffa02dc1411fb2))) (q (q (ReplayFast.packedGroup 6 0x9e02b86830e7e1984340873d0cee020c026803d04a23f9410a821916da086c0e18027054201941d88129001d15fe7a88c2e896b023414144b3814e02a40558c39183a3d1c5e842fb866a02d41f640839dce020a17bcbf103e63062153c07f187d0a8601380688107082c25b8ffb02f20134000803d188602ac041823b010a1a1c39086d1054230141538c3704be09542c142a7811612dc6218c490c86191416c82a704a60bea153c4b7054e3122150c0910d8e09442c14083896e310c055820b189212cc25a8ffb02f20134000803d010604b46028249010a1a0c34286870e7e1cbc39086b30d1e1b4415082f7186e0c24003829f05823d1c186901317990bde6218c490c86191416c87c901360bdc05b82fb8bba306c2e589f685ef310c32386430a323c9c5e642a180022fcc1508c370d6a0c1a150cbf3039209245968179009a18dc16c8207041a0bdc17d859305ce15fc1504083896e310c055820b18923fec0bc804d000200f40468083180a092404286870e421b4434d900b06120c1c35a8bf3057230b235ac1f3185a0c6c60d469b896e31241248c4302f2190c32282d905ee0c2c2eb89f70b960a0c60d42a785b205e412482fb053e0bdc18584b70c8e190c5f982a7054a2f3418681071d7206fa041c093096e020a105c20b0d36095c13086b48d37101434d46b5984a07cc5fc469b8416403c5bb4675863630c2332c0a9013e2d8a105c20b04c2095c25b8ee70b05197e5fa81f31839160e60d857983e62fca105c0010c8e190c322857900b210041e383c9013616fc19a820b07d915ee5f281ef17e915e625b8405201e000a105c0b50bc104b602b80838d8e000e5f981ef17c50006000800301562edc09689eb0106061400180ab04160b6461c420b80b6000c055812f9fb2301a096c00301563b9c6218083096e000c05581871899020e7ff800380b6025c04a80031dce403c4ea40038002016c7ec8c3302d6025c04a803d0006020c0c18185030e068c7ba80850d061a1c39f87210d321acc36f8707201e04b4098820b1fd904b6773812f025a0aa4060813505b211267be8c36825b2e8c0968c3e825f18dc5948c011f0a2e446058c0d018204d457782e505ad04b606082d90269020e001800100b63f64619816b012e025401e812d032606440d1900d025e3b9c041820b0d321cfc34184490109082e098813301820b645cc4083812a025c02d8193034600047ec8c3302d600f41058083010904be806812d0326000c5c2812f1dce11261518fa6825f2e148068095012e016c09681930346064400180011fb230cc0b58089007a021434086830e7a1cfc33986990d661b7c0978ee70552030409a82d9179630dc34d81110782001402342a997322e6c17c83c0825b016c7ec812d201a025404b81a300fe09241548f5117fd04b6806805b05523dd400180011fb230cc0b5803d010a04b47a8818f00fe000402d8fd9186605ac01e80850d061cfc36f800308923b9c2bc800b01820f045cd457988922f24773800100b63f64619816b007a0214342872f0d1e1a0c39f86df0d021cf43398003172e3d4c08884470af20f046164579812e00f4198800507120e4c023444980b60efe7ec8bfe825b1a1c39087070d061cfc36f86b30d3230cc0b5812d026604c400583bf05b230fc77383c1186d0efe34387210e0e2f0460584e90a02301a096c16b0112023c0a0812d025e0a8c5e58ee70286051461b8b8116ce160401a83bf079601da151c2d913d504be5eb8c3f1e560b6410d81350012081a096cbc1181613a40cd88ac8007000402d8fd9186605ac04b8095007a000c0c18185030e402c0d190051eea0b6404286830d0e1cfc39086990da24034773812d061a0a8c060812e85470b6431b84c70772311c59684b513ea0bdc17d85790afe0ba415143b985b20ee2186cba1096e2e6a096cf3918a9000e02d816b012e025432f81930322000c0d1812d05e23b9c8078fa705b215ec224830c8af72e8c1fc8b9a889300f422442f19fb2403c10541a3a0363f64600900f0b6504b6001865f0322000402d8fd9186605ac04b8095007a0214341873f0d321acc773900f010604b40978009018208347a28ba2825b197c00180830d0a1cbc34786810e7a1a940c984e302d604b416c81a31795020e342872f0d1e1a0439e86a50326016c7ec8c0105e22f02001c65f0322000c8068083061b0c345eb408380b63f641058083025204ac0a08001186605ac04b803d028605142bd83f91dce2e6c5c18b6902223ca45f1821b0056071c10386b50e5e199433a868f001e011c7a983310726111c1c4457b9e4a0ef61f88c4e84173e141fc8c0c8007197c0c9805b1fb2403400181478b663f72001c65f201a04ac0a0800100b63f64619816b0112023c01e80850d021a0c342873d0e7e1cbc33986a50d321acc36f868f170a3b9c0018bd717b22f3417c8581077a082c1e58063043601ec5ad40038252131c09581410322064c000805b1fb230cc0b5803d0c6e051c0a1814516e204447a98fd5088e106414f84f109f6069c2bd80030af215fc2c08c37165a0a8a001c1110002016c7ec8c33007a08347d680030d36011a2bdc29f0c6e2cbc61f8f251f5a160c2bd82a296e32dd45b84b8580b63f645ed465f8002016c7ec8c3302d600f48028f7517c20654806807f0492) (ReplayFast.packedGroup 6 0x2dc04d4005809a05dc01e8085000a009c02288ac800b009c00282a31dce1a1c39087070d061cfc36f8177004e0134000824309d2292427e800b04a204b417c83bb081a2bc2005cf8518120eec1d483cd18050016341873f0d321a0439e867302ee009c0268001007a00140058047026207bc0a08bdf058602dc17b43c1804e000412b85bf05f207dc1518bea85f3015c10a809d84ee026a006c027009a00f4049809907de003461e81791dce101461b8ff9054e021434086830e7a1cfc33b86df013a001417c8f7d18010be6094821516ce086c1e78068813b0f041dd8c01079e04a45b3400d87de009c0268001007a05dc2028ff9010a1a0c343873f0e421a6436f87071dce02741e5800d0546191c322824309d210241dd8a791f0a04a41f44243988e302c1dd8129079e2db2006c03d004e10141f7804d02ee3fe4042813300021a0c39f86990d0e1c843838ee7013a0f2c1d183930d121c2439186850e5e1ab432386430662002c006813505b2090c223838d0a8e077c0f782ef17be286c2da8321081e1464572424382ee0fbc04c8093010613ac5d08c0b18a2086422f824282671a0c39f86b30d3205dc0268f250cea0be4099409d82ee0fbc0268637164e2fe45f98bfb09d627ac57784e9088e0b4c27d850105ae2efc04e8b8e8797009c3218645096604cc5778a4906fe2bac2d885d715e104ce341873f0dbe1a640bb83ef011a024c013804d1e4a19d41dd82d907960f341e7813318822dbc0a0803700ed12ce341873f0d321a0439e867302ee0234013804d000200f4002800b008e04c40f7814117be0b0c17bc321036d0b0e32386430a322ef40cd8ae48487007c081409d811a17ec2f78107037e0c841614027813a12cc013865f0486198c12f8f95000d090e121802700022dd427a84f9013a0bda32fc2430cbe2f64013800116ea30925eccbd90b5e02746168ee71f4d2f66121802700022dd427a84f9013a0a9c17b8be50cc702741218c3885ef191c3218bd91689090e5ba809d05ee0fec15383f50cc6001c60c82431845198e5ba8027000213e427a82f70c8e190c12986631e8e2d1622b851c8cc702745ba82f707f60a9c1fa81a318450bde013800116ea13d427c8447013a191c32182f7054e0fd46168c25165e3d8c22b851d0cc62d140ba81f3171d2d161fa804d007a0214342872f0d1e07cc5964663809a049c5a28b950182198c7b84c2d9ff2308a612c4f509f2191c2fd85ef0c8609547a383070612147418d845b058d308e013800116ea13e4223809d009a00f45fbcf6308ae2e6461d80c102ea04545f4c0851eb603ca17bc027013a2dd45f082f717cb190c32282631f250bde04e82f697c3000427a84f90c8e190c32282571dce115c36885c30a3a014c1c08f4716ce0fa461b83cf074a1f5a35ac6430c8a1ad25e5c12702da3dac5e582c106112f6e05a8b7697b33d1c61c4bcd80b20f225bac403004d2cbe121824d17d903de0f98bea813b009c00080f7013a02a404f80ab183a2dd416c8b6b00a6100c5bb8ee7165d2e161528581133d2cbe17684e30bf617bc6218f67165e2fd416482a516c6267c2c08c4e96ef094c04d4b7596d604a46034b5b8c8619141fa86b51e4903de77380f690db01641e48335078e1914129809b016a070207bc0f705b2009c0008b5b07de21b47b18b7507f631241fa8c4296eb2e6c17685fb0bde2fcc1648b71854a2682436c02701ee2d6c16c83f1076e00041f784f909c6000422b886d165e04546254b6384ae1b425adc0f7048e05dc013804d000200f404286850e5e1a3c5ad83b91ec6100c5cd84f90182111c22b80f3022a31125adc0f7048e01340bb803d010a1a14397868f004e100c4ea8b5b04c22d8c7ca49d58002100c27c8447007a275422b80c101e604546294b6384a6403a5adc02701ee091c0268177007a0214342872f0d1e07dc5964b2f9ece2e724eacf631745020e0bb804d01051ad61308f92849f101c62740f79dce1ad407b83f507f2310a07bc6b5049e05dc013804d000200f404286850e5e1a3c07b8fd91ec6100c5c884f90182111c22b80f3022a302207bc6b5004e1a6c4ea802702ee093c026803d010a1a14397868f01ee2cb6000803d1ec6100c5c784f90182111c22b80f3022a2fda07bc24f007a0214342872f0d1e0bb40008b2d013213e42238f6308ae07cc01e8ff718462e5408a80f6965b015c00086470c86191410a8239080613e427a809b08ae02cc28e49d580ae009c00082510da3191c321840309f213d404d8457016e147234dc24f009a05dc0008beb1ec6100c34d8b908d6b009c1d886748d3713e406082a5088e3dc233acc0d00ae1b1c7db43b1880e0ec41fdc261201d0ec6000840704160834150cbeb03e62ff2106c6430c8a09747c9420b880e13e422384f502ee0134323864304ae3d8c22b851d016e026c02b8c0517d6301c5c8824b07e2020e06082a51ee1009e773820b010631546238027014e02a404f8bd5184a2db47a38c3d041a04a61288fe4804f082c0418c47004e30f40948bf907f6001a094c0830252000412a8675060d009e105808318aa009c7ec820d8772302a013c20b010631541fc804d02ee00f412780850d061cfc3598bf9004e302c2c082d903920832013c08317f2082c62a83f9009a05dc01e824f010a009c094c1f31849)) (q (ReplayFast.packedGroup 6 0x154000813f018a02ec79780051eaa00f402883f90b022fac5bc8b91021a0a9407886910e421a1c04280a7013e2f040ab8b60826b00140138055000204fc06280bb1e5e00f46068c5505ae013c7fd86910e421a1c04280a7013e04d2097c647025d04ce002897c815700147aa80ab049e3f640998c070b023e22161cb911eba2f02127c0050156093c01380990126000c0008ff9176e3cbc09f801f0176031410c8ee7028e0b4a127c099012600147aa8001049e0ffc5db8c43027e160400f8219180d02ae04c8093000600140008403004e0bc47ec85b305863cbc09f801f018a07942a38fd90b66001401380ab07de00f41bf82f7009e021434086890e7a1c2433987230762171c2da43b1815600f45d18b87005204341d2804685ef190c32285d7181a171c1d28a6285e30014201802700063fe40558099012600041618f2f027e007c05d80c504323b9c169c3ef000a3d5401e82d3009e0214342872f0d1e0b5c2c08bf3173608345c142d7807a2e8c5c3820d17f50b4e1f78099012600f407b8beb1722014415280851eb63e0a161c0ab07de026404980051eaa00f45dd8ee71f322ed4094821500a22e9c5ac821b010a00ac1e78f5700d10aa60bd8ba317360a8e2c08b90841b0a947c0413597ae055c5b7400b800a1ada001c0050002191c12b800b04ae00140008647080a04d42028003000a08341fd8257080a16fc0018005000217ec2f78ef900120b2479786b6841b191c322805500a601645ac83e905ee2ed20bfc24b17d5000e12b80050002191c001800b976601547a0813f018a1014005400384ae00140008647080a000c09acbb7025f01547a0813f018a002e09a809a800710141fd80051eaa191c3228ee7000601540298bb507d20ed43f74003828e101477382570b7e04bc123804f000a000401e8b63004e002c04286810e7a1b9c00185c5028e00147aa83b5074a10420a3c0050002029c04f80ab17a22dac0ab8bb6825f00140008647025e3f645d680551e8204fc062840516ee04d605a80b702d1010e00280011766300402a8042825f095c00084050b7e0be40fb8bea81ef00140008bb5180a010e7a5813e804f05ec0bf8ba11e5e2ee2002c027000a010c456408383e63dca004cb5f143500160028147001203dc00381348013002461c8083001204bc0048bf503e6051e0048005183900260028027000217ec2f7800907de0fd41f8800b1e4a2d6c5f28ee71ec630dc5f983b105922e6c006c2d9054a2672004c00501ee0024003800d026b07cc595400d800a03dc00480070019002600286430c8a03dc2ee8027041a0aa407b82a31fb2051c026803d004e001432186450bba083409a8177010a1a0c39f86b30d32049c0044135854e30042e58ee7026900266068fe900110a8e106802701ee001432186450bba0b4a106c005004e0b0c00280570d8e003207bc0f7000a081e2028be481ef001407b84050d6903de16b8207004e0a8c00282d7080a083407b42d7800a009c202820d05850b4e1548f48840f07cc5f84135986e16045764009804e013409a89e9001209a410342c39fb627aa154c5cb15e1068e5978f4c82f33e441228bec801b2f745f64005800200147ec8253001a0fbc0bc82f1201e3fec15482a707f2068a154cffb004e00041df82d683473134621886d09e905e61f783f507e20fec7924133880a313a006c00d000a15fc0068c39004e0a8c006812f000900360028253000204cc006817702ea2f2c7a3817911aa2e62006c00d05860014000825306120b0414f83071ea23d1c17681331fb2009c16982a713d616fc77c8275101e080c3ca400d826600141298027009a000401e81a3010a1a14397868f05520fec1dd82a7187a3b9c368800d186d0eee1298fd9004e000416b84f907760efe16c87bd0da10eee223803d08ce115c5c88c090182045407942d79816315477382d913ce311a154c04d007a04cc0028253034602147ec802707760b5c15443bb82660fec00242d782660014129802700020b5c34387210e0e00147ec802713d613a416c850117810bde1e787e285af02dc40a809a826700141298fd9000204cc1768f4706123d445e5829f0582101403f82d3809a00f45ff8249010a1a14397868f172e3f540888bc8858700147a883be826704cc2018178826700147ec8405004e04cc154cc01054e3b9c2244133800a3f642028147009a00f404286870e421c1c341873f0d320234013800102660aa4151840318150aa67ec804d0c6e13ac4f58aef09d2111c16c82d309f614047c28b2905ae2f045c88103037202ec7b4417982ee05e461e4083804e0a8a002c00504aa0004183831b01062fba096c50115c9020e000800504aa0c1c18d86a6801b015c61a880e800b15ec002800d01060fbc1fa83f117c23c92041c00d000a0134000803d080613e45f084471ff22fda006c005004e000400683f507e204b4792400d82ee0014013804d000200f43238643001a13e427a8447025a3fe404286830d0a1cfc39786990d661b7c34789d5165a3b9c7b1845701060aa428e869b016e090e02b82510135082e02c83c6825b095c77386d104160b643de400d8806001600580051ffa2fc2005c3f307e24022002c177001a009c0268001007a0f047fc80850d0e1c84383800517f227ac40a84e905b214045f58bbf04a2) (ReplayFast.packedGroup 6 0x20c164800b0002065401e806909e60022034c097012a16fc0d482751f7500f6323864500d20fa407a82d9017600f415280a881eb301c5f58b61200a0f3c15289aa8107002c0c1819101ea04a40268001167e2cc45a88b4d1676001c59e804104960fdc1e7808281eb002c0c8818301ee0b6407a40f78c86191c28c8c07178240140968c0a81eb190c3238519000213cc5a88b4d167614044f240bb933e26741da899a805300040148b40815700045a940a996ba0022041c02f1ec1002e7e1800b00ff00045a3400b809a01fc005805704a2085410d812902ee00045a5804780022d4c1fc8b3f0082011a03fc00b080a094417c85be80d3191432383e9061a2e745ab83cf14f1011e0008b3f169a2cf4598824b005e0f3c052800d9fc601a2005c001001600347e18005008e2d1a02dcb4509f1011e2fd85ef05920b640238bf316e22e6a023c5fb0bde0b24014c2d9005100f625b830d054a2fe2014c001167e2cd45c28b52801b000459b82570016191c3228005080a170c00686d109f2014c22b838107d200a461b8c3916ce30ec1e783a10fad00a616c87c8801b17ec2f782c900022cfc59a8b4709e60032013c0011695002e0008b37000a3d8c00084f3000227ac16c8b46800f000459d80af169900160008b408007000c123824517e1000e0bf8c0080030004001800500b6097c183830906160a7c1608027000e3d1c7b5800b07fe04ba003c02700b6001c00140278006016c000825f06120ae45b9800300b6000412f830905823f640028f6b1eb204cc7a382a880170154000813f01763d040a08f2f000a002c7ae817d17a9002e5c58173174100160018005028e002c01380078052001a013c003000a051c005800104be0c24160829f060e0c2c7ec80591e8e009c7a0813f008e04bc0a080bb08020b0c124807e804f000400181470152002e00280590002009c005813f00420f2404c83ef0802068c07a4005828e000c041800104be0c241608fd9007a00140038207000500160558055000204fc05d8f410282000c7c68309053e0c1c18580051eaa191c3218f47025e2d54161816904920814100807f10d2214c203807304ea1464433886f1f2e21aa055c00300020c1c0028f5502662eb411e820504022ebc20285bf1df209d43c5403d8006020c000825f06120ae4183803d0c8602ac02a8f41027e3e3405d8047065e06bc04d83ef02f20214027805101ed05e6001800104be0c2415c829f007a1a14397868f02f22dfc07841798006000412f8309057200147da404780aa000409f80bb003e3d040a0800304be0c24160829f060e0c2c7ec803d1e8e04bc5aa82c3011a0fbc0278f43010a011c5c540ab8006020c00080a984be0c2415c80051761020e00185fb0bde020c0548f2f015604d67e78fa506360b1a054c0a9014e000c0028fc11749020e00180010bf617bc041823b060e0c24185829f026a01547978f41027e3cf41638141003e02ec18d821902f20b0a09ac003000208ec1838005175208fc7d78bae8107000c000800b00aa04fc00f8c13026a009c00180051eaa083403f8083049d083609a83ef0006009c5f24135800a3d540138003001603d412d8263049e01fc15085810af103d602a8001027e02ec00f8f4102823cbc001803d060e0c2479e821906160a7c5aa82c3009e021434086850e7a1cbc352868f034203c45c540278006001400085fb0bde0954183830906363ecc1634003804e3ea400280271f722ecc02a8001027e03145c0810d0176007c00180ab1eaa014407a8bf11fb230040218581054e098409a820d02fa30f4154c4070d69083601e8047010904d61f783fa808f00f4342872f0d1e15f407840279dce009a014c4010d69009e0028f55026a009c7ec81331e5e0aa409a80271fb204cc02a8001027e031405d8021003e000c0558f2f0b6600f41068b9b17063014014810d009e011c04283ef16b6310a023c03d0d021a1439e872f0ce61a3c02380f301e20e4c223829f013d083609a80271fb204cc02a8001027e031405d8021003e000c0558f2f000a3d5412785b3007a014410682d3010908360028f551fb20a8c01e86810d0a1cf439786730d1e3c8c2c08b791f0600a4086829f008e03cc1c98447013f078c04c8388804f04d400180050002191c3218645013e0154797813f018a08340bd8171004e2e545d18b9b1716100c27c815708ae17745ce83e916ae2e7c2e583cf1f8e2242106c0030b0604d47fc8003013e0834169c3f9077908360288055000204fc06280bb01563cbc01e80850d0a1cbc347820d03e63e3a106c03d172a2df41068bec85470a8c5d1424f98362ff42c08c26826b000c20286b500063f8407ac003200102ae00080a701522d94332409f800a0c3a021d01d20062ff2001c0051eaa000c04f82a7008616047d44043813e010c1288c00813f000c00086470c8a02ac04f8fd904a604bc0998059078e0f2417d8b76813f3b9c0018ff9015600147aa8001007a17ec2f7800b00aa3cbc09f812f059202ec0628251026a13e42238fb7013e16045f98b9b17060724152810d01ea1a4439086af0a92077a04fcf2f180a2e440bd809e826b094402a8001027e031405d8f2f000a3d5401e8027026a027c7c28bf317362e0c0e482a5021a268407882030d22250c39082710d5e27342d881de813f)))) (q (q (q (ReplayFast.packedGroup 6 0x2cc04d458589be3bd404d805302c9160e19983a90711160601b80768aff082c5e68335038115f626c81688a3716ac1f545158a36192c28a457b831204022bcc185037d15260c984f68a73152c2a786028a23014c0b344f389ba193a275c33f067a180a274c185060d013e02782470dc112f626b83e289770cdc1b744b98646193a259c28b052d112613f8659065510b620183908857063c04d44299dfe0c4a213c25704f5104604a81b687f7168c32743f989b6193a1fac5a5046d0f4e0c983d287e7125c20d8f1487df0cdc1b943d5899e08121e9c2631da50f2e2d38ece8793022c0448306878f3dbc0d343c586660dba1e0c02306e10efe1998390807b01d401e8076877b10141ddc33307150ee61278204876f098c18341a18cde06821d8c33306e50ce6102824f06290cde19c83370c050c460278fd2861f18e42c4430d8c72161a17dc6390b09077e31d84b88263181c29c4065809a04c2025c04b00c9010602081de81f300fc07c40678096019a17cc60908590bde304842a85e3182421442db8c7a0b6a16fc63b09790b7631d84ba85af18f416f42d38c7a0b72161c609084d0b0639b86f885531cdc36142a78e6e1c5a0d4c74503510a8e3a286b885431cbc345424f8dba1b6a125c6dd0d9d092636e86bc84831b74351423d8dba1a5211dc7130e21086638986fa842f1c4c37842158e261b92109c7130d410846392871e841b1c9437142098e4a1c62103c74f0e39003e39f800e840b1d3432042018e9619020d4c7430c81069e3a08640834b1d2432041a38e8e19020d0c72d0bd905fe39585ec801f1984007417d8c763f420bdc6171e1d05e626e8f0482e71864789417180ae084203ec05300f901e6029807882d701641e2415780ae08620aac0570425051e02b8214827f015c10b407780a601da03ac05300e901ee029807a81a70154069413d80aa04f2003c3ad000d04ee02b8f9a826b00047bd41338c2e1b4a097c33b1db504b60008b4e825300045a440f780022cfa079c001167903c60008b34815b000459840a383062522042c6570bc101a632d8eb08087060c080403d8b5608ca016c49f0c3218b2006c00d028a050c68f400d9a9a05246c2400b8b560f8a004c50f0a22193a003c0030bf617bc0038f2f0269001e00180071f623efa003cfbf053e000c7a3825500a20c6c7f983071ed6064c003800b053e0024001825506360c1c0c980891e8e3fcc7b5812d00a2000459f8b5116820fdc12281c904f6086c10486b30e7e1a0c0344009800e000c12a831b060e064c7a38ff31ed60144004800b8252020410d8001166e2cec2798b3d1662030401781450142019409886770e7a1a5a004c00304aa0c6c1838f471fe63dac0478001167e2d04122858101ee2d4a003c00304aa0c6c1838193012e3d1c7f98f6b025a2e3c5c48b8b1ebe2e8418683f7000e0024577400780063fcc12a831b060e064c5c4830d164a3d1c5c5826505da191c31b812902ca2d5c0a2800711e2239448582e107aa0f4c762400980a22e4415182450b862e742a380af0cd6077a003c6470c8a0fa2001c007000600040048b4b168e01440c08f4102aa05040ab8f2f00022d0c59a80a316622ccc120803f02f600b400680650cf21cfc341800b16990036000821b043e3e8c5a0400980022d1c0008b4b000e00347ec80430c860cb400180511e5e00045a180ad166a2cec01f817b062200f459980bd021604bc0c68b5107ee021434086850e7a1cbc352868f034e03c4079829f09ca0022097c0011e5e2cd401f80511e8205040d086a90d561cbc390868f0d0e03cc042844707de0fdc27c8b50807b00045a08b430c8a056c5988235043e255a006c03d000f00340018f2f00aa17ec2f78007030204fc00f8517058a0c847e5400780fe000c79781270bf617bc00382c5025d001e0018127000e04be0d2800d1fb200045a58b41016216045a94007801a000c0008b4b01622d4c0008fd9168216041fc82471e5e2cd401f8b3b02e2014400380850d061cfc35982cb0276086c10481c716790036001800d1e5e17ec2f782c900022d1c0c08f4102aa055c09381a51e5e17ec14c8321001200043238645167e2d2c59a82a5076a0fa44d6400d80fe000c79785fb0bde0b24006412d807e01045c7400d824e0694797805500022cfc5a58b3b166a0104125805102e20a9407b8b5307f216045a08fa30252086c59e8b31014200bc00683b5137103de02880410002095c5a6800707e20214342872f0d5a03dc0ef81c3039208645a040f784ae151c20285c28007000c7e140f58306026a05dcfd90009000e03f8027000602ec7ec800116a60ee45a040bb800602c620283fa8153015c75b408381860a6a023c0011675000e001803d805200047bf8b3e805300045a1400b87e202c2001cfc300fe00045a5800b012a023c0148215043604a4001804d02d6011a014c5fb0bde020c16480290007000c5f981f117c5000e0058097012a16fc04780010c8e17ec2f7864501060b240018129042a0fa413a8009007a061c0b280a9167e0a940f88b8c8153002405d812b11b900f625b8be703e22fe2001c5fb0bde020c164800b009a0004001803d000a0b6459f8187000202a41528b34815307240208095012e170c2a3816b133e26740ef83b70d621c243448069800e021201ec5fb0bde) (ReplayFast.packedGroup 6 0x15c71b83af02a6391a1d7c05500ae37a4048801b03c60c6c37c886c8483024400d81e30436015c12083af03fa33121d7c09100a6015c0f783af1916318c18d86f919b2329415281450ee1090602b80550e8d054e0f98cb480c315ac412405f80be1c8416788330b0a024400d81e30436080c030831b0df212fc171863d0c0a1ebc3c1873505b6035c3eb84db0fd2167c03182050482054a16dc05300aa1d1438c406180be192c048808f00c2238a0edc5b503450186029831d00c21d2a02fc05f0642076c3a580910036078c02b80551bde37cc0f98c9883b70c84048801b03c6015c0ed82db075e33140fc8e62875f07bc0f68cd685b7024400d81e300ae1ce20edc31d0642014c030c2d91216088c10e8d5c80bf1c8416788330b0a1d34366805f00c204ac2b8881080c315c43c2405f93361b344be80910036078c02c80530092015c32c864f0b46168439a82db03ae391c4378e4b1aa238dc7018db3047e1dc43a88777075e0ecc02f806102de03040ed866893371b344be80910036078c10d808700ae0c8c18d827f0c9e168416d81d710db21b4437877085b7024400d81e30f561e0416d874092fb080c39a46cd9336080c366874b92fa1d2a366c21b0122021c0298055064609fc32785a30b421fa43c186cd103d266e048801b03c6086c043805900a6015c02a8d371b4e37bc6fc8de9044e37cc191831b04fe193c6fb85a31bf60a941e787a292fb014c02a8223043a34e2485cd53043e3942478c05900a60fa2472c2031059238e184832c8e83015c3a088e3028a05246bf48e38e82014c02b8d170286351a437c05300ae35440a28e028e9b024404780590612000a366c06303ae34ca16dc21b010e0a2443780d70122016402b82db063609fc2d087e710161f5440f42db851221bc19682ed00a6015416d82030f061fa439a80630e9634d40f78c5a85b70a2417182db0d9a084c3a685a10ae2238a3a6c7810e9a202a471c78510221d36171805700aa131c09581530e9a1d2a437c21b0c0a024404385a70b4609fc19682ed10de1e04405881f098e1c22437c05703ae1d2c39a82030e73391c65a81f31c6d1cd639c87828b0b014c02a85850c8313640d981648b0b024400d81e305c618f4049808f00b2014c02a864111c6137c2c2816706420c7419280d701ce000c327858b0b4e21bc33087a90e6a205a437c0910036078c3d287f70e6b075c437466189921982320c0910036078c171863d0c0a014c02a859f11ca190426e84e711e2058418e890b0906068c39a8efd0c1e1eca485c05900ae1ea440487d5103123c631e80d70cc21d943d488090c1e1892320c8e50b3e0b8c31e860500a601540b380d701ce139c33087650f52122c32081a28cc3181424182010346085c33044e78c0a1d843d287f509ce3b0a472c05300aa12fc26784cb02ce039c3fa48e385c618f4302805300aa1d7c3d187e51d861cd446a81a3097e13240b380e70fc123562c987e890df015c3a5886d05b238f465d81f31ca121b67248db3054a38da435c3b503bd21a62428867882e0bc2157c615055d214e20a847305e11f5e00c801101d51f5610183b51cfa36fc1528e648e9f148c10183b5061d1d361138df28e97014c02b80551a6637a410f8dea8e9319340b24747993207bc6f74745878e0a946b18da5029634921e3c05300aa37746b8814b1a690b5e31e805700aa0b5c5d583c68e87169411a474180a6015c02a8d371bbe052c6b9472f8e5e1eca39fc2350e7b024404382828e1318f417187088e7304ac40747378bfe0a6a38ec71d105216643cd471d8b1a164c3ce471980a60154364c71d0e32360c0a48d4a8d831b24360472f85de1f5238ec71d1bc51cb62c987ae8e571fe424188188e4b1e9424187a88e47186431847218032023c08046658cca068a38fc69b05851c766ba814b1a791c660a181451a351c5e0a48d4e8e2709640e581e48e2300dc03c47098b26080c0d38f6f05b507460e881d30c051c1e753847709ca1bee380870d0a0d1be605b832104f51b7606086dc8de302dc0c2809a8dcf02dc0c3809a8d3b3a441cc8e928cfb10141c745e989b2125420d8f008263148c09842b3879e0f3468e42ab855617a415940678d3a19f403346e584aa09ea371c23b04011b8612f81e28dbf034478c46dd807e2fa236dc52d0da3187c30141098312032c08446cf88060e3a353c3fd0d4d0a1611780b500f109f6142808b04f91b2e195815f0c9d1b1e0ae829a8d87095418446bd91c60ba44e946b9882a11b417846b789aa193a35ac4d50b651ace26a843c8d63194431746af8bde193a356c43d0d5717f429e46a786760e2a352c6510c9d0dde2d085e086db0db400b83768d4718b42f8853e8d4317fc2a1469b842e080234cc6530c9d1a5e26085068d2b1884162469188361102347c65b0a251a2e32b851c8d130694108830e8d0f106c21f468586ca150a341c6570c9d1a0637686ca8cf3196c0d9832a8cef084c10045058e1a141233ac35f1dd919ce29580248cd7085c39c8efc8ccb1bb417846638cb2193a330c73505e2179c77e465f8a5614a40124207840e069a04ec27101391626261858883633cb418a41ab836206ac04d46418e6a3ab231bc0e7053517b62c5864e841b083438245cb894a1b4a2dac7351df916ce32d864e8b13105c16f458780a6)) (q (ReplayFast.packedGroup 6 0x181c3444b85890211b44404b8388ee2252344c6390b1e148c344417784ba16fa027c177009d2dae2c78b6a829f0b940a74869898621a2378c2550de10c462d185e0848f091c188473989aa1ce215bc1cd056d2cae26f8b2a9703060c08141318b1e04c235cc4c90d7115ee065857a8aef000476c40518ca63b1a026c04d00a215da125c65304951f5e2cf87d696ff18f43e4466d8806115c2c141398cda04e25bec4a10a252de60d987a696eb125c21e4b7384a607a215bc2b703cd2dc630082c691db064c27a46bd8d7a0b8417288ec96df248c17289e296db1bac1784b6b869a04c238bc71716d6165c2ca8a8496d71c5c584859b15251c5e2c685910b1e2a1a36cc6d90e2e379a5b3c4d5087d2d9605b851496c7188430f838c96bf29742d88a5e96bb15c42af8a5a96b715cc2b88a5496b329741a48a90860b11841824b57808a233a0a7c4c7029d2d56301833716a714bc0124b518cb217725a7c27b0b4a0a0a2dec4d90cae2cc22ddc5bb013216f25a6c25303c92d2e01b8074969311cc23c847f15652d1e1688b4585160a6a5a1c4db08852d062fa829a967f130c20b82c28dc71b8c28646d98296050c6a0423b8632143411d86d8967b09ac1738318967717f42214b37896212bc26d841b08852cd676084df08852cce33682c2966316943274027800e009a597cd0707a231aa433c4c310cd2cb626d8686965716ac03983ec9653067c6564b2789ba2f1a592caed18e6315c0a28c7095db2bb462e8149192d2bb60a5814318b527a62d0853c93cf105416149e584da0c624eac1ed03de339a4e9cc8d021e31e24d5ccf30226323a4cfcca303ea329a4cec1f703fe382a4cdce3f03ee32f2471c0e7053923560f981ef1c9d21b62d486a1052d20be2d48544904b1bd438548239dfe0c5240ec017003a008c755844090073b741c547fd880a0e2a3eec097011a06fa3d9c08d0116170a2efcf1103c503e60ba80c101f1176e2ed86490bbd06ae0d587a68e0b084438247ad88361ea631086028f4f136428c47a58a4e14f23d1c28f01c20a6a3b6c35306c600923abc03700f91d3e30c85068d9b012433488310d9a157c41346cd809219a43a786170d9a20c23a7c0490cd2017c283874f105e15ac3a588208e9f15c402f85070092159c3a588228e6b185c28340498f9201243d083b30f12017c40a812b11ca015c02a8df48e13134406c885280931c24024883289cf139c29f472d8b163afc120472b81ae0bc2393c0eb05391c962c8874e8e13017c32a87090e4a18ba290c5210c0e1c9a392c619100d1c2636e87088e471c8c69783cd1a551c8e1e783d11ba51c263d9844700be1c840498091011e0c2427b87088e33185c317470980ae01546fe8e8d05b21db40778dc08dbb207427288148d6b006c0f1450980b2014c2d383e88a0f195431742f58c020a6216bc6e30a0d0a9634d886884971274391404980921eca112c4d710d90126390874d00be1e8402482f50a121e2416b82250d6a2022112c6050122014c02b801b00aa131c095828905c618f46fa8d3b1b520894102824b05a60a940f18df085af1e84024805f05ea1e2414482e300a601542c58815098e04ac16b8d3b044637b2284c7a10092017c17a8789105a1ff4101859305120b8c02980190022015c26882d71aae05240758d8c89cf17fc14b42f58b0a0ecc02c805705ea137c3f288091032080c1da8e7a82ff05fc10b82c285eb0ecc3fa87650f52183c029805502ce035c312880880bb168432740498f42017c024805d05ea0b8c302863d0b0a1df43a984c11d861ccc0d483f18b261e0a17ac05f00ba1e2417a84c909821fca17ac4fb05c618f41f8848305e90fc627385930ff10bd617186050c7a01640298ead0e6606a42c5859f11aa0bce26f83e88483167c46a405d89f60b8c302863d0e5a1dc42c287250f4a1324100821704761d5c264805300aa09040cb805d02c10906264805900a6143412084df0f461e9c20b88e305850906264805300aa059c02ec0d710d21e9a024c05f00921e9c095814109f6023c04380550e321d5a024c72100be1e843d684cd009218143d082e30c7a16740d487331d861db2024c60f099a13ec17186050c7a0164029804900ae01544128201035208ec3998ec31dfa123423b82410512133410187091bea36f46ab8e7b05ea0bcc02e81450dba0fc41fb8508848311ac0a0805300aa1cac40187dd08361cd478a82411a75209602c80530b16167c2c988d5104a1fe426d836507d51eb626687a105c6181431e805f09061eb44cd860f1dfa1ccc0d4859d1049266e396866101b21d5a3d6c057090613340a082e30c0a18f402980550f5a3ab439981a90b261cd46fa82251a751eb62b885630f621eb44bec5a11217149c29f48e387ae0f346b047198372066c6f0405f859e20cc02f87190f4121be20b879490db168c47847d78b221e6a38cc5710e311ebe26984c70fc51d460298057046d1d2e02980570e8d1c6602980570e321d1e2d482368e3319a42b5882085b71d0438c82d905b51d16029805704611ce6250843c8d9b15c4419466980a6015c13a87428c8315c43e245b58c9a08d202fc05f0f911616029805509ba039c0b343b380a6015432043af89aa1254343424180c61fa20a9cd7b028a344a02fc2cf10661c842c2805f0482024400d81e30436) (ReplayFast.packedGroup 6 0x92733c5c30bb533a66748e6d03fe334a674c1f503ee33a2732c26103c9398e1ac80e71c8d37e66fc8c029c9f10242864e4b86de3926294853e9c8f1e8c14d828d004907b60fc81ed199138fe0e98156985f188421182930c051a0e26c8682985b38dc6178c2c968f2d1c14e4e3d94ca0d1c5654e3794ca2b2c2408b009c5728b45128561140d2e166e7810d19f121fe5c2887e9c4f22b4705c4e51155380e73388d519c537ee01c8dfb06dd37f6149829a85e701cc1794dfb85160cda34cc4d90d31031e06380c90c0537e60c381628a37137c28d4df79e3205826f9cb5d14b2158c5304a11837e05824ffc9cd05de27da44ac60d0c162b62440c073046d21d619a854288df21d4440848908de21da43aca1113fa11f443a488190e611cc4ff485588fe2272243c881090e122c42a488192b6124c42b447b88f6220424384931129220623d8a410916220223dc47108f6290216ec41709860b726f8cdf31bee37c26facdf51bee222423788aa9bef12242398a469beb2904553847d114137ce552889f08fa28fa6f8c88708de22a26f7c60d15bd37b630789cc9bd713641ad8f15088a10746f5864907da0f8c0ae8ed70a2937ae26c851d0a26057476b83e49bd30ccc1c64de781de37326d3c34d1b4d378e24d868a87b30f6459f4c4f89b21472395c1d716d50b7662781a6824f130c20a861501de0b7422781270dee058c375872a9bc30b4414b4dd3859e0caa6e0c6171b7f194c253862c9b67194c253851c9b53023427c4da7869628ca6d2c4dd087d36361c084b09b0b196477c832e9b0718746bac60316a714b45a94d738b460d6c1f14d6397d200926b0c48b117135761aa84429aaf03bc6d64d53892e1a1a38dc34d0e362daa4bac59d0b1e25d2451c48b08e2228a6a8c2d105310b7630a82dc9a97185456942dd81de0b725cfc4a5149126165cf8b6a85bb261416e43d9973e04c2106c20d07b1085631c82149a830b3414b4d3d95ca130c55a4d3b899213045564d3989321a1a697c4df189908561da82149a57194430d8f1c8df7130423c86fb1d4d349630c849f0da5347620686e29a37127c3194c4d8b461a92624c0ef008a048c2868715847a1c524c2cbf1089d1c1638282fa8d771aec4c24a4389d60e4251bc469080613d243fcc49146e11e443f4883989a290c239888297a318e42c98bd099b3122c1784cc5819e041265ec609177d32b6136894e99332fc4753435d8b4e0d742a24bbf85ce067c5df8204991f1864645c2cd0c6531ae2d0853e98bb0ffc1054c5b8842180a62ac3ad07c5314e1668f0a989f1bfc16e4c4d88de12244514c4988ea123c44a4c4781c60a6a622c62f0c6a18642544c43986200dc0b34c41883213947794c3f86c6150253fc4cf14fd30f6324832e987718e45904c398c7206a261bc26103c530d62938540973718345cd4c338b42151253ac19f0631299e53a8a669863058c0b380b300f12aa62b0898e94d30054011836e94cf29a426584c114cd29a653484c515511b4629386d097ab18e45ea4c2f8906121c2458882955718ec31c8aaa985b2ad42468a40984f2ad424888a0984b183c30589c68a4b1024282430d8a4a16c41864c238c0a076a60ec0e709ba306e2218c198c020a6a609c251016a09fa606c49108ee12344404c0b981611fc2498a429817220c23d88a289fb13f474e85031c5513f627f84fd1c4d30267148e9b0a023a7a288c0550a21301e0df8164980b0264046827e9807058c0b380b3037d05561288154980330042c8859312dd30064c9859f152d141627285051d4d25a64b485910b2616344b54bff8c9218b25fec5a10d492fee20d849908792fe60f08bf78aaa2fd62028388973b169c5ce42df824e0b7a5eac63b15dd2a4e31d8bd4932306a436a831892d325a4549859f13212fce19a83c292d3165c2cc896897e30b043814bef8c1e27225f6c03500e92fae27289b697d3187c297860297cf00d4571c0b500e9249e4938ae3098e24ba493c4c1099a249a5f2c03906e12f8e1a2813097c318743014a7b94f6132c266890c94f729ec269892a97bf2bdc2658a8a96a316845db49178b4a2d4248ac9150982131c48b49159552133448a4bdd8b3a06a2492c4d112492f66295854297af166c1a6871e924b130c264892497ab105c38f4bd185ce080253ac4c3099e132453a4baf89ae144a38dcbaf0e352f2e267863905ce08525e4c4cf034919ce2a2853f06d219ca5e3cfdf0bc12f067f785e0977f093c7e24bbd816e104413d471f8c121c7a5ddc6f3047a04925dcc0ef0de608f408f46898b5e175a1edc4a70da508561a685910c1208040d18689042a0a9c1ed822316d52ede32885d68d77163c35d4a8584ca17824c2c9850b3a166c4b44985930a167c54246bb8b2616444b3422b8d7608aa5d9c01700ed2ec62c8858f15112ebe10b82f8975710042ee469b8d360be25d4c2630bb92e9e0ce8199115d2e265c488f283630bbc0d84ba583160c1a282c7010a092e8e210802497433f5c77e434386862f325cfc2170e35162675d858883a7074c29f4b9d86ba1e925cdc47103b52e162428b849733108c301469d8d3a33ca385c50b0dfe1c2a5cbc0d90c492e5632b85188cd719ac17c4b91812a06fa5c7c35d0a8506c60d88eac96a309d45a84b8d833a1b8a5c5c59504092e260cd8878970f))) (q (q (ReplayFast.packedGroup 6 0x3f5630f82c88ffb11a424b87fc9fa70d140738897069a2cac4454fd184da3f2e1778fc78c7a0b847624fc580722d1a7e0c25f039b078c0e682969f77097c2ef434186822f32114c2e304510f0600a83c09f73097c15c85de9f6f145c7dac28d052d3ece13e8faf8b52242a7d6c5a90a7d3ea626d836508792e665cc80249e8b101c7a2417584da25da0b6c17502da32127d3cedb066a000a7d1c3af09aa12547d0c039087921ae20c886a9f37101c7cb4d878b4e15126bec4dd08852dd620d8b749a6b052c0a18d348c27088c1e8896e84bb09740ab42ad8c26077415646719d520bbc3384d7989b611126b8c60909a206a268acd711a29348e6918d79028a361a6b8cd71028a35f258ccb190ac615ac2b88b0296332c64587855f16092c662ad856716313e662b68b0e8d6b1ad404d4f9784c616fa4d5c9ab023a04446e64f959f2a04740888dc69f2b32340898ce69f2707a40f282bf1e2134a600e83709807004c60142d385120b4a604c191020d1d96694876518f1300e010837089fb13f46044259839609640f148ef83d202540834877980606260c181628197032c0c4484390ee067c0ce884290ef21dc0cd88ee90a32144510887d033623e2428c8511262066445c4851833e06744284f918b4a08ca7c7c0c302093e2e13081e89f13063c0834f8589161344611469789ca1a5a6d9c6531b653e0e26682d69a37186468d4f8189aa195c5be46b1859a1ac27bfc0e71e152a16379824f150a0c624b8cbbb05f1216630085f508d1215e4b888590906215a4b8c491091625c27bec4db07d93dee1658f0a9eeb131c17281a89ee70b2c2594f718cb20cb27b5c2e50dc52a56585859b15293da678881e69ecf0adc1c88a4300460afc0f34d29822e04446b44c5998b207dc6944f63825605f27b0c35f13d10ab614482ef05593d7e2d08f5d86be1e922bfc20b0b4615fa7adc1d102ad3d462a88e648e0f13043834db38c323d4228dc0730a3535ce26b8db296f3136c6b949258cb62de248ac92512293d6632883108d0b169c3424f578b523ca21f3cee700050f961f3864d07c92f763038bdc9eab00e477580ea9ea7066434f4f51893a18b27a6c26d1d893d2e01c836e9e930a3c14c469f898e105c06c82f10d3e053a7a2c2570dcd2f065e085d69e8708e411b826f02ad3cfe01b803902c13cf604a80970b7d301e02a8053180d0fae029805907d53cee07e8f399d8611a279bc0fd058d2e6671b8b98942301540298087011e2842796c52906b214f2725c4c3099e1f8a549ce4b0a891f6e2618a928ecb045c0858c8c8ebb1d9424684910eb91d963b284930fb53cae7a380028afb06cc2be4e91882e0bda0e9c193060d02b674881d301593ca6295853e9e4f3f642aa8f258b72055a5c8c08b17213c760c08f189d833b0451641d38b4208dc0e9895e9cf314ac6354c5b8c42316a731c7b30bb9257e11b823904e2055a36dc16902ca03744af437785161b6a056c3771c9a30b40564229840608a2056c0ad1c9b168434185f70a7d02b605683778b420ddc07385111c921aac2214e4986d6398a6afc359090f1074221444b828e176a056c5a10896242c0568b0110660ddc74884870b420fb42d08d5b86d239f2243cacb0992121a4afc0550049112e748844b12bd26363d985da92bf168448584b1131a257a3c7c755008a1e3a603c087011e301a4c6cd5b0a7d257e4c6895e9ab714ac09f8d559aaa39e46af82231ca535566aa821d044e356a6aacd55043e39326fbc4c90a19112e1bb80ad1d2216840a3844b1c7a0fa46fb80171cf938f6043809104f538ae05b81be9bef14fc2a285ff188e0dba225c5a11bee2f34294844a9bef39240b541478132051a1bbc64b1bee0dda243ce2b1c7a121a0c4c18902053ae604a8f3e9bef192c05685a1121621d46fb4db185c22532372c3c90dc921d63d98426890f266454e8acb1d722bca0a3c08d04f502b674885a10cb202b426c81b3028d02b674880ad0cb2168426e864f028e17dc342887500060c7c77f41478c9e17dc77a8542815b196474885a11e4636c432784b1025a02b40798487044e088c014800504e6051a77ac16502d2015477a80c51f1a00e40018335004936c62d08db102be3c726d8ce911b6219646fb4875878614a443a4db18b42242c26f86590a7e15142f085291dd609cc1b78db10b8537de2d085d69b63025c01c8df698ff36c46c38c7f022235b2791c27504713c7614d8f158bfe14fa71ece3d153936c67898c95022e36c2789c10b021a32ba787c65904ea08cc1968f0584b6055a780c00306363bfe7c580289deb008c00f8f191e76025c76dcbcd000536a60448da89db3097c0f24ed384c6170a761c40307152aa655489989d8327e417789ce9d773c640b14e918b423a442a1852b0bfe3aec0298e7b988e39ea3d4c28b0f513aee74885a10a52150a5d5cbab0415257e2b1895e9d730b9c2cf8a92970b2e146cc4eb785c60b9c4ec4d3d8c3e38dc3014c0d8ac6297246ac333184907b60f68cb911aa38ea605cc0d181534ee69d8d3c9d3b033c3014aa99642080c4fc498d955226325ccc62117313a462d0803700a639f24c6c565131939f629f85ff0a5214ac73dc29b1cdb03740124c25851a0a3c01241db8c0a30940ed4e37852239b2701c0970715121e2438e3683db07b47014e6d8526) (ReplayFast.packedGroup 6 0x168411281bf0e9618cc3c481bf00b2015435b896f0f361d543c583b502562ed46f2819b07e21e5a35bc1bf00b2014c35b86dd00c61bb43ac87c3076a35345b4819b07e21efa376c1bf00a6015409582031f8634c43b4819b07e2206236ec7b704061fa235bc05700aa1a0c3db875f02562eb46ef819b07e21f92341c05900a6015c02a80631ab234dc1da812b0f8518ce02980570ec61df43f1879500c632d46a38b61033620241f8c6570d6d00360df8019002203ac3a5800d0efa1e5465a8740801b06fc1128011003203ac02c8057001a1d4c3b987770f061dbc1da82031b1e383c08b8cda801b06fc02980550e82003431983f10ff21fa43e1879b01b2018c0958d1087e331941da896e844b168c027805900a6006400883e909b603ac1f88683009e168c11281bf00a6006c4af86dd10ad0fc602c805307ca08942d183e909b60fc402c805307ca004400c85a307d2136c07581bf00aa1e241d486d887e3004400c80eb068a06fc027862300a6007402a875d09620dcc36c874b0efa1dcc3b7877905c60fc43ed46d98db2348a358c053003a004400d84bf0d621b6c3be84c509821ddc112877e8d63133426387af044a2022319c7630ebe0ed43b4400d80b2014c02a800d0c6637940a58d3e8d571284345469f8ad61e02341c75309161de2319c05900a601540068d768a6b0d7c35587388a231d9c24587f687d7136c1b283ea87ef0d7c5ba43f5809e15ac3f343cb80a6015c1fa424189422d9a113c2410fae25ba0dfc0930122023c043801d05b606fc0db822700c216841838edb0d050f1e2b587d080c3018402743018a6a308a113c227011e021c16d81b7037e136428880e707960c043a5871d01ae1f2431e804f0c0a0f1c3ad87cf0f9a1e34245841705c619921e5c05900a60f2a1e3c2db011e021c0df81b709b2144406b80e70f920b843a5871d0c7a065c0278605040a093c1e387fb167a1e421e3c63d05c21c7430281a30dda0f1c31e82e10c0a08141278b3d10610f1e3aa886f19b10c0672587f3098a1f8216dcf730d99089e027821f0ae2208210fc56b009f013c41941df876a164438281de837b168c2eb404f8126007400c80110036013c40183911a4a127c016864b037a106c21e835f0fbd06f600880191ade024c00e804f0722006c401802d044e0244047849f0caa015c04381bd1a4a192c27a8d1b059a1a940f2821f104e157c1e38ce91052206c66f84ff1949089e32a8234809f18cc6b78087009e023c3a68093003a0e240df80530036015411387490122015c34f42358c96301a027c74d0126007431983890c2e35bc0478019009e126420d8a37044e0402027c6330e9a024c00e8389009e089e30b828b059a345c162845f1d91013e048808f0e9a006c0f1804f010e35bc0de805300aa0f1c5768788843f021c048828300220064075808f00a6015c00d874b046a1ac4324810103c60c0416d83c70ed5013e008801901d618cc043874d011e35bc0de8093003a0e240488775043e1d2c358804f0506318a027c091011e0c0400d81e30032040400880eb0266115c1e3804e843f021c048827b043d013e02c805300aa31f46388c7318ae31bc6408c7b07ee02840a2803f0182013a10fc05300ae08c4113878f043e20123bac08f010e06f402b87411afe1d4c3ba819f0efd089e02b8053046201546388c73044e3cd462b46338c661d3616787348c67185c048808700a6015c00d86330c9a192c31782cd0d3f078c11b827b0f42346411346339ade0e0431980530126023c00c8087037e129430b8091003a004400d86db01d61a7c31786510b7e3c2c14c85ff0d6a155236ec8e50e811a7e352809100360b340f186330022023c04381bf00a6007436d84a508d6024c27b869f19d10f1e0fb83c68d4b0b343a68091010e0a0c5a786a48d3f1b7471387ff0f761dec40088430d3e1fc2319c617012602440478087003618cc09984f7059a0a0c0f18ce90dba201a10fc223043e36226b7c093003a20cc6d983891b820e426a2c5ab1d7d350e02c805700aa383c16c8de48e87014c02b87428f6304346ca46b18c360244043805300ae1ac416682830f6218ba6a0c28b1a81054e0a98d6e8293350c6ed81491af51dc6029805502c2023c04381bf09b214421e3c019002203ac0478087036e014c02a83c70122023c18087210eea1dcc3b8875305de36e40868d8a9a3307dc0ff81fd1c71345e048808f060d335e26682e50c7a06744c848e591ca1f2265ac7bd0406203a632c2030f7a0ed43db43c7878e34540a18b8d82923512113c05300ae08761138b8d18be08746324b8d843e088c65b47ab899a2e3216dc05300aa05843d5878105b61f02402c05300ae345c689821d1a311f7e7fd88268fa72d3c2eb47c5999607c465d47b18c9208d23b5c08f003204042b3856d0fa61ec43b587c50fbe0bbc0168c9101de2012631c05300ae08c44148567103e1e6410187c090531e7441482030f89089e6318cb5044e335a7fdc55b0abe2082339c5a70ce53fe62fa82969fef169c29e4ff38b4a1a9259dc4db06ca2cec3424fef923e13244974fed925213345724fe9846e3f9605a80769fc70bac26681a89fc3144c7efc64d0bad3f765578491113522c6241848b11613f6e241848b11693f5e2dc85549e8b3d142eb48a589162292713ce271171)) (q (ReplayFast.packedGroup 6 0x53621b83b50a4a1e32033c4d509b601942ba879d0b222f5425f846b00ce293424b8ad30c1a308c26a82e513d9019e032857517aa019c4448bd500ca15d403384d509b61e743028437097e192c326846b092e13c471388ad1156106438385051d7a0534428840d05d63684466885f04ea2eaa033c4d509b61e742c884bf0c961934235819b0f421eac217849716de18140d286e31846084403385e505f61a2456f442f88d6188c21784d5095e164432387990c1e182c4d48a5d0f52149c3d7c56b14ad1e6625f879913b51eae524849715991e860cd8591097e1834383879913d51e7653c8a81146a125c539889303361c1a3cdc4db0fde1dca2b0c5610a7a149c5484525902a1dca032c93b09aa14944a084db122224a41da89310f36242424b806512451e6e29285751281149626d891112520ed426a8931097e11ac25284991212149449147738c9a1dcc350c6a1053502866128edb0c05019e206878314e5019623b860d08323a9c272870305821132018c0310142051403380648f3318f41728c228f2f197c2a043c78b46195c758430f878e33540fe8e44844f089c18787970a02266a3cbce4303ee3302113c22703fa07c46698501199d1e5632c85a504ea17823c9cc2505351e4639b854086cf0d9c5a1478f8a4e30fa2f3c64b07d9178e2f385e309a219923c6c56b15d11e2e19a8bcc8f131344480478196921e042458491153d1e164588fdc8f07139437d478196922b445a4848515491dfe57b859515fd1dee3bd88b7113e11b4454477d831a3c623bdc77b1146225a3bdc48317051de62f9860105891dde13a83288eeb19142a1420d898a16441da820d10d51a564d586948ee70d641b5843b1c8d1dbe14780dd053508ae175859f00c6134c115430d8b1a0c323b5c35b1af11da61af84410bfa27a23b3c5a90a850b0e20a834d099e0b0a3b1c2e717b91d862b58af68ebf004c06e8c308ebb03a414d475b9fde13442668ab28eb319241f142dd8c76182416e42f38b560bca3aac259046d1d4e7b98b728e833c440f2472d8cae3f7a2a9c54d0aa6180a338c2e10ce11c9626a84428e3b315c0fe8d128e37005c5fa404180821e4c07c40cd819a3a72382c4070b7d0d061ff83408ddb22344868a7714d6282c7a989dc8dbb106c3fe46db944a27cc17789c68d6f270c51182ef13e1117622e84550c051ac64ab894305de253234fc46108ca3c4205fc863017e21f234ace23195204546d64669822a046c08e8d64814f029c7bb46618ac6263a1eec3dd0971190671b869481ff03fc319c62108d10ace1598d9c87a318cc6cf83d11a4118ce1eb83cd1a3d15be2028f510aa2008c1c8455d85d22f3c3d545118a2207dc0f88cb88a2338ec0fe8cc887eb06347a043eb933a267a1e3c1f103ee330a18ac227061f38040fb8ca0844f07f40f88ca2844b089c68c8225044e346465b42f783ca0b22178c2f11226122447f42f188fa11cc47e42db936627841778a16854b278c4db82ef1431089e0fd81fd03e2331a112c1f51965081e50382e905c223820dfc63d13b5018620d8be080ab132c68e404f882a11c4178400d844a018400681bf009e014c00c801100aa081c408856f0aba1f64406890b186a1d241af80ea840f01843a5800d037e081c0274225844a0034320804e844b06fc1128061001a013c3a582078ae2081a112c63b00c200340df804f00a60074008801b01ae089411387850e961b6c073871d0f3a13643fd82e30cc2206a113c571009d0896030800d009e0064008814101d61d2c11085710f3a20a434187ea8443169c1f54215882e0364178420780a601540b0878510521d02006c207101e013c0068011037e014c00d801d0db61364103881909be2dfc02a816101ce035c3588605042a1d2c3e187f90ed2089c3cd82e305490856103804f0ad6207a103c00d002206fc029801b003a1b6c26f84d90c8e192c5bf805502c2039c06b86b1009e081c11082f70e5a0b8c16d82250f9e1f2c3e682150fa10896171860517a2069410b8211061e0894101805900ae0ed43928e0f0ece067c40b430f8fc61d7c3f088690fc90bde103800d002206fc029801b003a1b6c26f86b1009e0c3c1fa805300aa058406b80e70022006c00e86db09b2137c11082e116fe1644112859100a601540b080d701ce004400d801d0db6137c11083b505c20044029801b003a1b6c26c8b7f00aa058407386050352080436a821705ee1d843fa819f1a860c5217bc0e701ae105c17882f70a22122c42b84831fa50c3e1e386b68443004400e837516fe016402b87b90eb21ef43db87c10916105c1a6859b0e360ed473f871f04420f2c3c542078f921d2c3d0800d002206fc029801b003a1b6c26f874b044e13645bf805502c2039c06b86b1009e18141718225040e1d7c3f082a50fc908963f986611011081e10182e3001a00440df80530036007436d84df0e96089c5bf86b1009e181410381bf076a014c00680110036007436d84df0e96089c02a8749061e147c29f421f9d5a3bec754400d837e1ac4112800d0d3e0f1c35b821f0efa1dcc3c087770f06080c17183b5170d0f1e0278669078d087e35b83f5043e202c3e08633103d1ade027856b0f311a7e112800d009e0fd434f81bf009e15ac02c805510161f043b3881f025606641da8de48c67080c341400d801a) (ReplayFast.packedGroup 6 0x2d9a52dcca71b56045470e4a5384f60892523c283044928f62d484f2947732140878c729463039c0a949f580e616ac11c42f581ce0bd46be49dd89aa2df24d5c4d50a25267e0fc8cd08d571354355499d85c60b9446b499b93362c142b68a5a933715942ad8a5492df096c40d496d8f2a24a2356c35f094a18b4324864b0d5919d631685f10a81054e26e8444829717c42f984a50ce905267ec82308287054c0a4814b028634ca4afc1d7049208a2494c9290ad62d6c2ba8a52925324a47cc8a609253159c5ad436f86e60dbc2d3890a9227405c4cb49119b521452480c26704da265240bc6070c122af2057c60d102d029605280af1a9d23fe2d2808491cb128426a84448f033aac221477b98b62e62391c7810ef50b7617282dc81ab17f406a45618e46158469683d71ba923862d581c091bf101c27c48d38a3a061c289416f87c216020b6c16d192e05bc64147b18f6233b242ac47110a923465188a6d06962a0a2e4c5c911d122ce2728a4691633b0c76648a3959612145804449812a02240c7818308923ae244bcf2f02c1223632b84d70bc20fa405a86c0910716a42a28f570ed921fe2fa85ff0aa91b061f48b4b07c519963328a890b3e2622332c59d0b3625b2290c59b0a4117461778429055913fe2e886c105590b7620b812b0c7a0b7433284ff029d21ee0088d288f1715ac499440188021e2a07fc4ef01fd21be63d81151ad521ae0898c6e90d30c1c12a8ba88fe31de412f87f08c83024471b86408b93172447c46418c423cc4320485f88361aca42bc2ef0671035606a8b5290632c8c1368a2c905b0a0c11845d185de0b4a2e4c2ef11b9171e2e38e1b0b9238ca2e3c5d10b8e387a414c8af0b1e22ca413c8b510f60674426482199da395c0fc81ef1d022dcc737481f91d6067c48142b5856a0c0a40dc5f50bf618047ad48198bfe17d42fd860103a23f6412e855481a3034409e48178c1e26da40ac4db07f5204630a89ce842b130c10a406589ba01923b8c2cf0ee11a9616786a48453164c114480f898a21aa053c16f014d20362508dea901703a460c422d845a304a404c4db1ab9201e0298bda897b168c25e480584ea3e42401c5a51e4520062d18bb6829b05740a647ff88363e8a3fec4051dce3e5c00147fb800e04d2093c473024d1fe62d28f0e8fef18245cd417f8c1205fa3fac5a512bd1fce0878f1288f711ec6f8429185222fa2243c333090d1d6626b87590a391fc62f98b708fdf135425186530a251fae07280df16a51fa632b8bae8c63195431847e784be07a23f2c56b15711f8e24c86868fc3186424c862c8fbf0bbc15747d981de375a3ebc1a71ede0b4a3e8cf2903c901b603680b88f9f0efc1d542af85120aba3e6c6090cc91f2e32d8c4e8e0b095c38247c985d23d3209cc5a50b65013e26880d90272013a3e1c6570f83135c28c47778cb21dda2d8cb1d164616c459047bf8c0e182451e47bd8a5e055a3ddcf450bc11ee643f88831476225c23e8a9e8f6f149c5f047ab81de0ac23d2c0ef1b9d1e8612f81ea8f3b0c0c7404631859e0a5c2fa86308f3710cc14d468788361a1c21e80390f330ccc1b8478d9e223992387c63d05121ca2385c19109ed1c1e23682c28e0729945268477148d1bee77c8f7088b7116c06545d58baa0892371c4071da517562ea85d30c9d1a6e2ff829305221a263b689e88cef19546e946118c22234c17088d08c230b9c17188de8c170bac172894a8bcb0ffc3c545698c121a6a1e7cd01079e33fa2b0c7231ba1157627583888a4b005400f80ea8823022c208450b803e008c534867306e510be07180dd16a50dde01c83ee816702cc03d434985de281a186c203061903260648ba285830a2c106c3771ac505f632f8766829f0b9433b814e829b02cc033c03500ed019626d8067029a05f41068065076a2bcc24c8acc80cb136c033817d041a019421a843709aa0b0457088331602125c5328409085e3b841058ea106921dcc589442f9dce2c04467819b1c590b060a684db00ce05f4106859100ca10dc26a84a509322b4c523840908d60b04167829c85832b4c455819b17aa06ec2ae8a18841b2a7424c8a7282fb019c032843709b61354235817d14f22a74540841909ca224c0cd8c53135a3bcc160870f0d2d05f626a814d00ce01940be820d076a142c580842f119d142e2528a4d111210be272819b0df508365cf8af282fb05342c8844700ca2f5421b84d5097e11ac1c9817d041a12bc2178ae50812066c62989b901de2b9428582cf143606ec2ae450b8532372c1478104885f10bc272856515f11416275838c885f106443587030e020b04386861115f210240cd850a841b11ac22388ad1c4e231420c886b17e218420bec447029a019421a84d50c9a05f445c84090f4a22b471388c1069208320bec46b0f4a05f42b68af682fb10240cd817d05f715b4574417d876a13943858ea6829b019c03284db09aa11ac57d8a9715de2c84252849914be232456d840903361394285870d0e0205f409589f480cf01945ea843709b6135425f860500ce2bec54b8aef105a23240cd814d0e1a27d47ba859b0ee62c320a6c46b1c9e1a5c52f849715b5019e032843509b61934033814d085e1834539849705f628d2217c46b1dfa136c5ea814d086e29e430287330f362a2c2c78f7513bd0bee2b485611515))))) (q (q (q (ReplayFast.packedGroup 6 0x3429f8c350c8a0dac1ac8bf90601220e0588527013a188c145853500c23dcc13e8efe8a6b149c30f853f186a3dcc32285a71bf62d1a13dc52706d60c0204ec0b1001a168404e8a4f0a6a09ec44188a5152622543b78a6c955f2dbc28c4a938cae168424d842301fa18cc53ec4ed178109ee05885a1114a027458280850cae2f1c7b987b304f529b64c6856315d62b0c5cb88c4931b158c49b47e5802629b234dc5450a7e2a4c2ff8c6e8883037c6be409d81621684527809d1ec214ac1af85fd001a3cb42e6844300ca110204ec00d01621684527854506c639f41ae8e79114a02744c687f4813b2f540588a4f114a3dcc04e8895001a16842a283631cfa0d7435e87e50c223004611409d8162293c4528f73001a16842a283631cfa0d745f88e7901fa26342d0853f0be2003434d809d012a025c71f823717491f9653e85630fc929f655784cf0ac629f21dbc56315f1027604e809903ca0c1c164409d801a0edc2ed809d16990ede73283b705912fc62d0800d0a8a39e43b64b4d8dca2d341644bd3832628da4c6c581016a2632557c563155d2e9604a8eb91ccd2a863108f3a8317062c1db45498c42106c2a44a6d801a151429f836b0cbd293e4528944942714ac2e6498f8a5222c24a2c575181922964be80b088e311c44528aa091031d5c1d547e58992132c53647bd89ca0ba47c146118c222fc417282eb12891e164c782e313e502c6058873b8ad6158c583470b8ec2124406546bd8ac61e122a5c56b0aea293a058cf73016110c62d18881111910ae77c832c819715ac46040b188fe2fa4065842b0a96187c145800d01d203845a98ee7075610c43018fc901620c4a2a5c61f0516003407480e116a60d441ad84330b9a2fcc30181e10c8a190c01385e08a93180c323843e8a03136c226c35b183510ae3118b468627009c77f43019d5634f217cc361075503ee2b58abe81db096c3de40cb97d20dfc065862318ca12ac07d80ed019631942a4828b0c3e1c2c16440ed97d20dfc065862318ca12ac07680fb83c215342b7828b17d2187c23f800d1f920dec17c8025018e0a6a076c47f18ca316c065862309561c8c07d85b90a9603b42748efd0e661bac1898c5118962f4c2808300862711fc63280cb0c461c8c00680fb0b722fa42a580ed079210ac2748c570c461c8c62d861f05163bf439886f50c06104c226837b095631a217ccc6f075503b65f4837b0516316c30f8edb0c063bf439886f501d903ee23f861f0516319462d80cb0c4612ac3918be9001a15542ed852f04ca2f5407d8fd505da09545d286e518ce03541d580d7085e0d1448a86051dfa1ccc39d86eb049e0be43f286bd062606a42c78a1281f714bc1458c711d7203ec6338b5298e3040c0618b4698df00e414d43018ebe27b45728ab506022bda634ced118fe389a076c0ed18ad319e14d80350fe931961c08be898c73adc0c8c56b1315032e5f48381019615bc631828b08fe032c2dc8be90702187c0e982c90322020c0814c6388fe2fa41c080cb0cae00342db85b90356013a065cbe908fe2c14326800d0c3e0e0432b81bd0bb6169475c8147019613e45ca4b7785160aec7fa8102809f013c62b475f8ad6288a027c56b009d032e14586f1016e2ddc0db82c901961d7c0814c5b8c1a315e2b58ad6989f17f42968c3f8b9a10fa618c00305723efa2e6c0e90b99304e2eb808d169d2fc6174861097d315d43d74be18ad62a2a5edc6570379217e3ff885e97a32edc7df8d3c976f3e8421f47bb8cae00342d187e90f762e6a42fc37110bd013e4608abf009e24ca180c2e10c7a130c1808b3e959f031409e47fd85963dfa23fc56b176d11de23b8acf08fe22d223bc49108ee229a2e7c7fd0aa91736070802488e311fc238889881db187c2098601059203b422840558b2e015211dc5cd0b9e08ea5e7c63916190bfe17f809a976f15c45884bb585d235c25d7c0c917c110862108d82975b01c41b84bab8f5e29925d4c1851e3e06e25cfc4d5173d2e8e24a885e973f12542894b9b8cae2e6626b851c970f2a0c33c86c3032624925b3c0e716da2d9a51cc65b1f551f2e0d987ca85bf137c16f46818d0223f426884c714710d265c189a317060d244e84b8393b60bbc4d44b7f9b9e33e40888e2896fb074409f4a4f8ac6293a517c41b1b0510a621487de920710c40708d7491f723ec26984cd145d23ee48184cb11f52dc60c1810696df023404b81b6965f05a401b8284879f137421f841f00950f361e78b2f079a0f5c634404b8096059a53cc4dd14f1208e177819f10460aba338c2030ce1251e70189488a1b14344e882e7128d21de2bd887696db039c5b64a55811e025452a4b6d8c0235425b4c52505352d860da809a96b702d403d451b85d2066418c424794c228cc123851b14952d2e1a688fa94ab025c0d5451b881a3a8a16fc0730a36059c1d682de910301d400b8ed68f1316742c789608d03130c3c442d38256085434082d28cff16ac440450d85c60b844a74247947e369c52a42239e0e1432025cf1d02d100be0178223038e012c33f82469693038c7364b058cae175a576c0c3020503360668102879f0f3c63345eb8bd62db255ec4150f992a7e2d484e6952f169c0344a838cb63d9253cc0e70c6e180421f46638b46198a535ca6b053529de075829a82ff10540bf4a6b8c02) (q (ReplayFast.packedGroup 6 0x2743118a15009d076e1688a9e809f076c02741b18f161d7c17481b083b702bc2d2809d0c460a8c7d78a9f03b6090416842a385461cea120c00d0482245a151c3811129076e32b8bc0837b0ea423440cb9a2a34d45c68ddc815f02bc15181bd0b4210ac44a82a3037a10c40658c0114ce2f54057809d0d7a076c2b18784886316840068f6106be1f942fe84410cbd10ae32b8b05010a2f04203892510e90ede2ff828d051e1a221b2c0e71aa50a8e15181bd0b4202bc188c657160a10145e042a3854622540de836508d60c42120c5c31da602541204365801a16847b08f2d14261da2151c2a3062302bc44a873b131a0edc266835d131a0c4417586608623300404e81db0ac60d92151c0af0d79090632c81b9085506f6057873a82a7008400b8a76819702bc44a835d0e7502be44a824101960e0426e80af0cae3e0425088d306fe13e2057c09d112a090406584dd0c460034057846b14fe039c0a9843f035e2db20a9c1530e220f3a0d5c36106a23092057c09d0196090426e889501ce354c0578f5f03561aec5ea8431184615ac5ef41ab819629fc44a40cb92fa032a0c8c9ad099e26ca07dca0f05de277a065c1910196090434580fb099e2f820c8c0cb0ec2132407d40cb92fa032c23888948197225412081bd128a032c0c886bb013a188c16883030bc63a2c24d8c5b0afd064632b800d0b462f6c3dd8311178e16dc24d8eb909f206aa065c1bd0482225449284e309b206cc6f18c5b128a18140c880fb0196315c3128415154203bc144844f0dee1bf415186eb0e5219bc4f382b10a662c340f881f504511a2e32b85a317b60c4475f85510ff5087e14b829d01c630920dec1bd12fa087a308ceb71b62255a0dec1bd12fa2f5435d8aa10c1e15fe611843183220b8c31241af8116022404681af06121bea10fca6d0ec106f60de8895173a318c0de8895173a2a843af876101f6120c10f41bd8b46090444a809d0cb206f418885b71d7e3efc7d8837b1db50906218857f112a1a2c7af8a7f0c221aac5de82408d1725f42bf878b09a203ea0d8c1b10f1510c644a857f097e00342188f5f1572184412084a104e60dfc34546118ad629ea218c57f0c4610c42b5897d0c223b9426989188c231344267890c8863196400681bd062216dc13c8ef9086224522bfc97d0afd087e3078bd518463ab4399821f0ec6163c4c945e3813a15ac35b457f8f1622542f1870b048215fc3084241801a128412080850bb60be407086450756153c46a843316a91846302875f0ec20644312861104ce335a385c5e30afe22543858bbd0d551c2e2bf82650c0a1d7c3b081910c4a335c308c59d0b262c322f1c5e30afe184444a8945036202142c580fb0fee0e0462b45e3813a15fc30882650c0a1d7c0c880fb0196122c06c819917422fbc2c985e2836302743af876101f60674241862503622962312c56b13e115fe3c5888d0c4a22544b9857f0e1612843558f81048202140d685db052a191418285388e1722543128ab90d762514550860f0e1515fe4b9809d0afd25ce44a862515721aec4a28aa10c1e25cc19086ab0e171c2c6114973801a0a5c14e828d06f61732312c625111b0bac0c846259542183c4468973019615ac06c862515d12c5e1468b68911b2514550888d11291a2e32c868b11a62d82446c60f184611c61c0856b08e115fe32c8329065e0a5c0c285f50bfe3f047eb83088863168c44681ad0afe10c43e14ab98cb2168c18881bd09b60d6c5bc82790b6e2f341f68ab1802e01d2550c09d14b1090632b8f8109aa234c1828240951b0d3450749758c7227224b9c97512e6164c55c4a7f9dce2de2536c48301f529662b589c2928b15ac5e74895912a2512528c00d0b4e356c6c34a15953e1e54168495d8132078a3c4c78912ba164c528485f870a217a44ac8950aea15c4531490f9e7a0c22452c4d1099e243a44ac97d17d1220e32b8310843f288c586898b13e2080c10f480b8cae12c2389cb530aa9187e5b785148b9f0d5c7fb453d8e2629b229ac5631581132e293833317ed0fde2b183f7162a1644547449188462a821fbc58d0b2e2a321b2c639162d09ee13d8ab1099629ba13dc4c914fd031e31c8b1e81633f6c55884911139027604e80b1018e14d413d888306be12841d5427b81620274063853507ee149c006827b0c8a0a2c368841d10160c040f08a15112909ee05885270c3e00347ae8f2d0a7a2fdc1b281e1114a09ea1fbc4d50162003431083f7083612543ff88831f521acc29383591a7a2fcc0018bd10572173a29ac09d14b20a2c05886230c3e2e5c32286d10a6a0e0461a829b066e3b425cbc90b01612856293861f0aaa0dfc50a4b5d921619343248c350a3a19b428c4b4d8b5208e2599c00d0a821e44549c5291425031e063809d14b129b60f28253046529662b885631635293e05b827e910715d43118b5d0ac62962063c0b10a4e220c063835f0a81031e31180b1013a220c1c084ab14da0034527836306a638dc293861f025a0dfc0638555142b187c79e8f97019a3f52063c0b11f5e187c05885271106293c1b1800d06a6078404e83810c4612ac5ce8bd514ce29b40968d3d004a031c209834512d23dec2b88def18463bf45998a1494db15c47574a4f986a02c2452c3c31861220e0588faf0162220c44a86230a6a02c244ac5270c3e) (ReplayFast.packedGroup 6 0x337a408c69d17551b8628b86e1065907ce40889d5197e07cc72948119cd6267c7204153852a00e40a98372901300e41b94777900a1ddc4b782968ebf0e243af8ee08fab212c41b8839106a20fc3ea88448a9f04bc5fa854f004e13aa126ccd11cea0e6473b4245848a093467047678042005c0754125809e04920b7c7670b5205bc2d9466f8cb614720b7cf43006e0f840b78fe50976022c33747ff811602540dc438390fe0e0c2df47fb89d63b742ae47f784c6243a16ec60905b91f9652488b314991eee01c829c8f172ea4194468f8d1e100c33d405f8596017a3c2c5b1061d1d862d68ae307c91d7e201868e843b232c4ca804504391bf63b083a5072e33ba23ec43906aa1bf223ac47d091e11d4454447d916e11f4568475b8596017c723473f96be298a344cf730d8514b625186308a4b17fc296852f0533173414c41259bea049439d84ad0d1229144838a3f110e036438486f3047a1d6c165873f134e03bc6b681210a4a36dc0f781f91b76145c6e3475b895a12cc4438a450a6a379c4d3473f820e30240d685148d1315cc39d84ad119624f456e8ac701b21c24379823d0d120b2c39f46898d12232a39fc9cb01de1cfa092c7b90f160b2c16787bb0f0a1d6c3f2875f119e04944a047858f7229144838a3f1496221c4d3819b0e1203645dc475f916e24bc3c2870901b21d7a3adc75b123e227c559819b113e2acc55289b1081e31223f2c8a915a2049449047bb8f72298457e88cb127a2b745638045033603645dd87088f171e2c53287bb0f1612a43dc8e93081e2c023e8cb01033625023ddcb230f1712a47654785916e03bc4dd476981323db23b1c82518810b4e17282d2860b1954182476199e20e7c74747158eba240a092c40f0336011406c8df70e2a04923afc6f3047a1cfe02281208e77195416783059ff218ba13bc4d50d66195c7c088d3060901de13b80770fe91cce02b80530e7d0b7e4338b3f01ae0b7a32ec0ad0cb91cc66af8c1b06d6391a394c08b02ad0d4e3a5886d052e0d4c1b18c248e2f0d5c612470b8e961dbc14d85ff051a1db43b346fd85460a62246c847091a20f237dc35f02f91af629380608d23066431f468b85ea16141ac821e827708dc09d82388d13011467944e78b42139a342c3591849037e07280df0cbd19ce2de85fb1bc109de2d2808b04ee19be40d823286f30de4612466b892a217a0c4c74b0b5214fc2ff866a8213041c0848f8f031119ae6238e7c8cc31a141108a93167518fe47a819f125905f63d1817d0ece17fc3ae45598ab22e9c5c48a1c8547180415146238a4e263a307c2e1104513fe17084fe8a97152c4cd460d8c1a2042285c01b0a1518162e786728917122c60e45eb8c8e3bd22e7c5290b9d178e3028816829f18f40a7456b84a61f42285c0150a15077e26281de8ac7195c7f0417d8e9605f22acc8f31092067c49545359f1e3d2408245338a660ba417088388a6720ec17288648917161472443f18b4a0fc223fcd8d1d990d96300829506c911de01c837488e3180c19b84331e95113620d83af0ffe03846c144418b0a30740d5863687ef23546c143679fda1304263893086cb2024151c28d0b9a0d9c61240b1887a111420e85cc809f225402780b105460fdc22685a90a7e15142ff834506be0a6c06b8571088214d42f1860f09160d92226c2a31f5e0fde2b8804f016227dc1718996818b06cc26c857d018a05921b2c63f0cd50b7e1a282de8547013c23f40c789ba0d92058c571009e225404e8533018e15641c084710161031e30780b18a660a8c05884dd009e225407380c7089a1c5a063c895009e0a8c05883f70a6613740738d5308ee19843378639184613040634533854602c444a84d386be30721fbc0b10546225404e862304f712843e58b668163013c0588691009e188c58c889504f60e0437e427b809e1af424584d31d5a1cc437a860f082a03bc22840c78ad62b9a058c04f112a14cc5ce8563016209ec02783f7018e308c0278895013a0e042384563813a225429986230f1e1a2c6f082a303662d74299c04f0a6a14cc31c804f0882178c307848b112a0fdc61184cf06ba158c54742a38df60a8c44a857f86be2cca299c04f0ac62c52151c6fb07ee013c44a809d1bda15fc426891d127214cc2458639173a0a8c611457f813a013c6f686fb07ee1c2c2bf853509a2122c06c8f850bd63bf22bfc6fb07ee013c44a8b9d0d120e042bf4689809e0a8c04e8ded0d111c2e37d83f7009e2254463889d0bc618e426887f70702229a1fbc04f112a1c2c1ae83f68e172e747d789688bd717ac39946fd8ad62b5237dc04f0ad62c4235ec56b11791a462b58aba8d1700343124689818e308a337c56b15e91986027856b161118961bd8c248a6715c429945e38ac6230a2bfc8551546122c4534559813a27042ac89c48547229415145338ac624d2220c09d0881134e04e856b138111c6306860f136911062b189c4854729bc269891c809f02bc02782a28863125c348442b86be30ca027c895015e013c3ca809d0c4600346f0828d06f609062e68b46836318042fa85df10fd013e05782a3009e02bc3ca80af112a0274311800d1bc20a343fa837b00e23092027c04f015e09dc47f8795048206c2151c79504821cea027c0af0f2a013c120c09d0c46076a027c895009e0dfc39d404f815e))) (q (q (ReplayFast.packedGroup 6 0x7a41124285945e191c343414d852a017c16782cb00621924321864b0cb20534258841b0f4603a46c1822503ce073c22e414d829a30b47aa854502e304940b8414d88361e8c074843d1b0602f432f853e817b0f0420540a7859e02f405384b0817b0b3c16580a7017330b458b80a9836a07ca053c0e90f4600c420d832d052a017c77f8d83013f089412f8f9280df3dcc18440318062029c167809f017202f425480a900dd036e0c98a5480df0b3c33c8a8304aa0ecc7b9821f00463c1433f8fa500de09fa05ec58508fa0bd205cc0a7059e0a747b9803101c6029c05c82cf0cf22a0c0d982970bf61a641428fa50e9102e601880a7059e027c47184a8814f027c01880a7095e06cc26c8a830cf212b40738f7f1f4a058a053c031013e12b407384dd00be1cc4053409f8c6200c404f84df01720a7406e80a70a12181205cc0310172027c02f80a70b4e356a053c0a91251027e05c8de9006202e40538a791ee629a405e829b0bea132c199809e817b29e407183c4814f29e41b6402b86160f5c6858dd71cbe368c01580bd01b60a8435480a703f238bc1908e88817302e40188a3108f6049404ec09d14c902e60a68031146211ec05483350f9621b429a8049043e173c092804f0172221a19ac14d0062017c123c5410f2214ac2948b48817329144d380b90fb107be4428571110d05c63d78246829b00c4518847b1756049640d8397073e342a05cca611466103452540a98062196405480b9024a0b3c0a685a10d16141c62285ef0d31053605480310172049416787bb0e6a0534254836d06e62a0c33c8d2f00460cd40138f730f41053616788e2824b00c425684af01ce15f405680370f32039c2c283550eb611f205cc6310171034e26e84df06d902e601880b914f200c405680a90cb211ec1b6812d07f502e6054803109ba137c056836c815302a405c803101a60b3c17a84a903660ecc33c8f73172a064c3b48d8481a700c460e84ac815300c405c8631015a196460e847b025a2cc45d580a9053618042fa8b7d08f6205a054c0310cb218c460e847b017202b40968b310c9e2eac071847b025e168c05485db050a034a054c0a9102d02e601884dd09b212a401880b90c6202b205cc03109ba13643dc86470c9a196431880b9052e0a743ca828d17561b2c0b88816817318c401884dd09b21ee42a5878b01720a6c41c828d1e4a201440b40b98c9a196414a85e10bae15bc2a740318062053402f82cf0596049405c84d5097a10e414d8731051a152c19981ee897b1a3c32c812501721354018814d00be0b2c53587950a3a234c41283210cce01f4408840b83ce089205cc125029a00c4347805f059e12bc137812d102211d405c843f065f0ccc2e641b58dc21ffc0f140b98d1e00c432c864d0666208a018c14d059e0494018846b04de1354359841d04de11ac1974031824a053402f868f08160b3c0188baa80fb176c2db85b9013606d405c40318d1e1e540a6868f103a04941678031095e04bc25e8c1b01d201f402f840b059e034e057856d0ebd00c60a68125103a306c14a80e90d1e196416587a3020a0b3c096843d102a2cc420e807d07860cbc3c585f3025a157404b84031dc2206c069839f00612076092814d00be1a3c2058659059e193432384d5095e20dc4118839083a207414a85389073193432c85d68f1713c425787e51cc207f4687440b8f16102a412cf01066a2fcc76b87e89023196440a801500460f043ad843b00b91e2e2d08bd8897b04bc25e440b8b42150c2ff852908151dde0278a648d1f053416789290f160a343bb8125029a008c00a875b087237a421982cf08761a3c137812d0aa60e2404680991eae09fc112432f8cb60cba3c5c14d059e1e2c49441ef8bfe17d45fb814392ba160a065c14303de032a3c5c125029a1ddc02f836b06b217343ad4777829a0b3c092805f0f4624a43bac79101d21e5a3afca89117e01141e647038dc2089223ac601083a102e2e6829a87af209445a840b111505367b98297029a17ec2fa86010653196c19485108707017437e43299f6e3eec194432f8ebe1472193cbf50bb50a6629387750da105b63c5832e829b049414b828d053a03a40a68f7300920a6419988390c62049413782970c0210f432685ff0a862042018cc9f192a34246368d031a1e0f5c0b68caf096e0304018426f88ea1c0a0a6cf73052e0a340a681e70a21053614e8297051a17ec3bb8f73064e196c759881904de0cbc0a6823084df17fc2fa826f0a2e0e0c5fb4327824a0a740748297064e19342d485ab1072180421e887b11a920e639d84ae864f0a5c14685f50bf618047a18839046625bc7ad87ff064d20e614b828d053a03a402982990eee3dcc1378517070520de318854a8533309414c48258812103c44846fd8dfa2eaa23acc0b08e90f5e6818c6d07ae342a1cac395199e0e74739439587460e5466647f99f1608922a7c54f0cf904960928f73162e1cec3fc8805104a08940928b170ff2201419084e7106d209609f847b095a145c0f381e312fa1ffc5d58883016635542b680af13112016402825d122d1fe60928b170e7611ec25687f9027e20e441248378e7620dc0924839824a16844be8de90a8920de58b813f08f612b4412c8171755208e5fa85d690373a8c1d28d02902f15b405789ef1616262445f8203008a) (ReplayFast.packedGroup 6 0xbc057c2f5086e0e0a017c8590d2a11a46c188891dbe0ccc057869d01c600bc1e640e390c2077444740af872a0932021cf730cb200ac0b6402f873a0e8c747402b80560b2c7738003063600a401787f71f0d00be18d9006805700ac02f80431b0e0d5c1b48c250536017c021802b005e0374302403b807602a6258816e80870b3c015802f09be198c494402b805e017c01880a906420c8c021802b09163bac07184d90a3a2494229845909de02bc75d40e3805e010c24582cf096200c4167805f005e010c05480ad0056038c1908f031dd60a6c46a80371e7e225c78c818d10b1038e06e80e701c60a547ce8f4b084202f60b88df2805700c402f802f0152010c190802b0f96249426c845308b213bc0a980af81ba038c14a865f0c0500ae16582cf00be00bc0548321008602b40578c1d185a12c40a086a10c9a058c2bd8c7f005607ba021c0a9064200bc02180d306da12e40738b2e808700c401780a9017a0c8419184d90086147205ec031005e00ec1678144815300bc05e80a90366136432d8a3901b604fc0a9c15302c504fe01885e909b206cc0718295097619bc22c8924815300c4167802f0152122c25882cb00be02f461681af0536235401b80ad169a29a409f8d5512c6013c2b98994835f122c5348eeb01c60a5432f8baf03ce07ca0a9c6df053502f60548791005e02a402f80af81ba038c3cb40a9805e017c05480af06da039c14d8225029201c446a40af815e00bc05480d306da300c01880e70836017c2d6829b09e60c941128169056e00dc1fb40af805e02a4069836d1806039c02f82cb0cb22cc462180af1e3a0cb2057c31d02d206bc38840a9805e0b3c1658031050a00ec25881b309b2196c51c851908a611647dd82248087196c0d984d9015100ee20d8b26805f010c18d83e700860b3c1658031017a00ec128802f1de2169c54b84b1036900be01780bd0076017c16780af078e24a2057cf9d09620d9414d402f859e25b40218321064602f401d8b9900be00c40a9803b00be0a6c01882cb11aa00dc1678bab051a02f4596804306360c84616802f10b215ec057402f817a00c459682cf185a00ec02f829b059618042fa88d5006e0ccc02181d51756100c761887f04ae16fc14d828d06360c8416783f5005d09461ef83dc82a70a5401c81530f4620541aa8a2f04a10a862dd830e807702f46c380bd00860c8c167803b1d6616ac1fc81458962051201dc285017a010c1918321059e00c401d8b3709ae02a201dc03100860c8c18d8285017a0c8402f82cf052a2f9c1f2845508be115c35383fd08ba00ec3e0847e832b0a6c2ff8fac817b0a8405e82f5032a010c191832100be0b3c16582b3029a2c5c25886e116ba0c262dd804f0f090bd621c8f54856731ac02e85ff0a5210d47a5829a854306544178195008615046198c350a520946602838a832b0b3c0ca892883ab094c2ef4195817a00c422f8457032a0b3c2a5419580860c6c190805f00620e1c77c8195159e034414d403b8f460a84074803a817b0acc05e804306460c8402f82cf059600c40da864d0a7616842d4851d0eae075414d814d051e30b409e86d9009e241c2b9893c83ab0a547aa86bd06b22dcc2e681d504a209fc046838a836b14fc48581b4856702f4165803102ab150461a81b4817b010c18d83230642017c16782cb00620acc14d828d17561b840a2836d11aa0ebc01b80d1017a02be494802f84ea055401780af16ad02f605280bc8567017c142836d07820cba142c2cf028b05bc5d540cb89de13b477c40a581962c92017cc9f19f2342c6368cdf197e32bc0528145005d02f605e848f092624ba10ece9b07323a5a0b8c3c502df04941d3839b0742340205ec48d109d027e1b6817080fb0f441598d9a8087010c03e809f1dfe2a5a04fc07d008600c4167809f05360ebc58b85fb0bfe17d40b78c6b0f221d5c09f804f14ca15cc10e409f80fa010c1658031013e125458b8f55186a102a04fc29500fa010c32d805f059600c404f80a30c46150429f8f550c8a26ac1ac844d1d85027e018804300fa0a5432d805f065a3f9c31185410a7e3d54322841b089a027a03ec2cf00fa24a2054c4570a3101f6021888301522c5c021805f0596201405e81ad0166176c03e87f8817b196c38140a98086196c0188b9f092a2e8c2f280a9078e2e6c18e80028153010c0188ba3059619ac05e404380be0b3c0188043015219842588b170b4e361c1ab8369184a009414d80c30c4614fa0dac5ff0a52188c4a3829a81530b3c14280a8817300841b940a9859e0b2c05484b1017102a602182cf12523bfc40a40a78c9a1782021c2cf014e017c02184b1029a0a14054414d8ee61cc2054c0a705360b2c14681b50449010e053829b051a0b3c1658043185a053419280a8829b0b2c16780a70536010c616814d051a0bd42ff832d0c9214fa17acc2d01520a1632c8928829b17d42fd86011f7207ca021c2cb0062029c14d85f5051e180421f864b029a0cb40218859030e28da0a6c5f50c023ccc5e98858814f017c16782cb00620a540a680a7063a1ffc7708285096203a43d1822503c607a40118edb145d0a8630e838516a60282142c14d05960b3c05c814d014e3b843ff831d052a017c018841b0f4603a4142865f1dda3e9c6c18f9304490a1607487a300620a5402f82cb050a)) (q (ReplayFast.packedGroup 6 0x19342434203852a14120b4c169028f37a40b740db82d200ac168847d08de036c697836d028e12a40b7414788fa036c01585bd071e19f422540db89720b4c0b4802b05a211f42378203095200ac0dd865105360a3c08282f101b6168c0a34203897200ac168847d0ca200ac25e86cf040512f63268146817b0bc405e40db89521ee41b6830301b512e623e85a500560b44328824c89271b3c30f838e85a71d9c1c64181934621cc4e889fd11d60b4c500410f970a21bc08d810f192105a62378a570ab629720b3c1690302059a23ec46f08f9123e7158095091d11f6249802b0b761cfc1878b730fce11f2246c7b909521232258c25916e608c224ac6531d6502e600980b8892715cc2b2856d160512462478224890739c40fb8cfa824b0c0c27881bb0fca0d242418e5b024a3a62247c0b70505036e05f80da891b0c0c1a48e5903fa33e2241ce0903fa32c2052c303014a17243ea80450f8911fe1ce829b0a7e17d45ff446f9bd211ba23ec3491d0e39740fc8cfc88df00ac168846f0c5215142a08c330b5217f413e8f69044911be237847b8c921512237c02b0cea0b42178cc7f08de19a41788199147511de40f819b0332280a22cc2931ded054e0a9882a88a7137c3314147871e19f40a340ab8b7602aa224c58704710c1e3f883068303060471544218c4210820efc4e503bd0c7631d831c886b156c58e442185263cda205c41702390ff654e834d15950fee0e8815487f3025404b85c2860f0c1c3bc43f58cb2168c1ad8b34838301cc2d5865b1d6606cc2f581c0874f0e9c61343ed8bfa1c921a0c4d706b62774250873911ca14741a0866707c90f7e51082e9126109de250827687bb07ec0ff8cba806b00d409d43d7802a1e4a1e8c0210921063e0c783d08297052c356405b9dce3cac001840311da190c323819300b50f465bb8f88878314bc627427584ea23fa059c0b3078201ea1acc7e7044900d601a8358879b026478b43c583c20b2206fc5fd01be35f2072c4dd00260394025431b80060c6c7df43c18cb6135428c851d092a36a21d8c1dd15850e9e2418d6086b30d640aa43a392f20b8c4f0439d8bfe14a42958e7a828f051c2ee439b90a20faa1ccc27d04490e5600186e51dfd0e0e1ae802a86d7018c693436983ee39aa1b2c4550aa5015e02987f500ad0d66394806680af015c0298087012220b21abcecf0b0e2e621aac5a101090cde19b832a86532404514890106510d3e1a88792868709ec0154335866a29bc2cf8976866b16642cb8964865f2ec454a432b88ee0a6a194c26912a90c963c7862481ab17fc06a43239f6a079a18fc2ef0f910c760ce87bc85cb04ac27f40c9819223dc17289d6829f131c0a742f588061f3a064c2e905c2239a061c0250192030c234410d8eca3604653810d1b5501d61f6803500ea0f8c046834285d704446b34171806a03aa02ec19310d100ee01d805c828305044aa814102e10ace2d1835b1ef90a8e170811d899e2f5a08ac073069e2382089c115023a044c6484115995604546d74285983210fa03ec07d079a04342b0427386a217320f5c09903d509466cb8cf5022e38920d7cae1119e03bc4e7416d835e05b2126c67d0bad087647e8b4b1209080e557838e807700ec2ca885a83df0dac34241b986d21c5a05ec303017906d62758edd148506be17182e713ad05b64a582e112a904fe09f816d161d05ce4f68a2105de26f20b8c2e911ad05b62ca859b153105567f4823282a71e7c10187c6828b181c304889882830bac17388f6827f165c2ca8a88824b14dc2ac40e3876a2f2a06dc21d19f102f605f84f11c4e3a7a057c2e30f9902a645188ce80df01bc2cc85970b2a259a037c06f130e167c543406f8b3616744b5405d80762172021cb0115e61394570403b8b32167445e403189ca29ca017cf5b046100ae7b9802f006200ac33c865b01b62a0c3448678806300bc0158043006221b43a5806e806300c402e802f006202a4008801d0b0a2eac1b9803a81532eac017802b006200ec037c333043d010e017802b006201bc021874f0159010e0218049005e00ac037821f0042181400b802f00561a2c01884b1070a02f204fc7b11b9101be015802f052e17d402488e30a0e2eac61684b1015e0492017c02b1f7e3dcc01582970bea1804194802b1f7e010c7b9802e80b3267430588e6805f00bc037809f0022014c02c804907ca1d2c1d8409f80de00bc0158297015e361c0a2406f805e00ac01884db0cc601bc04f86a709b601bc14e82970cc203a405783e307ca19242d587611f3d027e1c2809e80df01bc024409f8a4a0a8c030406f8b5623c2017cf73005d0176015874e805f00bc021c02b0e9e00c2017c02f00563edc288402f80560a740188043005e12c46168f5502aa027a021c02b053a00ac02e80430091017602e828d01c200ac2e683330eea1bf202ec02b052d010e02b8087011e08cc0dc8c3c805f00ac259802f005600c439a865902e60a5c14780430716005c39340438ed23b8433b402f9ee600bc32c84e100ba2eac1b680a8805f010c1398659005600bc04b8ee100de0caa017c02b005e0a72057c7bb11a900be021802b04ea09cc13c8049013611240188659005e0cac37380af10b20a5a017c0e101d2010c015827504e609e4024809b08923edc018841b16b6196418f81930416) (ReplayFast.packedGroup 6 0x1e9c2d083dd094e126c58282cb05e22d6c1e58f8f077a316446783150222317c0f88c6087972d6c38e83bd928226640318a9c87630ec41de88df12fa0fe21dec6570b4225f453e43b18b422c12121c0090f86090c6d98d7307960ef2121c24306ba02b2121c0090f86135c2d0865712fa193c35785f90bee17ec12882430bca0ec21eec657014e175a004c00918d6195c2d086a31b66129c2f8862f079734ac008400986aa139c19080b70b422d1c72681b7177a061c1e5825100110f2e2d087e91cf200d21d8c5a307d21b0405ac0b51cc50e765168b01033a25021b1c61b19150b7e20b82de86230c8c288423586fa08d4619897d18d60d74027808310662a74590859108562b2c2d083111a7630ec2ff834517821964516829b073a035c4a080a905d215a211ac38104690c26112878d054108d611a8083078908d611a85bb054108d611a827d180a17043a9830e85430a840ff81fb19850a8667581fd1ca908d604185a91eae3eb4293853d0611038e2d882a0812b0ec44d94083812a00b4324849f01c600b43248463046a3c5401686190c86180c041852b0e421db423d4235893e323a071cecd0a7d02561c0837d005a192432a8d251b661514794835d06c608d477184f50b02038c04a81e5044908d601686490caa08d473e8441079600b432a82350c863494199837516921184232869f03a219fc1cc43cb805a1954325866d08ca11842338df9031a28da1e2c04f0b610ef62d08b510ca2101c38c8bc0874f03bc46c42f19e5230da169c39d18d50ad6328871882ef1554202817684eb061c71542618c2e18b2072c0e5104d09462fb8fac849b30547e342438a8619143014207809e3b02053c6570a26090c053820702663c240158a0709b224244d48a4914ba0b944ed4207814e090c3bb40a78cae144c26c864d13561fa428a824d014e095c37c8207075610141998ed505a20a2c19583631c7e0552053c657014e144a126c6570a2619342f0865713561fa45b282070756109c19987bb153e0dd2121c65713561fa4121839312fa0ef4619424387260db40b742078a2a06b413a8321080a3be425980488407224c466840d1171077e20c81de83eb3b9c00181d580560c0a0c0c2cd002105a630b8d2b0ca2004431741438c0217cc1e241258c92242a054c3a70151046608c81ff03ee39a208ccce503ea332a082c6490bcd039631f819b0d22287a071c64904fa00dc121823681b718245e440bd8b4e2e3a052c3030005027e181809e811712843b54037812a00da03dcc7f0cd201ec3f98119190901ee334886b18e501de23c8473156901960898b7e806f0224141401180560044181812f0005004601582d101b600440328771006e122c0a1847e806f004401582d100ca1dc403b8637183a1e8c1468333004a00dc0724077802200ac16880db0c2e0a6c30085ff00ee0ccc5fb807b071101de052806500560b4406d8011053601dc254828d056a022c05e80d10ada1ada05ec21d0a2e3fc443f40a580ca00ac16880db00220a6c03b82b5014a00ac1a4829b0c02185c05e81d501a30f7467281fd1ca102f643f8225080a3fc2052c4a901170a6c3008617011607542ef82610bb5022e26c829b0baa21fa03bc2d10c2e18b4329824c80cb01dc01582d1017a004406d8617053618042ff80650666160c5fb807b8132177a032c065183501de01582d101b6004405e8143095218ac0c0801104060a3c05e80db00560b440688105051a050c0b4862b0c2e081c03b80a5005604bc254846b00f6135c097851907ca100c6d48ab1071101ee13e822503c6022c03d80e300fa15b437640a580560b4405e84a9092a036c30b80110c56050c0b4820300ee081c14680a510320494112823103c6022c04c82d2824b145c28c870510fd0296326881902aa08cc00b812480ef081c14784a901a2041414685ff1e4e01dc254812f005602941288b9481c70c0c05f86c9107e2114424883b1082212c071883484a3100c27c80951d720942052c02b078e193439685e10aa22d6c052420789520a3401584110a1e06c40f184910c9e00ac20881e30ba608920a1c6170f22132c285814282d302f4254802b05a218ac008816903030db4336858309ae2aba0b4c02b069211ac25481810d020c0c3df8207037e0bc40b484950f120f74762416982d222240cc83279c0a07f465542f1832e143c2f6833880ef0f1c1468b3100ee1c6c39640bd802200ac16880db0c2e18b43258653053606ec300828f087e04143dc80bc85a72ecc1c4420380220a6a075cc090a25004601582d101b60a540758010824b0b4c19340eb8c2e03ac07381250c060cf476841258bfa10bc04885de81d700ac075842f04060892075c603067a2fda008c0db00560b44092801b0022006404880eb03c60bc421b86a504490bc600d809103c6021c0998a46824b0a5401582d101b6185c092862b0e2a1d9c17883270ece2c5c1c4809904a10c9e015821d07110bc63b3832705a700ac1c48bf50132304a128c1e30449049614a802b05a2036c30b862d0c92192c329890b04a20f04301843302de0492128c0db00560b4430b862d0c92242c329829506ee09360b7848c843b026425a40db8056036c18183e6840702440438e3d07960a0a0b4c83d043a094206dc02b05a205a431480db08fa1944101838d049a)))) (q (q (q (ReplayFast.packedGroup 6 0x151c14f813507ce3b6c00380f7057600a4078823f03163f0c0208f870386072413185bf1e4a00120c5c18b1f0d07165658b0112820b744fc41bd94462a3450b4167824a1c620adc9850e0d054e7ab85a11c7e097413885d880a3013c5798d4102b626e40a98a1b009e2bcc028816715d1056e4dc8aeb115a054c50d804f15e6056c52489eb05de0b8415682a90dae2b145788d25159a183c2ad8ae500122ba20adc15b0aea2bca0adc393005606f417d80519f5e25fc0ad8050837b15945754167837a059c2b68a4882cf059c0e281330ab62baa0e2c1671a5626e46928acd094e2b94456860f13d506f60278af282cf159c57840f38b3206747f180f280a3286c10d827d15e20144572859905ce099c456819f14ea1b540b381bd06ce06ec5e18bc5177d06f616689b900a22b940cf8599037a2ab469d860908ce27aa0dec47b14f1059e6088c0f1c2606a40dd88e31a7501460b380510ae629220b3c2e704ce0b344dc83f915d617444f5415b94360ad409983f908f622b45ea8aef15ca34ec55685931979054e14f804f15e60b3c3a68310829b07fc1b441499f1e127c168413b83ba218a07fc6fb09a603fc110879f0f0e204c3f681530d0503fe0a6835f01c21dd207cc5a516560bcc20085d681e71b5459e40e38c120f52060c58d187102ee1fc82b48113181c5c54067851a0a6a02bc4070c61013617e82fe8067039c01e802b009a003c02784dd1a720b441d783031d8230ac02b80330b5601cc0b3823880af137469c83af007a197451e4033801e137469c82d108360ebc01e803302ce05240f6404d88360ccc6be403f9ce60e7c667403d809a0d841a8800f007e391c007803f009a0d4401e85cc807f021c04887450ea21b345a7403d818e125c1f9800f0836006c02b803f00ce02244a4803d05a218646d98a36807b0e043d9804d06be125c318803c807f006c02b800f0702031c01f849707e6106c02780bb0c3218b4324837c817712c4168880301c5015e0748379052d013624b83aa807f125c00783f30c8e2dd45f98003060618c43b48f1b07023b4c01ec9171631003e00780c7001e00fc7b9849707e60a2c20d804d087a2edc1a884b301821eb405d803d0a5e015a060c6210c8a00d40aa8bf3041e000c0e982bb037902ee6a083f304a20a2c310841b0f5a0e542d28b18809b003c01f83f30c42106c326864706f900fe24b83f304a20a2c310841b1aa60cac21885491b4a1934323836101fe1d44517839480672eb46be400f85160a6c145800f0c8a1eb42d5864d04a23504310841b09d62f9421e845f0eba00cc16480e10056345c160854a806713ac78885530a61003e145875d00661d442e683e90c420a2c00787ad0066096c20d852f03a222c43538237046610dc1f18c1d1fc900ce145800f0c4213aa013c85103760c52007c3e904b609446a0829f088e03cc09480f1006600fc0138023066204ec0ad804d1f8603e4060868d001e07140e380bb01ed009e7df864306ae0dc476b800305721b8c01385dd12510dc67df86210dba3b9c0018f870572009c014435781e23efc14f84470a8e3b9c00182b91f1a03dc0138fc3038a00a411f804084b71d44128828b083610e4319833309c6100c7618371007a190c02d8edb0aee08cc12d88ed03260d5a01ec41b0f5a08343f5803c87d31d441288d410516106c07e83e900720f44106854a87a33b9c1e843e988360fa4323845f08790fa660e862108360df422f86c486fb0df401a43d19f7e3ccc001425185160a6c14582510f5a16a43a88a92872b14c41bec01507f50cae1a884308527314c5a340ff9bfa00f67b9803d07a20fa421180ff0032007c1be8381052600842e682350656108476c8394884336cc0108edb078e2c621f4c3e91ee621421f4c03d0c42108c1c08f73046a06ec023845887a30ea401e43959f9a089201ec021007a038440440c38ab2159c072403d8026108c07e82930042188401e864108423efc3db8740807b004c21182930042006400f8621007a030c1e886d100b63bfa01ec0190042007c2e68eeb1ee60b347ce8ee7007a09441ca403d89ae00242d384230526008400986210f6e0fa41c58099011a08747ad803c89171834570430f861e156c2af88bc861f22ec2b388c285430c3c5b982a0890f31dc0f88c7483d307a404c8f6683d70e341c7802303d511fe2fc8fa70d650f761668dbf07b90e9e421819b074d0ec6531826919590b8e171863d076111f63a68fb288f71264252818088df09b4133898088cf18f4170885687730ba41dc851a88970b844f2442f859a172c24c801087b70b341ed849d00210f9e7a783e68857128453543558ca60d521a1c7fd0685029e0538562884f130c74843d780360f5a18fc63d063d0b7626182dc880f129c01543f9859a37041eecdb300210f2e0bc801111c50ef669c83b78c961f8216fc6eb0e020b7a1d8c599040104161ad83f309420d040828bed0cce24420b8c5ab13ea05c411c40a18e9a0c0c05043558caa05ca178c7630d2d0a4664c8c4084870a442e6405f81b206644b8400980be0ec412180090b421a6c26a8b9480bf003402f83b7052d017e1d88657001216841ee84a70f4e0d5402f87951f5e013c2b58a2d062a25040cc88ce80bf16841aa8b0500be25f443a405f80be0edc7f5804f0012090c1d883550cae) (ReplayFast.packedGroup 6 0x181c10c82e280eb0c0c03a408b809e010a03ac2d1040e3a32029c63b03521c345808f0d1281005e7048ddb096e381a005c01709b6002a012cce11c2204446e14017802e00941598b79179a0234280844117d9009601285a704420d6c26d80bd1676037c03a40259dce005c6a0835b09b60f8c04e864501f2014c0458f7304fa11040dd8007004a03f2029c35b00a6090c5a140fd80a611d207ccd411631005e53f835b09b6005c77383e2802f005c010802307e60dec07c85f5052e0afc7b9839881f3191414581b481ef0d6c25283aa8117203404540f583060582019c033095d01066e0804081e7001400840f186960072005c35b1dce002a045c105011503b607f80048173190c07c409f919e007400280451d820c0c676401d813e24240158a0701e61ddc07682b514c603c452b801d0ca602e47df864f097e22240df801a81e71ddc0c087771b66007204fc0050056007405c87770d320d24181807e803b00140158a07149a26a40798a570c0e007452f88890b1e067c23389da803b007418584bf1a762e0c04f40f381da03c605c890a803b293418580ed0eee06fc484819d003a295c0308faf08fa298c4b183b101e606ec5e1401d833a007426681bf011203c4531408993ca093c04440f1833a1ddc30b80b90ca204cc15a846b085e22245428a41042a014204fc77702f2039c44481810212027a076ca5d0eee157c531806101d90076174801c81db156c52b40cf8c5a18d430c8180817302e43bb86450c9a3fcc531802b019e09b450340cf817216a401580050692295c30385ab0b16007451a89db1f8e033626280508173258c06680b914ae00ac1d8827d03ae00141a483031ca102e60668a5701721ddc2ad8a5d1b6605a205cc0cf0c9a19143bb8c4d019a00ac52b86070a1a162c0df8d2b06920c0c07881a501da082407a80b901ee099c4ac896103f62daa07bc94f13f61cac50240f58eee34ac3268645189a00ac3f183cb1112060423b81bb1c4103c63bb8d2b11f60f2c69d40ed819a295c303802b0a1a162c0df8ec5040a253c502895f13a1033e0668a570ace298a066c02b0a1a1934322877717fa169c13e83b1019a00140158a630b161ddc0df834906063a0460a8e830302033c76289fb081a280a067c77711f605e469d40cd8c9a1ddc3228bfd14c600ac13e83b1000a0d2418180410b762d7c74340b992b6099c50b409d86b60f92030c73b12fa0274030887516a102d63ee80f4813b168432885e080c316a429f86510b52149c0a9809d0e960b4c2a280610e8d027632881530bee16a42a28b3107c21d1a030c0b50b0101063298db303021c6201fc91304d209b44ab402583c20faa00ec02b140d006e2ca860704da0ee2002cd41000a027200cc1d71625001e027839c800b010400d800706660a2c0158019000a345c6378024800b001c199802b05162d8c00d8041003a02e41c5800505920b142a682cd00c20ccc1c5802b1f8a0dba00ec019066600145b1828b005600743fd4019866600145b1828b00560064009803f0cf637a41e682c90a9a0c041b7403f86662d8c145802b007e02e604c83cd070e0bda01fc333000a30bc01f838a800b2d8c145802b1f7e0f9c16483cd07160e2422380048083001c1998b63051600ac02080b901fa033c33d812f0c060f3400140b98172118c1e887a88083001c0208de9017200fe293803e8083117c003801b01fa0104199838b0a4e0a2c2fe85f70aa600ac0668363001e090471e8224819b0d8c0158809168d0106199802b003a3b7200dc00706662d8c145802b002a006c00f80410bee14bc0e7865f071a0e2c1f78099011a003c5294041803e0ccc5b1828b008202e423183d10c0502e633d809702050106145802b008202e425982cd095a117477383e7062502e6199843907ad010600d8333051600ac020850b0172137478180e7087e19ec6f483cd028502e60158b6f082206ec1c5838909d211fc2264041817200541998b63051600ac34a8fbd00f60b343018433162e0dcc0568041031209f2020c0b90d2a01ec00a833316c60a2c7de860308660dcc02782cd162e02b4238801f005601040b88328817303341998b63051600ac1e680b9058901061998b63051600ac01480410c06033404b80b9060d03361998b6305160e2c0f082c701730b34049c04f119d01067ca8a5a807f1e8c05c401d80720a4a003c00700460084145801d067a005c19d803f0006083419f877b071e02640f28097011a1b3c275861b005605bc25684af09aa1e0407381b7172a291a01fc007067e0cf400b8021003a008c145802b007e3efc3bd820d079a0e3a01fc33b05160af415c831309d5001e003802b079205bc259800705760ae4166828b00560a7c1e6838b0712151c2238455012600143d485390f6e00fc07680cd00820e7c6494041873e00ac1228cdd125207242ed80411f9e3272066c1f71a01024e0b7802b000e0f341c48455071612cc166828b01260a6429c80cd0dca09545a78283001e202c2eb40cd8bb624a2049c3970251001e0b780070712025c097800309660b345b184ad095e024c0668aed07d9024e25982cd000e12b41c48093025e000c1c68b6305160b242a981e108e9001e5b1828b02de117c22a82c901e20e1c76d800681e31a9c1c5800301321d02003c28b08be11742a68fd4800b)) (q (ReplayFast.packedGroup 6 0x17600c81108043041401081288067159c0c4804e8043037c0108033006b033404e812e80670c0c1038019001e0b4461481531f8d008618182070032003c010803302c209f41264021803234ec01085ab03121ccc168821f022a24a2010c01902c2031433880f68033041400c85a500d20014145806b010a00d432b85bd00e61abc02e87a70a2602e424d800304160f0c04c8185004600840f28b810591017662e805d000500d60358051003200d40278135025203f401980a902120b84205406b80a2006401a85e3009e032409a800f036a080410b80fd01f2105c095809f00d6053c0c984270f9a0eb40cb834502de11ac3ac406980a2006401a85e3001e081c03481b50192037c09b80f880d3006401a85e30ce604a469d800f040e04d41708068806b076c01a835d000900d62d28034803304a40b280ad0012178c062801904ce03f409a800f013a04e475a40ad818a04d40948d3b001e03f407f8609015902762618050806b3d5c0c480350329003e00781090b2203da007c00f009e163c07b400f81ee164c1c1835d000a076c06240078376001c711400d813a003c006802b040e0c0c04982d1008a33b204ec57f0702003c0b8804e8137061c27a403d9a0e12dc686400f8c321264318800d083605e404d800f1b66002c01e8d25037603d413e8f690735003e04d8499001a18641de841b013a0ccc00783ba8137026c04ec3b717f5026e24c800d0c320ef41c3841b01c203a431883031f4e0fdc047872108d23bbc27a400f812e252479c400d801a003c0a58004801f03b4006cd411ee6013c0078005018e35040a0800f1a8201340288607000a031c20d800f168a03a46a081b50016050c070863b03460a9c04d800d058205c204dc64701ee2f8c5ba406b8c1201aa034c0ff00d20ce2042c05109ba03f420b86090252136407f84df0212021431d84bf0136013c054809d0fb61f3403680d70e160314056cbbf012502762cf81890189026e07e80a90239021608282e10251020611a80ac80f30b9c094406b8986162202bc111081a03fa024cb19078a16ec0248a9e809b0064062404985960a82012c049019600ac1c0846108ca02142ed86450b5e0c22009c1c10056027407e802b013a004c04980d901f1004e32d84d90366146406b81b309b2058c00987cb011a063422b84f880270134035808101ae01ac0098f7b0ed1004e06b81b309b2058c00987cb00d6015c22d804d07660f4c0c6809b04be0a6c2fa85ff004901ae0d98677002601340d9865b065a09fc06b84d902c6095c129857d0f96116c5a080d7065a08b439b8025812615541e281390049004e06b857d045e004c51c83b300f201ac1e985da80f3035c1178013147215f40268eff078e01e47bd8f20802706cc26c8163031a0ecc77c83ff063606cc26c8163031a09e4026857d078e01e40098f18845f06cc26c8b948383035c215802a826f04ac0e040f59dd2029206acb53026e03d406a422184e60a6a10dcb191b7e186c10d89c50ace26fa10dc55f0ab6270210ac0ff09ca040a00ec3a50039083e1d0801c808b011400e420d8aca00720ffc56d003907c61cb801c83c30e7c00e41d7891200720e9c40f00390746240801c839f15cc00e40b5972202d20e4c2e10ba1071e31483da838b018423e41c38a5a0d0a0d8c5fb0361070631e87d6837f110401541b7800a081a04fc0d9012500460028011013d06d602884c701f1042e18a81b5022e042c64381f1191106d624381fd05d5051e0a3801c817b0eac05e41af881200720c2c5b70bad02e67a381850f2a2e443a181850f2a16943ee80b8830b1e5432b81850b4a21a20d2c51b0125013e0278b128067013c0194069809e01a20cdc04f0fa103b602780ec813f013c04f4019809e00620c9c04f0389062e027848a8303013c58e4171809e10d20b7c04f07f905b6027832e8193013c0644141809e050209fc04f027d05a602781ae82cb013c0b64059809e01620b0c04f0651054e02788308287013c3324139809e2aa209ac04f187504be0278a708253013c5164111809e2c8a084c04f1539041602789f88207013c57040ff809e2c0207ec04f159503e6027894081ef013c59040df809e273a062c04f133102f60b7801c81730614378844880db0d1c00e404d817a28e44928193005606cc1d9806d009a0dfc04d825f0449013605e8a83147201341658768809b06cc05e806d14720ecc02680bd14721364015809d1dfe04e44928f9b009e02e205ec1c1017a249462e831a817b13642d9822f03660594062877d124902e62d882a0813b129c318408b853e0c4203ac0d90e1211cc5dc4033945a0624589803300d201d4580403383122c4c019807580e6159c591407381720f1a019c051006628b403a82e113f100ce039800b01ce00cc1e74075960213045168acb01520b7c36a831904ca27d2034c19f119d014e64d84b719fd012e6e08ad8801703dc00540438c2a1eaa005c04f00d2012c028800b06b6136c1f98927119e03fc0218b0115c211e457080750b1616ac02c80530c0e2c4a03acc5505221e0c0cd88da80d301a432485ab068101a61ad87390c0217e400580691bc1012e005827b09a6136c1ad80e70886107c209844508d6002c1f9805109e2022c03a83f5009601cc0278b010982122c5708b23162606bc4cc89f9089e) (ReplayFast.packedGroup 6 0xbd201fc043007d01ee02180c280f3010c13a404b8abe000c6d9804a80e7001448c406b808602dc05a4069808615e2031c00d00b1016e001800d094a01660798012804b009402a8a7300af183c4ef4025804a2b7a029c00300a601840ff8af680a7073c57f404f83ae33e2002c043001e26cc50b804f156a0014450860f13c1013e0218003001e26cc0028447142e0ba400980f3114237040cc80ef012a013415582a90dae2b1418b8ac904ca099c47f8978809b010c16d401b800616a4329801301e6129c3514005800a131c0284005800a2afc0018aa70106073c0018061159100160218a17000a2284028863b003500160268ab5154e000c00282cd093a01440218003142e26cc564813315860b944f0404d809a010c50b819d05d22aac044404d8086285c0ce84fb0006010c00982cd154e2b2469281bb1142075402282db195501264d080ef13c5010e39d8002807b073c0ff88bc806b00d4021804903c200f464e40499d4212dc6ff4043803a07c40294035806a00740f88d04806b34340f08ea4803322bc2b388b4802712cc00981cd0a21004e0098fc10a21004e009851104a60062019ce0b117100ae43e826d119900865f589bc8027000c182800f000602fc0098061004201141a9827d03da059c1914021802600844368353052e1d2c0dc802a8043000c009806104fa1ac40108ce28057000c0098061000a05cc67881af03a62a6a009c6b703fe004c14e40258c1e27da009c0031a360a94002817301ae009400980e7017e3e3c16d84730d721ba437986bf047a00ac0778dbd023e04840cf81f713b20b5402140138006346c0158003054a1adc00280130ace1b6c15a80bf1f1e06ec0728d568057000c35b80130ace1b6c15a89cc804b096428840058006194c7638004804309a480b400580060104001802b049600142518a790925001600180050056092c01082db017e01146f481eb071e33bc0f680f1043a018435b4021805600141818820803333b472b81f91d0100260038f8f198a10fa003c0030c9618b42f9863509ba0064004863109aa06ec30d861700a2136c006800707561f3c21d8099011a025c2028281020e01ec42880030c6206ec27885c7114e22d400186310376139400882031c610066001864b019e000c325862d0c2e003432685d7080a1f3a009c55b0d6d004623c84e51c69003e6a080028013000c004800f0c621934399843b001a0d3c079400f800610f4325800d0c5a185c1d5814680130be45db864b001a001e001862d0c2e051a001c00f001a000c003874b0afe05f40f780f3052d001e001801100120064007857f01da004c00682d104de001a008c00f000615fc076801302c209f416880210f39000e0078013020a006407c800301fe003408181b5009e181c06480350212166c09a81a70dfe3d8c0284003803203e400980c9036a013c01a81090b3600440128607001e00cc3558197026a041410083390426000c062804d00c608ac16c81508007004400780330d56065c00c8025002603240278607006a04242cd81b504ee04d47c0835106720bb400183f08067006401a803280230044007400380060ffc76d4035801e002c008c013001a004200cc00f11c6003400c80f28067009407c8013019204fc0278607036a04d4102824f0126004c0cc81530631009600981288043004c0db40078026003c00684af000d004e7b98012803311040074013801e00ac005801301ee00642bf81bf036a013c303813502da01640d386ff001a040c028800f001a085440781088033003c015800b0afe05b4009804f0c0e024c3ca8441026a06d4007800d0206042407c819b01fe041402b84791ed5004e007800d0cb600ac25084d501d615fc027816900261e542b381108027003c0e180f90056002c084857f01660314026836a801f0064007802b004203f42b3804f004a004c0498f7301be08d40c5810302d2214c23986e90de61afc11e812103ee0ac41448104804b0414007855f0302006401580fd0c120094062802105c6086401983810316040c0b480a9082a1142010c019001e171469d8035004201a2012c00f004a3ebc0344025801e17140248018801f003c012805b0e4600647b9805b0a6a12ac0b48dcc80b700647b9801900560e0404580de804b003c00c81110f2a016c015849b052e0a3c14580250a2a21640d6810080b704440078009009e006407e805b053e2e1c04981b5052e17ec14383c702120d3407b829f031604d4291810308e605fa02dc0df00673dcc00c400f81fa044400780ff01ee00cc004804f0032004c3ca805102de013c21386ef041201340984033803219641e384d711060c8402d8518801f024c0888485001e035c06c803301f203dc00c87951ef2114c040804f009a05bc1ec8050806700640498111090a1324165818b01be040c08280330dee017662080508067105430486eb0e1e279c28f834513d2013c29180f6801f0064049848509921e5400780c500a204d40828417015d00860158a97173a0f1405540198032044407e802101f204a40078135176a1b5413681a48043003c02e802101fa0424082812900660314267860900f203dc06086d5167a065c09a80db0422038c124826b04520c340c080c5009a2d740498bbf01fd008602e802100d6157c0c0406b800a2e74034c567009d))) (q (q (ReplayFast.packedGroup 6 0x58427280508013014403180df000e02dc27e800d00c6037c00f8009000e058423c80111bb2067c53c817a803f018c00380b7017e037c27e4017826a032a005cad9118a271c4f9860f0125001e006800b000e005c5694007801a001c569400b803e002c003c0850042135400380430a25007e00b800b80b627b431e8051083229e44de816d0512001c0068053137a15fc082800b1a962bdc57c8a810152148200bc00709aa021428e4007805e005c003800d001e036c0b7864300fa089200bc0630afe003c07a80db00420dfc00b8087011e02442c2818b0d6a031200bc06306fe0dec010800b0afe003c325864301ea00cc06d802f001a02d405583c10162007c146860300a213c40b5879b146222040698259027a01ec00b81fb1c2e38646a486131c19034e0558021018b01ec1f540b180c6192c01780b10356088205ac06306f6002c007864b0066036c324802f08820f0405a8475187d02d600a815504b205da041c3330105013e022804e814b04640f980a1817e0134242816481370d440068021072210b40a0812a802703cc009408b8292004a03ec1e9002501be0be801280d305e4009403b856e004a01ac0ed002500ce075801280630a54009402f8116004a012c00f03a9008600980e70076022c2358197000602cc0c3802f0df200c432684bf09ba137c02881590bc2003c04d8151004203e40698ee90069008631d806f004a01a40d48021082e1b540b28193018a047405a40258c0e182455f40218c7601bc03482d7082e1c7c0108033004a0632018c00f006101a60638175132100c6009803b000604ac0c380b301c205fc0a980690062078c00a801f004614bc1468edb0142117421240318026000c0c3802f0df20892017c013007605fc009803b000602cc095808b01c2003c03481a5014a00bc36384eb002600ec00180b301c204ac007806901160694052802f188e061c01881710b7e01f40af80dd02a639ec11881cb0e2501f6009803b000604ac0c3803102e202cc070800f00d2022c0d280a5005e039c19b820b00ce078c0ab85b5028e040c08c4031802600ec00180b301c204ac007806901160694052802f188e039c19b820b166216942f0815f00a201e40b4875502ce060c06a845d020601c403e848300622a02038c033090500be00980b3030e0384300828d052a059c0b98c2500e200bc3fa817082e70e140b940a5841602920d2cb2b1f4e35120aec15d03e2078467b415d9d2a007467a410387ca02fc03e804081cf149c030803b01c2039c00181870256003c081805903ea16fc2aa81b106c9040e485864d02a60ea412340e7802603840be80b2807700ec07080f701ea192408180b302e2039c0ae823882e70dec02c40e7801e038407b80f5030e040c09585bf03620a6a01dc03b01c203dc07a80b301ce038407b803b0c960a12054c4c1098a2a02051cc1f1842264204fc0f50166192c051403b8076031c07080f701ea04940d28103030e293c007809f0132038407b80f500d209a42b380af090a04fc742409f8152159c04f403b81c203dc092810300762afc2b38ac88077038407b817301ea06940818187149e003c0348d3b032e054407080f7024a040c0d6803b0c1200fc0d38990807700ec242823b132d06b6304810304ce0c6436a81a703522f742cc8969173a2c420d3cc21182e121405f41a58206038407b80f5001e34ec0cb8ab50c1206944de898315fe166423389ec834b038407b80f5011905d6063826702e905ce00780e1020603dc05580f500d200fc0d28173041e3a0a0d2cce7003a3a2204dc12b0135068e07e80df156900be038802e833b163404a419b806e1b0a051c0a3028d01a67908068808301044d6417382e60744026419388de0c5a002c005123503ce07180f281f70134078813e8183031c078806d0181010e2018007800e00341c883bf083a10f2015c0430055009e02180268083010c07d40038082000a05dc0bb000501860308002831b010c0de418b80861cf20a4c0430291061e0218b90830b0714001418184c2000a0bfc47b000505f61ee800282f7010c1d340a5808602920bcc1c700050286050800282e70d5400141718086123a0b7c043043900de021803682db010c1ef4169808638aa0b3c04314210596021817282c3010c15241538086301a0a8c0430c21053e02185328297010c2ac4147808621da072c04301c9050e02185c882831fbc001413f80861ada09cc0430db502fe02180be826f010c358413580861cba099c04310a104c66d98002825f010c75c412b80861f72094cdc1000504866928002822b34bc00141119002000a084cf59000500b60168002820b05ec00141038266000a07fc6d3000503f6253800281f3127c00140f78c5a000a07ac653000503b6314800281d7189c00140e98c36000a071c6190005038630b800281bf129400140db8ca2000a067c043141d033602188f88197010c3da40c980862862063c043142d03160218a088187010c50640c18086282a05cc04311e902de0218302816b010c50e40b3808606ea057c04310f102b6021887c8157010c13e40a98086254204fc04312a5027602189a48133010c51540978086288a04ac043144d024e0218a24811b010c510408b8c56000a042c4a30005020e00180431daa0264046821d080a1f4a040c003005a) (ReplayFast.packedGroup 6 0x67c03a8047022a24ea017c00f000a004400a8003015a03e44558033082a230401785af0222224c5ea82a310e100be0088005002a000c43180fd117203e445588c1009223242c78523004a224c0ef8050804b00440568043021209947e58870802b0014096804d0006048407f80e900fa07cc00a83aa803b048402687690f9d001600280138b8a000a002c00500060184007801303fe04fa009c00f03ea018401b801301e2016c05785a3007e00d2009c00f03ea0184012801d022a00f467a8045002500760308037006a004e0ff80ae800b009400280210026000c03080bb007a057400780bf00c605940228b28802700140018021001e018405d85a303ea0124009803f005e007405f80630286011402f401d80c200bc3048035029e00740ff814a803b2f540098049004a0ce4655801d044620a2017c1ff00c90016012800f0062083409c807f0082001408a802e808300940078031041a04e403f80030b4600fc462803580c20094022804f00d202cc0ff814b195500c6106800f02720094020802f006a01840228031007a2d6467a4041801e04e4012800300c200f40208cf5008a2312020c06d0081005600a8082800f001c0524067800e0282032c00700e5018e00380fa80b7001c0604059800e01da02ac0150101014e003818c809b00540c0404b800e2ad2024c0071a75010e00381448083001c468403f802a3afa016c015005900f6003836c8077001c4d74037800e031a002c007000900d6003889a8067001c4504031800e2ada017c007158100a60038ac2804f001c4d94023800e2afa00dc007154d006600380150242032469d80c7030211ac4f386e90dfe023475380cf076a025200bc12115ad005606d80028027001c001846b0f72038c07f401180c2000a006c007044a079c00a802306ea02f2004c35901a1000e0068003001e02dc00480bf01a1000e003800f001202fc438825904ca05bc01b80ab16e6201c0018185046e34ec0a2858b1f8e02b2006c00d002200dc0b78009061e00f40108003070213dc1138018802302ac7d681890be201bc013400d8012003c05f80b70231002601c800d001e00440048017039e03e4009401780b2003406b8029001e002400b85670abe04fc09c83250535004e00980f7001e159c2af813f024a04e2009c0d716810046014800d001e035c009813100de004401a810f19f22dc408b8e2880270344014800d002603640b88033003602e2014c00d01ae00a400d802f0062089201cc00f016d00c6010803b053500be014801b00261824007800d01ae00bc05b80d1000e09b4007810d0af6058c26c805109be0594050863b0082067c02a82e7006204da017c0290036003400980d9001e02dc0a180d08037003400980d901ae02ac0ca801b0066159c499401b801a035c00d4029801a035c014802f0066006e00d81708067003c00680d700ce145c01b800f02161dbc080402f801e002405b80d08053003400980d9127d004e003800d01ae004c0ca80c7001e00a469d8ab5033e2b244d98abf0c0e165423389e08053003406b801a8027003406b801300372d040374013801a035c5a08007018e2ad40cf81750156003c00680d7002611ac08d89d301ee027c6534013800e05d40558029018e2ad40cf80071a7605d405580c7001e013405b8aab07463a1460a8ec51c2a00bc2c583351d7e02ca008c007018e11cc064400d801a073c008400d8022003400981310006006c01980070ace157c0258473156d00ce009800d0262006c07e8003001e02dc00880331b323e3c10d87a5009500ce09c8557027d004e0068013002200cc2af809280673ebc0194031801e159c2af813f1f5e04e2009c00f0022004c4f6816505c200c44de8ad304da10a2018c235000e2ad43048d3b001e26f43bf8fd08027001c69d8011033e004c5558031046a278455f82e1011100c6007801f800e2a9c4f0860f1365004e0cf800f0022121400f80130d721bcc127823d0896012408f401f846a001c2428609033e34ec008801f0ace27c200fc26d0c7a0b8411d89908027001c3048d3b001e00444db89e304da3f2c2c68ada8023003c05b800901a200dc0b780110132004c0108169026203f43e74013801e002405b8327002604c407e810700c9004e0cf8afe8023001c0078009016e004c022806f18f601fc068803102e232ac0ae80e506ee00e452884ba801b003400f81cf001e02ac008813101fa04a401f821b009603bc02184731b263e3c6e34043800e02ac00780431ad2063c0268d90808702ac0078f8f1b6a07f46464011803e0044019c567012d004605581cf003e00fc00380110ace2afa008c0071a76003c2b38af71316270c242819f0b320b9c00880a301f22b5a00fc00d039e001c055800f001a08d400f80c7019200fc0ce809d006605440084033800e031c69d84cf06ba000c2af80c2803f054400682350156003c01f801f128625ec09b84291299007e11a8599003e08d41ae8bd5008600cc7c78c7903fa3622021c007136606442398abc8067001c05b80ef1b8a010402684cf0021007e4db89e30ce22b6a008c0ef082a11cc3e68c211726022c5bd400d801e02dc00480ab01a100264ff8098800f003c00384fb0012003402d8059013628c40594009800e002400681d88013018c06f8007016e13f40048007001a)) (q (ReplayFast.packedGroup 5 0x6c013804b033e00361788050801700240078005002204a40018af7012e230400c80168013001400880070002002c0078013138623040ee801f126600740908017001a0454011802116e604fc0044023800a004400b80970b7a014457b819f05e10086002801100462a2c267800f138623040778609012e262c35d802101fa2bdc5e78bbe804305346dd812f020d0076008800f1386007404b401f800a004400789c31182008c04b819900ea005c00ecb1104da07244f840138ab6002a006c00508d60484010801f005600cc23688aa8017004400280070002003c4e388c500522c1c049800d00262c6c090800b022a2b6454882c30dd21afc3ef89f2801b004400280290c12024c58388c5001e271c49b84d1033201d456c81211636165418f89f280170014235812100422b64235804d005211b457c40078022002c235804d001e001c00181090019001e002800f001611ac003801d0335001e005800f005e13ec0338006805713ec02c84850035001e002800b08d601340078b73005e13ec6658007024200ac02c848515b2077401d402b800a001c090800b08d601340078b73005e13ec0158cab00f201c4028402b801600d40174007801611ac026800f16e6001c01784fb02e2044c0154007805e13ec007800b00721c84033800700d632ac01ac50319ed001e002802f09f6003c005803908d60134001812111de001a017c035005d00ae462800f0276332c0cd802b198d00d60168004805f002c235801f00060086002804d00aa029a00fc04b15a611cc45c401582ca27b414481a1055d002e0028011005e005400180fd0016025c00b8af7001e00664e1860f13e1002e0088005005e005400180fd01f2002c01b80c9011a003c04e801f032e04cc02884e5024e137c2ad80530032024a00fc00f013a03bc09186930dea0172005c00b001e00140178015034603e400f400b800a181c017801501fa012407c800b15a6067c00789b7004229cc2cd803188ce278a010c005002a000c08482650b4600bc07e80f915a6067c30380490ab62b640108b39008e2b6c01f858f0772248a005c005002a03f4017800f001600c416186e90de61bac35f823d0e1a00d44de819f0d2e014201ac005005e005407e80ef0fbe00f40914031935a015c540400b800a0054001810904ca168c07e8049005e003c303800b0ab600c40108035137a25d40cf83b9008e00fc46e4035800a0054001810904ca00bc07e80491f9600d401ec19f13d900d601780030b46011c03a803f11d100c60078049138e3f2c4f9400b800a005400180fd005e03e42c780310ab6003c0058af88063003c01089c915f6) (ReplayFast.packedGroup 3 0x28009000600b409480070002003c0058037015a02740648095011a004c06785a3007e04cc03a80cc80170014007800b0c0e002401681290022003445c89bd15a62bec6a584150c72148c00a400d800a0044004800f0016181c001804d08d600b40038001001a27244db858f002626b408a8051063a2372009c00b0026001a006c005002200240058003025201240168007001a22ac464858f004a224c009c1fd02b5003600280090016181c0948049005a067c0068adb0b1e00c2006c19f00120134235800c80230014004800f02520134235802d0066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28184 : (runProg 6 (evenMask 217) (s28184,get4 s28184 0) p28184).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  intro h20 h28 h52 h63 h64 h68 h76 h82 h84 h90 h93 h94 h99 h104 h109 h116 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s28184 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4596,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1027,(R Z5590 u109 109),Z1027,Z1027⟩,⟨(R u71 Z2019 71),Z6460,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),(R Z7398 u82 82),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4840 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1232,(R (R Z5737 u63 63) u127 127),Z1232,Z1232⟩,⟨Z2253,(R Z6745 u68 68),Z2253,Z2253⟩,⟨Z3382,(R Z7688 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4994 u109 109),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R Z1600 u93 93),(R (R Z5852 u63 63) u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2463,(R (R Z6858 u68 68) u104 104),Z2463,Z2463⟩,Z3735⟩,⟨⟨(R u71 Z733 71),Z5295,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u99 Z1799 99),Z6136,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2735,Z7071,Z2735,Z2735⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4684,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1081,(R (R Z5637 u63 63) u127 127),Z1081,Z1081⟩,⟨(R u121 Z2123 121),Z6519,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3060 121),(R Z7444 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4867 u63 63) u76 76) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1352,Z5755,Z1352,Z1352⟩,⟨Z2279,(R (R Z6779 u68 68) u82 82),Z2279,Z2279⟩,⟨Z3456,(R Z7803 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R Z570 u28 28),Z5027,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1649,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1649,Z1649⟩,⟨(R u57 Z2509 57),(R Z6896 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3823⟩,⟨⟨Z779,(R (R (R Z5430 u63 63) u93 93) u127 127),Z779,Z779⟩,⟨(R u52 Z1835 52),Z6224,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u126 Z2809 126),Z7160,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4741 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5671 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2186 u122 122),Z6628,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7497 u82 82),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1384,Z5780,Z1384,Z1384⟩,⟨(R u62 Z2351 62),(R (R Z6803 u68 68) u82 82),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3574⟩,⟨⟨Z652,(R (R Z5056 u63 63) u127 127),Z652,Z652⟩,⟨(R u65 Z1703 65),(R Z5984 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2610 u82 82) u116 116) u122 122),Z6928,(R (R (R Z2610 u82 82) u116 116) u122 122),(R (R (R Z2610 u82 82) u116 116) u122 122)⟩,Z3873⟩,⟨⟨(R Z810 u76 76),Z5496,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1897,Z6304,Z1897,Z1897⟩,⟨(R Z2876 u127 127),Z7235,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4400 u93 93)⟩⟩,⟨⟨⟨Z266,(R Z4802 u76 76),Z266,Z266⟩,⟨(R u71 Z1174 71),Z5705,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u99 Z2226 99),(R Z6718 u68 68),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3319,(R Z7561 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u90 Z476 90),(R Z4967 u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u62 Z1504 62),(R (R Z5816 u63 63) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2396 u109 109),(R Z6828 u68 68),(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3666⟩,⟨⟨(R Z699 u94 94),(R Z5254 u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1753,Z6056,Z1753,Z1753⟩,⟨(R u52 Z2674 52),(R Z6995 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩,(R Z4012 u76 76)⟩,⟨⟨Z958,(R (R (R Z5550 u63 63) u93 93) u127 127),Z958,Z958⟩,⟨Z1968,(R Z6368 u82 82),Z1968,Z1968⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z7297 u28 28),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩,Z4516⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4624 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1046,Z5601,Z1046,Z1046⟩,⟨Z2041,Z6480,Z2041,Z2041⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7408 u82 82),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),Z5741,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2257,(R Z6751 u68 68),Z2257,Z2257⟩,⟨Z3388,(R Z7723 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z5001 u63 63) u127 127),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5857 u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2478 u64 64),(R Z6870 u68 68),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3756⟩,⟨⟨(R u71 Z742 71),Z5301,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6172,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2744,(R Z7084 u82 82),Z2744,Z2744⟩,(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4712 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1098,Z5650,Z1098,Z1098⟩,⟨Z2159,(R Z6533 u28 28),Z2159,Z2159⟩,⟨Z3107,Z7457,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z340 7),(R Z4874 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1360,(R Z5761 u109 109),Z1360,Z1360⟩,⟨(R Z2290 u76 76),(R (R Z6783 u28 28) u68 68),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3471⟩,⟨⟨Z606,(R (R (R Z5035 u63 63) u109 109) u127 127),Z606,Z606⟩,⟨(R Z1654 u94 94),Z5906,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2541 121),Z6904,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3835⟩,⟨⟨Z787,(R (R Z5453 u63 63) u127 127),Z787,Z787⟩,⟨(R u99 Z1846 99),Z6244,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u126 Z2816 126),(R Z7178 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4344⟩⟩,⟨⟨⟨Z194,(R Z4745 u76 76),Z194,Z194⟩,⟨(R u7 Z1145 7),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2202,Z6672,Z2202,Z2202⟩,⟨(R u126 Z3201 126),(R Z7503 u82 82),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,(R (R Z5787 u63 63) u127 127),Z1393,Z1393⟩,⟨(R u62 Z2360 62),(R (R Z6808 u28 28) u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3591⟩,⟨⟨Z657,(R (R Z5227 u93 93) u109 109),Z657,Z657⟩,⟨Z1724,(R Z6000 u68 68),Z1724,Z1724⟩,⟨(R u52 Z2620 52),Z6935,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3877⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z6312 u28 28),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u52 Z2885 52),(R Z7248 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩,(R (R (R Z4420 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨Z270,(R (R (R Z4818 u76 76) u93 93) u109 109),Z270,Z270⟩,⟨(R u20 Z1195 20),Z5710,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2238,(R Z6725 u68 68),Z2238,Z2238⟩,⟨Z3324,Z7579,Z3324,Z3324⟩⟩,⟨⟨(R u90 Z486 90),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u62 Z1516 62),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2425 u63 63),(R Z6836 u68 68),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3707⟩,⟨⟨(R Z704 u94 94),(R Z5264 u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1757,Z6080,Z1757,Z1757⟩,⟨(R u52 Z2680 52),Z7042,(R u52 Z2680 52),(R u52 Z2680 52)⟩,(R (R Z4036 u76 76) u117 117)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5563 u93 93) u109 109),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z1974 u104 104),(R Z6400 u82 82),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2941 57),(R Z7308 u82 82),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4540 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4640 u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1070 u93 93),Z5608,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2053,(R Z6495 u28 28),Z2053,Z2053⟩,⟨(R u57 Z3032 57),Z7433,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4856 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1276 121),(R (R Z5746 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2261,(R Z6755 u68 68),Z2261,Z2261⟩,⟨Z3427,(R Z7744 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z551,(R (R Z5011 u63 63) u127 127),Z551,Z551⟩,⟨Z1614,(R (R Z5861 u63 63) u127 127),Z1614,Z1614⟩,⟨Z2499,Z6885,Z2499,Z2499⟩,Z3762⟩,⟨⟨(R u71 Z749 71),(R Z5307 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6188,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u62 Z2780 62),Z7119,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z4216⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4728 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1123 u82 82) u94 94),Z5658,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2166,(R Z6560 u28 28),Z2166,Z2166⟩,⟨(R Z3120 u122 122),(R Z7480 u104 104),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4884 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1365 u28 28),Z5771,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2294 u76 76),(R Z6790 u68 68),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3505⟩,⟨⟨Z621,(R (R Z5041 u63 63) u127 127),Z621,Z621⟩,⟨Z1659,(R Z5956 u68 68),Z1659,Z1659⟩,⟨(R Z2556 u117 117),Z6917,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3858⟩,⟨⟨Z799,Z5471,Z799,Z799⟩,⟨Z1876,(R Z6256 u28 28),Z1876,Z1876⟩,⟨Z2826,Z7198,Z2826,Z2826⟩,Z4360⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4750 u63 63) u76 76) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5694 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2213 u35 35),Z6692,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u126 Z3301 126),(R Z7513 u82 82),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4923 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5800,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2367 62),(R Z6814 u68 68),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3610⟩,⟨⟨Z676,Z5241,Z676,Z676⟩,⟨Z1740,(R Z6020 u68 68),Z1740,Z1740⟩,⟨(R u99 Z2658 99),(R Z6947 u82 82),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3898⟩,⟨⟨(R u65 Z854 65),(R Z5509 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,(R Z6332 u104 104),Z1931,Z1931⟩,⟨(R u52 Z2897 52),Z7266,(R u52 Z2897 52),(R u52 Z2897 52)⟩,Z4448⟩⟩,⟨⟨⟨Z290,(R (R (R (R Z4825 u63 63) u76 76) u93 93) u127 127),Z290,Z290⟩,⟨Z1212,Z5715,Z1212,Z1212⟩,⟨Z2245,(R Z6732 u68 68),Z2245,Z2245⟩,⟨Z3341,Z7602,Z3341,Z3341⟩⟩,⟨⟨Z514,(R Z4983 u109 109),Z514,Z514⟩,⟨Z1558,(R (R (R Z5836 u63 63) u109 109) u127 127),Z1558,Z1558⟩,⟨(R (R Z2448 u109 109) u127 127),(R (R (R Z6843 u28 28) u68 68) u104 104),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3713⟩,⟨⟨(R u7 Z713 7),Z5270,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1761,Z6104,Z1761,Z1761⟩,⟨(R u52 (R u20 Z2684 20) 52),Z7055,(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩,Z4064⟩,⟨⟨(R u52 (R u20 Z974 20) 52),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨(R u7 Z1981 7),Z6416,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),(R Z7322 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4660 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5624 u63 63) u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u57 Z2095 57),Z6500,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3047 121),Z7438,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4862 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5750,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2271,(R Z6767 u68 68),Z2271,Z2271⟩,⟨Z3443,Z7773,Z3443,Z3443⟩⟩,⟨⟨Z559,Z5015,Z559,Z559⟩,⟨(R (R Z1632 u28 28) u64 64),Z5866,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2504 u104 104),Z6890,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3780⟩,⟨⟨Z770,(R (R Z5312 u63 63) u127 127),Z770,Z770⟩,⟨Z1831,Z6200,Z1831,Z1831⟩,⟨(R u62 Z2787 62),Z7141,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4737 u76 76) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1128 u82 82) u94 94),(R Z5664 u109 109),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z2177,(R Z6584 u104 104),Z2177,Z2177⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7490 u82 82),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R (R Z4888 u63 63) u76 76) u127 127),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1372,(R Z5775 u117 117),Z1372,Z1372⟩,⟨Z2316,(R (R (R Z6796 u28 28) u68 68) u82 82),Z2316,Z2316⟩,Z3528⟩,⟨⟨(R Z647 u109 109),(R Z5051 u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u65 Z1695 65),(R Z5971 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2585,Z6921,Z2585,Z2585⟩,Z3863⟩,⟨⟨(R Z806 u76 76),(R (R (R Z5487 u63 63) u109 109) u127 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1888,Z6284,Z1888,Z1888⟩,⟨Z2858,Z7218,Z2858,Z2858⟩,(R Z4384 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4777 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),Z5699,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2221,(R Z6714 u68 68),Z2221,Z2221⟩,⟨(R u126 Z3305 126),(R Z7535 u82 82),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z453,Z4953,Z453,Z453⟩,⟨Z1461,(R (R Z5810 u63 63) u127 127),Z1461,Z1461⟩,⟨(R u126 Z2390 126),(R Z6820 u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3618⟩,⟨⟨Z682,Z5247,Z682,Z682⟩,⟨Z1746,Z6040,Z1746,Z1746⟩,⟨(R u52 Z2668 52),Z6976,(R u52 Z2668 52),(R u52 Z2668 52)⟩,(R (R Z3996 u76 76) u93 93)⟩,⟨⟨Z917,(R (R (R Z5520 u63 63) u93 93) u127 127),Z917,Z917⟩,⟨Z1945,(R Z6352 u82 82),Z1945,Z1945⟩,⟨(R Z2926 u116 116),Z7287,(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R Z4484 u109 109)⟩⟩,⟨⟨⟨Z296,(R Z4832 u76 76),Z296,Z296⟩,⟨Z1228,(R (R (R Z5731 u63 63) u109 109) u127 127),Z1228,Z1228⟩,⟨Z2249,(R Z6737 u68 68),Z2249,Z2249⟩,⟨Z3373,Z7639,Z3373,Z3373⟩⟩,⟨⟨Z519,(R (R Z4990 u63 63) u127 127),Z519,Z519⟩,⟨(R Z1578 u63 63),(R (R Z5846 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6852 u68 68),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3719⟩,⟨⟨(R u7 Z720 7),(R (R Z5276 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 Z1793 99),Z6124,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2723,Z7064,Z2723,Z2723⟩,Z4084⟩,⟨⟨(R u20 Z982 20),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1993 7),Z6440,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2959 121),Z7337,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4576 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4608 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1032,Z5591,Z1032,Z1032⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6464,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7399 u82 82),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4842 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1233 u84 84),Z5738,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2254,(R Z6748 u68 68),Z2254,Z2254⟩,⟨Z3384,(R Z7700 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z4995,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5854,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2472,(R Z6859 u68 68),Z2472,Z2472⟩,Z3737⟩,⟨⟨(R u71 Z736 71),(R (R Z5297 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u99 Z1803 99),Z6148,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2738,Z7073,Z2738,Z2738⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4688,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,(R (R Z5642 u63 63) u127 127),Z1082,Z1082⟩,⟨(R u121 Z2125 121),Z6520,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3071,(R Z7449 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z337 7),(R Z4869 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1353,Z5758,Z1353,Z1353⟩,⟨Z2280,(R Z6780 u68 68),Z2280,Z2280⟩,⟨Z3458,(R Z7808 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z5028 u63 63) u127 127),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1650,(R (R Z5872 u63 63) u127 127),Z1650,Z1650⟩,⟨(R u57 Z2512 57),Z6897,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3824⟩,⟨⟨Z780,Z5431,Z780,Z780⟩,⟨Z1836,Z6232,Z1836,Z1836⟩,⟨(R u126 Z2812 126),(R Z7163 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4328⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4742 u76 76),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u7 Z1139 7),Z5673,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2187 u122 122),(R Z6656 u104 104),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 Z3195 126),(R Z7498 u82 82),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4895 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1389,(R (R Z5782 u63 63) u127 127),Z1389,Z1389⟩,⟨(R u62 Z2354 62),(R (R Z6805 u68 68) u82 82),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3575⟩,⟨⟨Z653,(R (R Z5221 u63 63) u127 127),Z653,Z653⟩,⟨(R u65 Z1704 65),(R Z5988 u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2611 u82 82) u122 122),(R Z6932 u82 82),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,Z3874⟩,⟨⟨Z811,(R (R Z5498 u63 63) u127 127),Z811,Z811⟩,⟨(R Z1919 u109 109),Z6305,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7237,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨Z267,(R (R (R Z4812 u63 63) u76 76) u127 127),Z267,Z267⟩,⟨(R u71 Z1175 71),(R (R Z5706 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u99 Z2230 99),(R Z6719 u68 68),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3320,Z7567,Z3320,Z3320⟩⟩,⟨⟨(R u90 Z483 90),(R Z4969 u93 93),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u62 Z1509 62),(R Z5821 u109 109),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2401,(R (R Z6829 u28 28) u68 68),Z2401,Z2401⟩,Z3675⟩,⟨⟨(R Z701 u94 94),(R (R Z5257 u63 63) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1754,Z6060,Z1754,Z1754⟩,⟨(R u52 (R u20 Z2675 20) 52),Z7037,(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩,(R (R Z4020 u76 76) u109 109)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R (R Z5558 u63 63) u93 93) u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R Z1971 u104 104),(R Z6380 u82 82),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2938 57),Z7298,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4524 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4628 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1047,Z5602,Z1047,Z1047⟩,⟨Z2042,Z6484,Z2042,Z2042⟩,⟨(R u57 Z3020 57),Z7412,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4852 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5742 u63 63) u127 127),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2258,(R Z6752 u68 68),Z2258,Z2258⟩,⟨Z3415,(R Z7737 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z547,(R Z5004 u109 109),Z547,Z547⟩,⟨Z1606,(R Z5858 u117 117),Z1606,Z1606⟩,⟨(R Z2479 u64 64),(R (R Z6874 u68 68) u104 104),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3758⟩,⟨⟨(R u71 Z745 71),(R (R Z5302 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6176,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2772,Z7098,Z2772,Z2772⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4716 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1101,(R (R Z5651 u63 63) u127 127),Z1101,Z1101⟩,⟨Z2161,(R Z6536 u28 28),Z2161,Z2161⟩,⟨Z3116,Z7458,Z3116,Z3116⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4875 u63 63) u76 76) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1362 u28 28),(R (R Z5764 u109 109) u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2291 u76 76),(R Z6784 u68 68),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3472⟩,⟨⟨Z609,Z5036,Z609,Z609⟩,⟨(R Z1655 u94 94),Z5918,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u121 Z2542 121),Z6909,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3840⟩,⟨⟨Z788,(R Z5456 u109 109),Z788,Z788⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z6245,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u126 Z2818 126),Z7191,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4348⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4747 u76 76) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),Z5691,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2208,(R Z6676 u104 104),Z2208,Z2208⟩,⟨(R u126 Z3202 126),(R Z7506 u82 82),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4901 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 Z1421 90),(R (R Z5788 u63 63) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 Z2362 62),(R Z6809 u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3593⟩,⟨⟨Z663,(R Z5233 u93 93),Z663,Z663⟩,⟨Z1726,(R Z6008 u68 68),Z1726,Z1726⟩,⟨(R u99 Z2651 99),Z6937,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3878⟩,⟨⟨(R u65 Z849 65),Z5506,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,Z6316,Z1924,Z1924⟩,⟨Z2888,(R (R Z7252 u28 28) u104 104),Z2888,Z2888⟩,Z4428⟩⟩,⟨⟨⟨Z284,(R (R Z4819 u76 76) u93 93),Z284,Z284⟩,⟨Z1197,Z5711,Z1197,Z1197⟩,⟨Z2242,(R (R Z6726 u68 68) u104 104),Z2242,Z2242⟩,⟨Z3326,Z7584,Z3326,Z3326⟩⟩,⟨⟨(R Z488 u76 76),Z4979,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u62 Z1520 62),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2427 u63 63),(R Z6838 u68 68),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3708⟩,⟨⟨Z705,Z5265,Z705,Z705⟩,⟨Z1758,(R Z6084 u104 104),Z1758,Z1758⟩,⟨(R u52 (R u20 Z2681 20) 52),Z7044,(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩,(R Z4040 u76 76)⟩,⟨⟨(R Z969 u67 67),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1975,Z6404,Z1975,Z1975⟩,⟨(R u57 Z2943 57),(R Z7309 u82 82),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4544⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4644 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1072 u117 117),Z5611,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2083,(R Z6496 u28 28),Z2083,Z2083⟩,⟨(R u57 Z3033 57),(R Z7434 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1277 121),(R Z5747 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2262,(R (R Z6759 u68 68) u104 104),Z2262,Z2262⟩,⟨Z3432,(R (R Z7759 u28 28) u104 104),Z3432,Z3432⟩⟩,⟨⟨Z553,Z5012,Z553,Z553⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5862 u63 63) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2501 u104 104),(R Z6887 u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3763⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1818,Z6191,Z1818,Z1818⟩,⟨(R u62 Z2781 62),Z7124,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4221 u109 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4732 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1124 u82 82) u94 94),Z5661,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z2171,(R Z6568 u28 28),Z2171,Z2171⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7482 u104 104),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4885 u76 76) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1366 u28 28),Z5772,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2299,(R (R Z6793 u68 68) u82 82),Z2299,Z2299⟩,Z3519⟩,⟨⟨Z623,(R (R Z5046 u63 63) u127 127),Z623,Z623⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5960 u68 68),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u52 Z2563 52),(R Z6918 u82 82),(R u52 Z2563 52),(R u52 Z2563 52)⟩,Z3859⟩,⟨⟨Z800,(R (R Z5472 u63 63) u127 127),Z800,Z800⟩,⟨Z1877,Z6260,Z1877,Z1877⟩,⟨Z2828,(R Z7203 u82 82),Z2828,Z2828⟩,(R (R Z4368 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4770 u76 76) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),Z5695,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2216,Z6700,Z2216,Z2216⟩,⟨(R u126 Z3302 126),(R Z7518 u82 82),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4924,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1450,(R (R Z5801 u63 63) u127 127),Z1450,Z1450⟩,⟨(R u62 Z2368 62),(R Z6815 u68 68),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3614⟩,⟨⟨Z677,Z5244,Z677,Z677⟩,⟨Z1741,(R Z6028 u68 68),Z1741,Z1741⟩,⟨(R u99 Z2659 99),(R Z6950 u82 82),(R u99 Z2659 99),(R u99 Z2659 99)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z5511 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1933,Z6336,Z1933,Z1933⟩,⟨Z2908,(R Z7267 u104 104),Z2908,Z2908⟩,Z4460⟩⟩,⟨⟨⟨Z293,(R Z4826 u76 76),Z293,Z293⟩,⟨Z1217,(R (R Z5724 u63 63) u127 127),Z1217,Z1217⟩,⟨Z2246,(R Z6733 u68 68),Z2246,Z2246⟩,⟨Z3351,(R Z7607 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z515,Z4985,Z515,Z515⟩,⟨Z1564,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1564,Z1564⟩,⟨(R (R Z2450 u109 109) u127 127),(R (R Z6844 u28 28) u68 68),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3715⟩,⟨⟨(R u7 Z714 7),Z5271,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1762,Z6108,Z1762,Z1762⟩,⟨(R u52 (R u20 Z2685 20) 52),Z7056,(R u52 (R u20 Z2685 20) 52),(R u52 (R u20 Z2685 20) 52)⟩,(R Z4068 u93 93)⟩,⟨⟨(R u20 Z976 20),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1986 7),Z6428,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),Z7332,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4560 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4664,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1076,Z1076⟩,⟨(R u121 Z2112 121),Z6512,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3048 121),(R Z7439 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4863 u76 76),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R Z5751 u63 63) u127 127),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2273,(R Z6771 u68 68),Z2273,Z2273⟩,⟨Z3445,(R Z7787 u104 104),Z3445,Z3445⟩⟩,⟨⟨Z561,Z5016,Z561,Z561⟩,⟨Z1637,(R (R Z5867 u63 63) u127 127),Z1637,Z1637⟩,⟨(R Z2505 u104 104),Z6892,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3782⟩,⟨⟨Z771,(R Z5420 u93 93),Z771,Z771⟩,⟨(R u52 Z1832 52),Z6212,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u62 Z2789 62),Z7146,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4738 u76 76),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1129,Z5665,Z1129,Z1129⟩,⟨Z2180,Z6588,Z2180,Z2180⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7491 u28 28) u82 82),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z387,(R Z4889 u76 76),Z387,Z387⟩,⟨Z1373,Z5776,Z1373,Z1373⟩,⟨Z2318,(R (R Z6797 u68 68) u82 82),Z2318,Z2318⟩,Z3531⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R (R Z5053 u63 63) u117 117) u127 127),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5972 u68 68),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2592,(R Z6922 u28 28),Z2592,Z2592⟩,Z3864⟩,⟨⟨(R Z807 u76 76),Z5492,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1893,Z6292,Z1893,Z1893⟩,⟨(R (R Z2872 u117 117) u127 127),Z7223,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4388 u93 93)⟩⟩,⟨⟨⟨Z247,(R Z4778 u76 76),Z247,Z247⟩,⟨(R u71 Z1169 71),Z5700,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2222,(R Z6715 u68 68),Z2222,Z2222⟩,⟨(R u126 Z3306 126),(R Z7536 u82 82),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z461 u26 26),Z4964,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1469,(R (R (R Z5813 u63 63) u117 117) u127 127),Z1469,Z1469⟩,⟨(R u126 Z2391 126),(R Z6823 u68 68),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3619⟩,⟨⟨Z683,Z5248,Z683,Z683⟩,⟨Z1749,Z6044,Z1749,Z1749⟩,⟨(R u52 (R u20 Z2670 20) 52),Z6978,(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩,(R Z4000 u76 76)⟩,⟨⟨(R u20 Z919 20),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1949,(R Z6356 u82 82),Z1949,Z1949⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7293 u82 82),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩,Z4488⟩⟩,⟨⟨⟨Z297,(R Z4835 u76 76),Z297,Z297⟩,⟨(R Z1229 u84 84),Z5732,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2250,(R Z6739 u68 68),Z2250,Z2250⟩,⟨Z3375,(R Z7646 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z531,Z4991,Z531,Z531⟩,⟨(R Z1579 u63 63),(R (R (R Z5849 u63 63) u117 117) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2454,(R Z6853 u68 68),Z2454,Z2454⟩,Z3722⟩,⟨⟨(R u7 Z722 7),(R (R Z5284 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u99 Z1794 99),Z6127,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2729,(R Z7068 u82 82),Z2729,Z2729⟩,Z4088⟩,⟨⟨(R u52 (R u20 Z983 20) 52),Z5587,(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R u7 Z1997 7),Z6448,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2960 121),(R Z7338 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4580⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4612,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1038,(R Z5594 u117 117),Z1038,Z1038⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6472,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7402 u82 82),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4846 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1234 u84 84),(R Z5739 u117 117),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2255,(R Z6749 u68 68),Z2255,Z2255⟩,⟨Z3385,Z7701,Z3385,Z3385⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z4996,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5855,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2475 u64 64),(R Z6860 u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3738⟩,⟨⟨(R u71 Z739 71),(R Z5299 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u99 Z1805 99),Z6160,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2740,Z7076,Z2740,Z2740⟩,Z4112⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4692 u63 63) u127 127),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1086,(R (R Z5646 u63 63) u127 127),Z1086,Z1086⟩,⟨(R Z2131 u109 109),Z6524,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7453,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4870 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1358,Z5759,Z1358,Z1358⟩,⟨Z2282,(R Z6781 u68 68),Z2282,Z2282⟩,⟨Z3469,(R Z7809 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R Z572 u28 28),(R Z5029 u109 109),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1651,Z5886,Z1651,Z1651⟩,⟨(R u57 Z2518 57),Z6901,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3830⟩,⟨⟨Z782,(R (R Z5442 u63 63) u127 127),Z782,Z782⟩,⟨(R u52 Z1837 52),Z6236,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u126 Z2813 126),Z7173,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4332⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4743 u76 76) u109 109),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u7 Z1141 7),Z5678,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2188 u122 122),Z6660,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u126 Z3197 126),(R Z7500 u82 82),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1390,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1390,Z1390⟩,⟨(R u62 Z2356 62),(R Z6806 u68 68),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3579⟩,⟨⟨Z654,(R Z5222 u93 93),Z654,Z654⟩,⟨Z1712,(R (R Z5992 u28 28) u68 68),Z1712,Z1712⟩,⟨(R (R (R Z2612 u82 82) u116 116) u122 122),Z6933,(R (R (R Z2612 u82 82) u116 116) u122 122),(R (R (R Z2612 u82 82) u116 116) u122 122)⟩,Z3875⟩,⟨⟨(R u1 Z814 1),Z5500,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1920 u117 117),Z6307,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2878,Z7239,Z2878,Z2878⟩,(R Z4412 u93 93)⟩⟩,⟨⟨⟨Z268,(R (R Z4813 u76 76) u93 93),Z268,Z268⟩,⟨Z1182,(R (R Z5707 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u99 Z2232 99),(R Z6720 u68 68),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3321,Z7572,Z3321,Z3321⟩⟩,⟨⟨Z484,(R (R Z4971 u93 93) u109 109),Z484,Z484⟩,⟨(R u62 Z1510 62),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2402,(R Z6830 u68 68),Z2402,Z2402⟩,Z3677⟩,⟨⟨(R Z702 u94 94),Z5258,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1755,(R Z6064 u28 28),Z1755,Z1755⟩,⟨(R u52 (R u20 Z2676 20) 52),Z7038,(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩,(R Z4024 u76 76)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5559 u93 93) u109 109),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1972 u104 104),(R (R Z6384 u82 82) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2939 57),Z7301,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4632 u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1049,Z5603,Z1049,Z1049⟩,⟨Z2044,Z6492,Z2044,Z2044⟩,⟨(R u57 Z3021 57),Z7423,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4853 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5743 u117 117),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2259,(R Z6753 u68 68),Z2259,Z2259⟩,⟨Z3424,(R Z7738 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z548,Z5006,Z548,Z548⟩,⟨Z1608,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1608,Z1608⟩,⟨(R Z2480 u64 64),(R (R Z6875 u68 68) u104 104),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3759⟩,⟨⟨(R u71 Z746 71),Z5305,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z6180 u82 82),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u62 Z2774 62),(R Z7108 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z4204⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1105,(R (R Z5652 u63 63) u127 127),Z1105,Z1105⟩,⟨Z2162,(R Z6548 u28 28),Z2162,Z2162⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7474 u104 104),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1363 u28 28),(R (R (R Z5767 u63 63) u109 109) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2292 u76 76),(R Z6785 u68 68),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3501⟩,⟨⟨Z618,Z5039,Z618,Z618⟩,⟨(R Z1656 u94 94),Z5930,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2547 121),Z6911,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3841⟩,⟨⟨Z794,(R (R Z5463 u63 63) u127 127),Z794,Z794⟩,⟨Z1871,Z6248,Z1871,Z1871⟩,⟨(R Z2821 u117 117),(R Z7192 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4352⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4748 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5692 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2210 u35 35),(R Z6680 u104 104),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u126 Z3207 126),(R Z7508 u82 82),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4902 u63 63) u76 76) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u90 Z1424 90),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2364 62),(R Z6810 u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3595⟩,⟨⟨Z664,(R (R (R Z5234 u63 63) u93 93) u127 127),Z664,Z664⟩,⟨Z1729,(R (R Z6012 u68 68) u104 104),Z1729,Z1729⟩,⟨(R u99 Z2655 99),Z6940,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3879⟩,⟨⟨(R u65 Z851 65),(R (R Z5507 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,Z6328,Z1925,Z1925⟩,⟨(R u52 Z2890 52),(R Z7253 u28 28),(R u52 Z2890 52),(R u52 Z2890 52)⟩,Z4432⟩⟩,⟨⟨⟨Z287,(R (R (R Z4822 u76 76) u93 93) u117 117),Z287,Z287⟩,⟨(R u20 Z1200 20),Z5712,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2243,(R Z6727 u68 68),Z2243,Z2243⟩,⟨Z3337,Z7585,Z3337,Z3337⟩⟩,⟨⟨Z493,Z4981,Z493,Z493⟩,⟨Z1553,(R (R Z5832 u109 109) u117 117),Z1553,Z1553⟩,⟨Z2432,(R (R Z6839 u28 28) u68 68),Z2432,Z2432⟩,Z3710⟩,⟨⟨(R u7 Z707 7),Z5266,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1759,Z6092,Z1759,Z1759⟩,⟨(R u52 (R u20 Z2682 20) 52),Z7049,(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩,(R (R (R Z4048 u63 63) u76 76) u127 127)⟩,⟨⟨(R u20 Z971 20),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1976 u104 104),Z6408,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2948 57),(R (R Z7310 u28 28) u82 82),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5614,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u57 Z2086 57),Z6497,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),Z7435,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4859 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z1317 90),(R Z5748 u117 117),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2269,(R Z6760 u68 68),Z2269,Z2269⟩,⟨Z3439,(R Z7771 u104 104),Z3439,Z3439⟩⟩,⟨⟨Z555,(R Z5013 u109 109),Z555,Z555⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5863 u117 117),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2502 u104 104),Z6888,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3764⟩,⟨⟨Z754,Z5310,Z754,Z754⟩,⟨Z1829,Z6192,Z1829,Z1829⟩,⟨(R u62 Z2783 62),(R Z7128 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩,(R Z4224 u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4734 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1126 u94 94),(R (R Z5662 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2173,Z6572,Z2173,Z2173⟩,⟨(R (R Z3123 u116 116) u122 122),Z7483,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4886 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1368,(R (R Z5773 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2308,(R (R Z6794 u68 68) u82 82),Z2308,Z2308⟩,Z3521⟩,⟨⟨Z625,Z5048,Z625,Z625⟩,⟨(R u65 Z1692 65),(R Z5964 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2572 52),Z6919,(R u52 Z2572 52),(R u52 Z2572 52)⟩,Z3860⟩,⟨⟨Z804,Z5478,Z804,Z804⟩,⟨Z1879,Z6272,Z1879,Z1879⟩,⟨(R Z2850 u63 63),(R Z7204 u82 82),(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z4372 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4772 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),Z5696,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u99 Z2217 99),Z6708,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u126 Z3303 126),(R Z7521 u82 82),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z436,(R Z4929 u109 109),Z436,Z436⟩,⟨Z1458,Z5804,Z1458,Z1458⟩,⟨(R u126 Z2386 126),(R Z6817 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3615⟩,⟨⟨Z679,Z5245,Z679,Z679⟩,⟨Z1743,Z6032,Z1743,Z1743⟩,⟨(R Z2661 u116 116),(R Z6955 u82 82),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z3984 u76 76)⟩,⟨⟨(R Z859 u82 82),(R (R Z5517 u93 93) u117 117),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1934,Z6340,Z1934,Z1934⟩,⟨Z2913,(R Z7278 u104 104),Z2913,Z2913⟩,(R (R Z4468 u63 63) u127 127)⟩⟩,⟨⟨⟨Z294,(R Z4828 u76 76),Z294,Z294⟩,⟨Z1223,(R Z5725 u109 109),Z1223,Z1223⟩,⟨Z2247,(R (R Z6734 u68 68) u82 82),Z2247,Z2247⟩,⟨Z3353,Z7608,Z3353,Z3353⟩⟩,⟨⟨Z517,Z4988,Z517,Z517⟩,⟨Z1565,Z5840,Z1565,Z1565⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6848 u68 68),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3716⟩,⟨⟨(R u7 Z716 7),(R Z5273 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1763,Z6112,Z1763,Z1763⟩,⟨(R u52 (R u20 Z2686 20) 52),Z7059,(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩,Z4072⟩,⟨⟨(R u52 (R u20 Z977 20) 52),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R u7 Z1987 7),(R Z6432 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),(R Z7333 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4672 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1077,Z5632,Z1077,Z1077⟩,⟨(R u121 Z2117 121),(R Z6516 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3058 121),Z7440,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z334,(R Z4865 u76 76),Z334,Z334⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R Z5752 u63 63) u127 127),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2274,(R (R Z6774 u68 68) u104 104),Z2274,Z2274⟩,⟨Z3446,(R Z7788 u104 104),Z3446,Z3446⟩⟩,⟨⟨Z564,Z5018,Z564,Z564⟩,⟨Z1638,(R (R Z5868 u63 63) u127 127),Z1638,Z1638⟩,⟨(R Z2506 u104 104),Z6893,(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3801⟩,⟨⟨Z774,(R (R Z5423 u93 93) u109 109),Z774,Z774⟩,⟨Z1833,(R Z6216 u104 104),Z1833,Z1833⟩,⟨(R u62 Z2790 62),(R Z7147 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4244⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4739 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),Z5666,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2183 u122 122),Z6592,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7492 u82 82),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4891 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1374,Z5777,Z1374,Z1374⟩,⟨Z2320,(R (R (R Z6801 u68 68) u82 82) u104 104),Z2320,Z2320⟩,Z3534⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z5054,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5976 u68 68) u82 82),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6923,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3866⟩,⟨⟨Z808,(R (R Z5493 u63 63) u127 127),Z808,Z808⟩,⟨Z1894,(R Z6296 u82 82),Z1894,Z1894⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7228 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R (R Z4392 u93 93) u109 109)⟩⟩,⟨⟨⟨Z261,(R Z4781 u76 76),Z261,Z261⟩,⟨(R u71 Z1171 71),(R (R Z5701 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u99 Z2223 99),(R Z6716 u68 68),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R Z3315 u127 127),(R Z7538 u82 82),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4965 u63 63) u127 127),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1470,Z5814,Z1470,Z1470⟩,⟨(R u126 Z2393 126),(R (R Z6824 u68 68) u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3620⟩,⟨⟨Z689,Z5252,Z689,Z689⟩,⟨Z1750,(R Z6048 u82 82),Z1750,Z1750⟩,⟨(R u52 Z2671 52),Z6983,(R u52 Z2671 52),(R u52 Z2671 52)⟩,(R Z4004 u76 76)⟩,⟨⟨(R u20 Z926 20),(R Z5536 u93 93),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1955,(R Z6360 u82 82),Z1955,Z1955⟩,⟨(R Z2928 u104 104),Z7294,(R Z2928 u104 104),(R Z2928 u104 104)⟩,(R Z4500 u117 117)⟩⟩,⟨⟨⟨Z298,(R (R (R Z4837 u63 63) u76 76) u127 127),Z298,Z298⟩,⟨(R Z1230 u84 84),Z5733,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2251,(R Z6742 u68 68),Z2251,Z2251⟩,⟨Z3376,Z7654,Z3376,Z3376⟩⟩,⟨⟨Z535,Z4992,Z535,Z535⟩,⟨Z1584,Z5850,Z1584,Z1584⟩,⟨Z2459,(R Z6855 u68 68),Z2459,Z2459⟩,Z3724⟩,⟨⟨(R u7 Z723 7),(R (R Z5288 u109 109) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 Z1796 99),Z6128,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2731,Z7069,Z2731,Z2731⟩,(R Z4092 u109 109)⟩,⟨⟨(R u52 (R u20 Z986 20) 52),Z5588,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6452,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2961 121),(R Z7359 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4588 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4620 u63 63) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1044,(R (R Z5597 u63 63) u127 127),Z1044,Z1044⟩,⟨(R u71 Z2023 71),(R Z6476 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7405 u82 82),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4847 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1235,Z5740,Z1235,Z1235⟩,⟨Z2256,(R (R Z6750 u68 68) u82 82),Z2256,Z2256⟩,⟨Z3386,Z7704,Z3386,Z3386⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z5000,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5856 u63 63) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2477 u64 64),(R (R Z6869 u68 68) u104 104),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3754⟩,⟨⟨(R u71 Z740 71),Z5300,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u99 Z1808 99),Z6168,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2741,Z7078,Z2741,Z2741⟩,Z4116⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4708 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1088,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1088,Z1088⟩,⟨Z2157,Z6532,Z2157,Z2157⟩,⟨Z3104,(R Z7456 u104 104),Z3104,Z3104⟩⟩,⟨⟨(R u7 Z339 7),(R Z4873 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1359,(R (R Z5760 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2285,(R Z6782 u68 68),Z2285,Z2285⟩,Z3470⟩,⟨⟨Z599,(R Z5034 u109 109),Z599,Z599⟩,⟨(R Z1653 u94 94),Z5902,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2535 121),(R Z6903 u82 82),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3833⟩,⟨⟨Z783,Z5452,Z783,Z783⟩,⟨(R u52 Z1838 52),(R Z6240 u82 82),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u126 Z2815 126),Z7176,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4340 u109 109)⟩⟩,⟨⟨⟨Z163,(R Z4744 u76 76),Z163,Z163⟩,⟨(R u7 Z1143 7),(R (R Z5679 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2189,Z6664,Z2189,Z2189⟩,⟨(R u126 Z3198 126),(R Z7501 u82 82),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4898 u76 76) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1391,Z5786,Z1391,Z1391⟩,⟨(R u62 Z2358 62),(R Z6807 u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3589⟩,⟨⟨Z655,(R Z5223 u93 93),Z655,Z655⟩,⟨Z1723,(R Z5996 u68 68),Z1723,Z1723⟩,⟨Z2613,Z6934,Z2613,Z2613⟩,Z3876⟩,⟨⟨(R u1 Z817 1),(R (R Z5502 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6308,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u52 Z2884 52),Z7244,(R u52 Z2884 52),(R u52 Z2884 52)⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨Z269,(R (R Z4815 u76 76) u93 93),Z269,Z269⟩,⟨(R u20 Z1193 20),(R Z5709 u109 109),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u99 Z2233 99),(R Z6723 u68 68),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3322,(R Z7578 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u90 Z485 90),(R Z4977 u93 93),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u62 Z1515 62),(R Z5825 u109 109),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2412,(R Z6835 u68 68),Z2412,Z2412⟩,Z3689⟩,⟨⟨(R Z703 u94 94),Z5262,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1756,Z6068,Z1756,Z1756⟩,⟨(R u52 (R u20 Z2679 20) 52),(R Z7039 u82 82),(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩,(R Z4028 u76 76)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R (R Z5562 u93 93) u109 109) u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1973 u104 104),(R Z6392 u82 82),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2940 57),Z7303,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4532⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4636 u109 109) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1050,(R (R Z5607 u63 63) u127 127),Z1050,Z1050⟩,⟨Z2047,(R Z6493 u28 28),Z2047,Z2047⟩,⟨(R u57 Z3022 57),Z7428,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4854 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5744,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2260,(R (R Z6754 u28 28) u68 68),Z2260,Z2260⟩,⟨Z3425,(R (R Z7743 u28 28) u104 104),Z3425,Z3425⟩⟩,⟨⟨Z550,Z5009,Z550,Z550⟩,⟨Z1609,Z5860,Z1609,Z1609⟩,⟨Z2493,(R Z6878 u68 68),Z2493,Z2493⟩,Z3760⟩,⟨⟨(R u71 Z748 71),(R (R Z5306 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z6184,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u62 Z2777 62),Z7112,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4208⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4724,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1118,Z5656,Z1118,Z1118⟩,⟨Z2163,(R (R Z6552 u28 28) u104 104),Z2163,Z2163⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7479 u104 104),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4883 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1364 u28 28),Z5769,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2293 u76 76),(R Z6789 u68 68),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3503⟩,⟨⟨Z620,Z5040,Z620,Z620⟩,⟨(R Z1658 u94 94),Z5950,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2548 121),(R Z6912 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3854⟩,⟨⟨Z798,Z5464,Z798,Z798⟩,⟨Z1874,Z6252,Z1874,Z1874⟩,⟨Z2825,Z7193,Z2825,Z2825⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4749 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),Z5693,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2212,(R Z6688 u104 104),Z2212,Z2212⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z7512 u28 28) u82 82),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4903 u63 63) u76 76) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 Z1433 90),Z5799,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2365 62),(R (R Z6813 u68 68) u104 104),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3596⟩,⟨⟨Z675,Z5235,Z675,Z675⟩,⟨Z1739,(R Z6016 u68 68),Z1739,Z1739⟩,⟨(R u99 Z2656 99),Z6942,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3881⟩,⟨⟨(R u65 Z853 65),(R (R Z5508 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,(R Z6329 u104 104),Z1928,Z1928⟩,⟨(R u52 Z2891 52),Z7261,(R u52 Z2891 52),(R u52 Z2891 52)⟩,(R Z4440 u109 109)⟩⟩,⟨⟨⟨Z288,(R (R Z4823 u76 76) u93 93),Z288,Z288⟩,⟨Z1210,Z5714,Z1210,Z1210⟩,⟨Z2244,(R Z6731 u68 68),Z2244,Z2244⟩,⟨Z3339,(R Z7588 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z503,Z4982,Z503,Z503⟩,⟨Z1554,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z1554,Z1554⟩,⟨Z2434,(R (R Z6840 u28 28) u68 68),Z2434,Z2434⟩,Z3712⟩,⟨⟨(R u7 Z710 7),(R (R Z5267 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1760,Z6100,Z1760,Z1760⟩,⟨(R u52 Z2683 52),(R Z7054 u82 82),(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z4056⟩,⟨⟨(R u20 Z973 20),(R Z5575 u93 93),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1977,(R Z6412 u28 28),Z1977,Z1977⟩,⟨(R u121 Z2954 121),Z7320,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4552 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4652,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5616 u63 63) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2089 57),Z6499,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),Z7436,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4861 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R Z5749 u63 63) u117 117) u127 127),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2270,(R Z6764 u68 68),Z2270,Z2270⟩,⟨Z3441,Z7772,Z3441,Z3441⟩⟩,⟨⟨Z557,Z5014,Z557,Z557⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R Z5865 u63 63) u117 117) u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2503,Z6889,Z2503,Z2503⟩,Z3778⟩,⟨⟨Z758,(R (R Z5311 u63 63) u127 127),Z758,Z758⟩,⟨(R u52 Z1830 52),(R Z6196 u28 28),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u62 Z2786 62),Z7137,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z4228⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4736 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5663,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2175,Z6580,Z2175,Z2175⟩,⟨Z3124,(R Z7489 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u71 Z368 71),(R Z4887 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1369,Z5774,Z1369,Z1369⟩,⟨Z2310,(R (R Z6795 u68 68) u82 82),Z2310,Z2310⟩,Z3524⟩,⟨⟨Z626,(R (R Z5050 u63 63) u127 127),Z626,Z626⟩,⟨(R u65 Z1694 65),(R Z5968 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2576 52),Z6920,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3861⟩,⟨⟨(R Z805 u76 76),(R (R Z5480 u63 63) u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1885,(R Z6276 u104 104),Z1885,Z1885⟩,⟨Z2857,(R Z7211 u82 82),Z2857,Z2857⟩,(R Z4380 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4774 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5697 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u99 Z2220 99),(R Z6713 u68 68),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u126 Z3304 126),(R (R Z7522 u28 28) u82 82),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z440,Z4935,Z440,Z440⟩,⟨Z1459,(R (R Z5806 u63 63) u127 127),Z1459,Z1459⟩,⟨(R u126 Z2388 126),(R Z6818 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3616⟩,⟨⟨Z680,(R (R Z5246 u63 63) u127 127),Z680,Z680⟩,⟨Z1744,Z6036,Z1744,Z1744⟩,⟨(R u52 Z2667 52),(R Z6972 u28 28),(R u52 Z2667 52),(R u52 Z2667 52)⟩,(R Z3992 u76 76)⟩,⟨⟨(R u20 Z877 20),(R Z5519 u93 93),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1937,Z6348,Z1937,Z1937⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7283 u104 104),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩,Z4472⟩⟩,⟨⟨⟨Z295,(R Z4829 u76 76),Z295,Z295⟩,⟨Z1224,(R Z5726 u109 109),Z1224,Z1224⟩,⟨Z2248,(R Z6735 u68 68),Z2248,Z2248⟩,⟨Z3372,(R Z7623 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z518,Z4989,Z518,Z518⟩,⟨(R Z1577 u63 63),(R (R Z5842 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2452 u127 127),(R (R Z6851 u68 68) u104 104),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3718⟩,⟨⟨(R u7 Z719 7),Z5274,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1764,Z6120,Z1764,Z1764⟩,⟨Z2722,Z7062,Z2722,Z2722⟩,Z4080⟩,⟨⟨(R u52 (R u20 Z980 20) 52),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R u7 Z1992 7),Z6436,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2958 121),Z7334,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4680 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1079,Z5635,Z1079,Z1079⟩,⟨(R u121 Z2119 121),Z6517,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),Z7443,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4866 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,Z5754,Z1341,Z1341⟩,⟨Z2276,(R Z6775 u68 68),Z2276,Z2276⟩,⟨Z3454,Z7791,Z3454,Z3454⟩⟩,⟨⟨(R Z569 u28 28),Z5019,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1640,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1640,Z1640⟩,⟨Z2507,Z6895,Z2507,Z2507⟩,Z3806⟩,⟨⟨Z777,(R (R Z5427 u93 93) u117 117),Z777,Z777⟩,⟨(R u52 Z1834 52),Z6220,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u62 Z2792 62),(R Z7158 u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4248⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4740 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),Z5670,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2185 u122 122),Z6600,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u62 Z3193 62),(R (R Z7496 u82 82) u104 104),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4892 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1376,(R (R Z5778 u63 63) u127 127),Z1376,Z1376⟩,⟨Z2348,(R (R Z6802 u68 68) u82 82),Z2348,Z2348⟩,Z3572⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z5055 u63 63) u127 127),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5980 u68 68),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R (R Z2608 u82 82) u116 116) u122 122),Z6926,(R (R (R Z2608 u82 82) u116 116) u122 122),(R (R (R Z2608 u82 82) u116 116) u122 122)⟩,Z3868⟩,⟨⟨(R Z809 u76 76),Z5494,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1895,Z6300,Z1895,Z1895⟩,⟨(R (R Z2875 u117 117) u127 127),Z7232,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R Z4396 u93 93)⟩⟩,⟨⟨⟨Z263,(R (R (R Z4783 u63 63) u76 76) u127 127),Z263,Z263⟩,⟨(R u71 Z1172 71),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u99 Z2224 99),(R (R Z6717 u68 68) u82 82),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3318,(R (R Z7557 u82 82) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z473,(R Z4966 u93 93),Z473,Z473⟩,⟨Z1472,(R (R Z5815 u63 63) u127 127),Z1472,Z1472⟩,⟨(R u126 Z2394 126),(R Z6825 u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3663⟩,⟨⟨Z691,Z5253,Z691,Z691⟩,⟨Z1752,Z6052,Z1752,Z1752⟩,⟨(R u52 (R u20 Z2673 20) 52),Z6988,(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩,(R Z4008 u76 76)⟩,⟨⟨Z943,(R (R (R Z5541 u63 63) u93 93) u127 127),Z943,Z943⟩,⟨Z1956,(R (R Z6364 u28 28) u82 82),Z1956,Z1956⟩,⟨(R (R Z2929 u104 104) u116 116),Z7295,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩,Z4504⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4839 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1231 u84 84),Z5735,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2252,(R Z6744 u68 68),Z2252,Z2252⟩,⟨Z3378,Z7661,Z3378,Z3378⟩⟩,⟨⟨Z538,Z4993,Z538,Z538⟩,⟨Z1585,(R (R Z5851 u63 63) u127 127),Z1585,Z1585⟩,⟨Z2461,(R Z6857 u68 68),Z2461,Z2461⟩,Z3733⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u99 Z1797 99),(R Z6132 u28 28),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2732,Z7070,Z2732,Z2732⟩,Z4096⟩,⟨⟨(R u52 (R u20 Z989 20) 52),Z5589,(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨(R u71 Z2018 71),(R Z6456 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),(R Z7372 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4592 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28184 ok28184)
