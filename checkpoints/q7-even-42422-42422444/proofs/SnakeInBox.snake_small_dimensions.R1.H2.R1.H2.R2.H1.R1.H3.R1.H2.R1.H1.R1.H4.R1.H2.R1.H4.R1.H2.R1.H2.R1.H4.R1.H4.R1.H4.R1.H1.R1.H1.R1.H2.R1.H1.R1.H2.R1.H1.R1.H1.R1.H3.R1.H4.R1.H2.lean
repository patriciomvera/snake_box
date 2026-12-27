import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s31575 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391869) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 123159932829786) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921869) (lf 5682263782215928414216) (lf 44535388921869) (lf 44535388921869)) (node (lf 136355080077512) (lf 7674638256163890004000) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1155211) (lf 94567329038380) (lf 1155211) (lf 1155211)) (node (lf 1062944631225090188) (lf 1116987273641803820) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1008921229187940496) (lf 882780298453483528) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8121147479) (lf 8781559999676346351658) (lf 8121147479) (lf 8121147479))) (node (node (lf 14027071633) (lf 105563585773596) (lf 14027071633) (lf 14027071633)) (node (lf 16711622839) (lf 1008911876761583680) (lf 16711622839) (lf 16711622839)) (node (lf 6510321741) (lf 7010555458514021908492) (lf 6510321741) (lf 6510321741)) (lf 3244303)) (node (node (lf 85837127537679366701088780) (lf 8486511165991677591580) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15369543875) (lf 9150566962934502342742) (lf 15369543875) (lf 15369543875)) (node (lf 15504007363) (lf 828750302432985110) (lf 15504007363) (lf 15504007363)) (lf 3244363))) (node (node (node (lf 1204363) (lf 10469212171) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 15435956326) (lf 1368103) (lf 1368103)) (node (lf 121510062301325) (lf 6124994647185017716744) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693613) (lf 8191237162221244547104) (lf 7315693613) (lf 7315693613))) (node (node (lf 112711552835717) (lf 105562176880704) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040468655) (lf 9150485880549023481910) (lf 16040468655) (lf 16040468655)) (node (lf 14765670596) (lf 5903624713299868942348) (lf 14765670596) (lf 14765670596)) (node (lf 141303956300009) (lf 936853188446388286) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10537312403) (lf 8412490002516081475612) (lf 10537312403) (lf 10537312403)) (node (lf 4362592287) (lf 963880278936961096) (lf 4362592287) (lf 4362592287)) (node (lf 6510338135) (lf 1044912086343794700) (lf 6510338135) (lf 6510338135)) (lf 3490077)) (node (node (lf 1302559) (lf 123156845821996) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768226848774) (lf 1008926170815397978) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130307497435301) (lf 828759098526138390) (lf 130307497435301) (lf 130307497435301)) (lf 3539291))) (node (node (node (lf 4630814725) (lf 12214919222) (lf 4630814725) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 9150449846254446313516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 7231844327605877866504) (lf 7449731147) (lf 7449731147)) (node (lf 16040902862) (lf 7231979450987862016036) (lf 16040902862) (lf 16040902862))) (node (node (lf 1302673) (lf 112157702848523) (lf 1302673) (lf 1302673)) (node (lf 106114751766673) (lf 1008906379606097974) (lf 106114751766673) (lf 106114751766673)) (node (lf 135254830145686) (lf 6493929530858903093260) (lf 135254830145686) (lf 135254830145686)) (node (lf 1941725) (lf 1071984267011932264) (lf 1941725) (lf 1941725))) (node (node (lf 963870386419851398) (lf 8412580074508629049372) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106115691389105) (lf 109958679838792) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008928926708908190) (lf 6125012668180596998164) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3375405)) (node (node (lf 12819095707) (lf 112163071557696) (lf 12819095707) (lf 12819095707)) (node (lf 7047028805) (lf 123152819372128) (lf 7047028805) (lf 7047028805)) (node (lf 131407277777063) (lf 8191210135125922136086) (lf 131407277777063) (lf 131407277777063)) (lf 3457383))) (node (node (node (lf 1122439) (lf 15435874315) (lf 1122439) (lf 1122439)) (node (lf 90673421238059478307651596) (lf 963864885371519020) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62128917192777) (lf 7674611221371986198536) (lf 62128917192777) (lf 62128917192777)) (node (lf 958547) (lf 1071957877524906022) (lf 958547) (lf 958547))) (node (node (lf 3288473613) (lf 119853881704459) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 8265060184905422045248) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12765561280206010400794) (lf 6272613637970259607564) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3350935) (lf 8560289163674697580624) (lf 3350935) (lf 3350935))) (node (node (lf 10537361555) (lf 918820093004709916) (lf 10537361555) (lf 10537361555)) (node (lf 5033746499) (lf 1008918474234003532) (lf 5033746499) (lf 5033746499)) (node (lf 141302345490593) (lf 7010555462912068419604) (lf 141302345490593) (lf 141302345490593)) (lf 3408193)) (node (node (lf 123705863938193) (lf 13422690376) (lf 123705863938193) (lf 123705863938193)) (node (lf 1044949476249731208) (lf 101166881873968) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 66527500755017) (lf 720660607472500762) (lf 66527500755017) (lf 66527500755017)) (lf 3441009)))) (node (node (node (node (lf 286731) (lf 3506557) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 14630649946) (lf 1351717) (lf 1351717)) (node (lf 100344827939109294114947084) (lf 6493920521460625080328) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13355938164705535279146) (lf 855785095008075808) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1155085) (lf 963870384875814966) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 7896071254737473241142) (lf 3288719399) (lf 3288719399)) (node (lf 1794259) (lf 8560172030501967134728) (lf 1794259) (lf 1794259)) (node (lf 974903) (lf 7231979457584931782704) (lf 974903) (lf 974903))) (node (node (lf 1543675923) (lf 119857237147676) (lf 1543675923) (lf 1543675923)) (node (lf 12819194011) (lf 1026926275271098432) (lf 12819194011) (lf 12819194011)) (node (lf 1810651) (lf 855785093665898508) (lf 1810651) (lf 1810651)) (lf 3211543)) (node (node (lf 85837127663781805736230924) (lf 8486529180390187106332) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15369576645) (lf 1008923971792142422) (lf 15369576645) (lf 15369576645)) (node (lf 57731139018789) (lf 8191075027137100775446) (lf 57731139018789) (lf 57731139018789)) (lf 3457357))) (node (node (node (lf 1597587) (lf 864776894657298443) (lf 1597587) (lf 1597587)) (node (lf 10847144912193109417990) (lf 16643981424) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8117504253868195217548) (lf 7010438362724686807048) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906480301) (lf 1044923081460072480) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046280383705464964) (lf 963880280748900424) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 918834386655871030) (lf 12819226791) (lf 12819226791)) (node (lf 14765555860) (lf 6493920523659648335884) (lf 14765555860) (lf 14765555860)) (node (lf 140754200477928) (lf 107764488126532) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1286293) (lf 9150359765465805717532) (lf 1286293) (lf 1286293)) (node (lf 12953575583) (lf 981894677043822664) (lf 12953575583) (lf 12953575583)) (node (lf 6376054815) (lf 8781650055176219508748) (lf 6376054815) (lf 6376054815)) (lf 3277089)) (node (node (lf 6375612447) (lf 11543642156) (lf 6375612447) (lf 6375612447)) (node (lf 4899528773) (lf 1026940569324912730) (lf 4899528773) (lf 4899528773)) (node (lf 1062975421309026468) (lf 7674638250666331865110) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3490145))) (node (node (node (lf 13221568645) (lf 12886007872) (lf 13221568645) (lf 13221568645)) (node (lf 11611234467) (lf 900814490588217388) (lf 11611234467) (lf 11611234467)) (node (lf 14027448523) (lf 8560009900915381501960) (lf 14027448523) (lf 14027448523)) (node (lf 131407076245678) (lf 1044925280483328036) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433739) (lf 1008923973335646294) (lf 1433739) (lf 1433739)) (node (lf 864788446912544912) (lf 1026920778115612726) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8120885321) (lf 7674521151578461880332) (lf 8120885321) (lf 8120885321)) (node (lf 210014640652350) (lf 936856480001867844) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 188437) (lf 9150449837458353291292) (lf 188437) (lf 188437)) (node (lf 141300197744801) (lf 8265105227498765598796) (lf 141300197744801) (lf 141300197744801)) (node (lf 6510338141) (lf 6125039689778361270292) (lf 6510338141) (lf 6510338141)) (lf 3178801)) (node (node (lf 14966841503) (lf 125357211287616) (lf 14966841503) (lf 14966841503)) (node (lf 5436416009) (lf 125351842627684) (lf 5436416009) (lf 5436416009)) (node (lf 1108016365787996386) (lf 936831191234428950) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3391851))) (node (node (node (lf 9740205138888510980100) (lf 1138800) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390292621) (lf 8412697176895033917484) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858317001) (lf 7674638242969750470664) (lf 114912858317001) (lf 114912858317001)) (node (lf 811091) (lf 8560145025396877279270) (lf 811091) (lf 811091))) (node (node (lf 5435957257) (lf 123152819290123) (lf 5435957257) (lf 5435957257)) (node (lf 101717107859607) (lf 9150503900445091135552) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066907) (lf 720652910891106316) (lf 122610245066907) (lf 122610245066907)) (lf 3211529)) (node (node (lf 14698143899) (lf 8265105201110486532124) (lf 14698143899) (lf 14698143899)) (node (lf 14161633475) (lf 1026932872743518284) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976714698912) (lf 7231979442191768993812) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3522881)) (node (node (lf 1008894837821505680) (lf 123158993305676) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 99740291233317385788735498) (lf 5534653800828964536328) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642313) (lf 828759098794573850) (lf 66528037642313) (lf 66528037642313)) (lf 3359091)))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 11611185315) (lf 15033253984) (lf 11611185315) (lf 11611185315)) (node (lf 130306155323595) (lf 7453151213295266594824) (lf 130306155323595) (lf 130306155323595)) (node (lf 7584194667) (lf 936849888300892192) (lf 7584194667) (lf 7584194667))) (node (node (lf 81000833945388945089052676) (lf 1116992772206690358) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243499) (lf 8486367065097252634678) (lf 4228243499) (lf 4228243499)) (node (lf 14430134467) (lf 1044909887320539144) (lf 14430134467) (lf 14430134467)) (node (lf 16712130775) (lf 882802288686039088) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403094675) (lf 10469851164) (lf 10403094675) (lf 10403094675)) (node (lf 1392794) (lf 7896125307828606435400) (lf 1392794) (lf 1392794)) (node (lf 15101305037) (lf 999900281742016524) (lf 15101305037) (lf 15101305037)) (lf 3195163)) (node (node (lf 88521223348365) (lf 1116978477548781596) (lf 88521223348365) (lf 88521223348365)) (node (lf 13758931077) (lf 1035945569153761366) (lf 13758931077) (lf 13758931077)) (node (lf 107598678076771388835266596) (lf 6493992586751244533782) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244369))) (node (node (node (lf 872488965) (lf 963856091493089308) (lf 872488965) (lf 872488965)) (node (lf 127005875364007) (lf 7379562415175108132908) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707854109071898083468) (lf 7674521149379438624776) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211051) (lf 8560226086891635212320) (lf 7584211051) (lf 7584211051))) (node (node (lf 385035) (lf 981896874993221643) (lf 385035) (lf 385035)) (node (lf 1450033) (lf 8265105215404137693238) (lf 1450033) (lf 1450033)) (node (lf 5839052823) (lf 666609715362562060) (lf 5839052823) (lf 5839052823)) (node (lf 140754200363192) (lf 114361557975110) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 5838921751) (lf 8264961085922410414108) (lf 5838921751) (lf 5838921751)) (node (lf 12819292319) (lf 9150593976835685220424) (lf 12819292319) (lf 12819292319)) (node (lf 123710025195679) (lf 6493929535256949604372) (lf 123710025195679) (lf 123710025195679)) (lf 3227943)) (node (node (lf 4228112407) (lf 117659958689846) (lf 4228112407) (lf 4228112407)) (node (lf 57729796874311) (lf 119854284488794) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029942616103) (lf 855785094336987158) (lf 61029942616103) (lf 61029942616103)) (lf 3391845))) (node (node (node (lf 11074183301) (lf 13691314252) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 8265060173910305767468) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 7010501413119470108680) (lf 16040714443) (lf 16040714443)) (node (lf 62129856716849) (lf 7010555472807673069606) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695879) (lf 117656804786262) (lf 1695879) (lf 1695879)) (node (lf 1507492) (lf 7527172407557188288576) (lf 1507492) (lf 1507492)) (node (lf 991329) (lf 6272586616372495335436) (lf 991329) (lf 991329)) (node (lf 17249018049) (lf 1044946171204288582) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214764553) (lf 8265042150715703230492) (lf 2214764553) (lf 2214764553)) (node (lf 869299194036617376) (lf 9150548943038434689100) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 53332689952801) (lf 720657308937617428) (lf 53332689952801) (lf 53332689952801)) (lf 3309873)) (node (node (lf 6509830173) (lf 136352327729216) (lf 6509830173) (lf 6509830173)) (node (lf 114912455598217) (lf 1117019159479058534) (lf 114912455598217) (lf 114912455598217)) (node (lf 1108016365787996326) (lf 8560199059796312801302) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3539307))) (node (node (node (lf 109960357789828) (lf 963864887317676076) (lf 109960357789828) (lf 109960357789828)) (node (lf 130303739125901) (lf 8412724198492798189612) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724066449) (lf 882806691161735176) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023635) (lf 8781559997477323096102) (lf 2023635) (lf 2023635))) (node (node (lf 9731940489) (lf 126453166194790) (lf 9731940489) (lf 9731940489)) (node (lf 135802505322647) (lf 963875880487796800) (lf 135802505322647) (lf 135802505322647)) (node (lf 999920078253867162) (lf 8560027917512914272268) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178765)) (node (node (lf 18143888236565) (lf 9150548916650155622428) (lf 18143888236565) (lf 18143888236565)) (node (lf 55530505183301) (lf 112157703094348) (lf 55530505183301) (lf 55530505183301)) (node (lf 1153045214430625952) (lf 909808493555925012) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3162439)) (node (node (lf 1008911880453062800) (lf 13691125836) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8043708269824413548682) (lf 6272523563778688778248) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 128108608659657) (lf 6494001599448057430048) (lf 128108608659657) (lf 128108608659657)) (lf 3408249)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (node (lf 15369347237) (lf 15301689444) (lf 15369347237) (lf 15369347237)) (node (lf 112713566560397) (lf 8781316786604770230280) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194661) (lf 7674701306558673305632) (lf 7584194661) (lf 7584194661))) (node (node (lf 112710479126669) (lf 981890277923356683) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449600047) (lf 7896107283534492270646) (lf 7449600047) (lf 7449600047)) (node (lf 14832787653) (lf 8781650052977196253192) (lf 14832787653) (lf 14832787653)) (node (lf 16577650871) (lf 8560289146082511536176) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 7379472334386467536924) (lf 14161240211) (lf 14161240211)) (node (lf 4094009373) (lf 9150503904843137646664) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 7453340366678639755276) (lf 14832738461) (lf 14832738461)) (lf 3375389)) (node (node (lf 990879889489084564) (lf 109962706092076) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 56630687899719) (lf 1117010363386036310) (lf 56630687899719) (lf 56630687899719)) (node (lf 125909316706469) (lf 747680006213517334) (lf 125909316706469) (lf 125909316706469)) (lf 3391835))) (node (node (node (lf 1409392645) (lf 85769020735499) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531652230) (lf 8412580083304722071596) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6376005711) (lf 5903651732698609958920) (lf 6376005711) (lf 6376005711)) (node (lf 7449960551) (lf 8781695102167609573408) (lf 7449960551) (lf 7449960551))) (node (node (lf 647215) (lf 1026932874287022156) (lf 647215) (lf 647215)) (node (lf 11216124826914795126800) (lf 8412697182392592056374) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 135254830145746) (lf 8559955859918876213260) (lf 135254830145746) (lf 135254830145746)) (node (lf 761917) (lf 936859785516154954) (lf 761917) (lf 761917))) (node (node (lf 118209782210711) (lf 7527136358968959959068) (lf 118209782210711) (lf 118209782210711)) (node (lf 1441187619047702576) (lf 9150611991234194735176) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 122610245099679) (lf 7453160227091591118868) (lf 122610245099679) (lf 122610245099679)) (lf 3195179)) (node (node (lf 10805829783) (lf 12214681654) (lf 10805829783) (lf 10805829783)) (node (lf 57729259986953) (lf 1026943867859796064) (lf 57729259986953) (lf 57729259986953)) (node (lf 108203214782563847118798886) (lf 7231979443291280621590) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539301))) (node (node (node (lf 73735) (lf 14630871130) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 9150503889449974857772) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434569) (lf 7231871349203642138632) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488510795824) (lf 909828290939273254) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7600842271574581133446) (lf 1008926169741606923) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12349374612) (lf 8486403099391829803072) (lf 12349374612) (lf 12349374612)) (node (lf 52232909840411) (lf 7453178237092054122508) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195139) (lf 1071971067906097222) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 7896125283639350624284) (lf 1269787) (lf 1269787)) (node (lf 1153027619828400288) (lf 981896876469731404) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 123710025212113) (lf 7010501419716539875348) (lf 123710025212113) (lf 123710025212113)) (lf 3277119)) (node (node (lf 106113677910173) (lf 123158724870216) (lf 106113677910173) (lf 106113677910173)) (node (lf 114362699776136) (lf 999876090942701580) (lf 114362699776136) (lf 114362699776136)) (node (lf 66527500755045) (lf 6125039693076896153626) (lf 66527500755045) (lf 66527500755045)) (lf 3309935))) (node (node (node (lf 106507) (lf 1026915279751708683) (lf 106507) (lf 106507)) (node (lf 130303739076749) (lf 1026915280154820652) (lf 130303739076749) (lf 130303739076749)) (node (lf 8265082710607389065360) (lf 999900281473581064) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 958565) (lf 8560081977201117233194) (lf 958565) (lf 958565))) (node (node (lf 10805715081) (lf 136348502524016) (lf 10805715081) (lf 10805715081)) (node (lf 1107989974287310998) (lf 981890278997311552) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1810525) (lf 8560036924712169029644) (lf 1810525) (lf 1810525)) (lf 3293453)) (node (node (lf 33537319477261) (lf 981870487788011548) (lf 33537319477261) (lf 33537319477261)) (node (lf 13490495683) (lf 8412697199984778100822) (lf 13490495683) (lf 13490495683)) (node (lf 7181492323) (lf 8191291198819703324692) (lf 7181492323) (lf 7181492323)) (lf 3293511)) (node (node (lf 2886000675) (lf 126458199326806) (lf 2886000675) (lf 2886000675)) (node (lf 981897982089117834) (lf 7453115184498247565320) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136355080093924) (lf 7453250305681208459296) (lf 136355080093924) (lf 136355080093924)) (lf 3539321))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 125358956118106) (lf 15235080355) (lf 15235080355)) (node (lf 51132458688581) (lf 5903624711100845686792) (lf 51132458688581) (lf 51132458688581)) (node (lf 61030076604459) (lf 8191147090228696973344) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1269899) (lf 1116987274648551468) (lf 1269899) (lf 1269899)) (node (lf 1062946280693858444) (lf 1116987273641852972) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728595) (lf 7453367386077380771848) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 8781695107665167712298) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027202705) (lf 109961632350236) (lf 14027202705) (lf 14027202705)) (node (lf 136902151184567) (lf 1008911877164236864) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321693) (lf 792710504929165324) (lf 6510321693) (lf 6510321693)) (lf 3260687)) (node (node (lf 85837127663781805736280084) (lf 1008892085552283676) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13758963909) (lf 8412724221582542372950) (lf 13758963909) (lf 13758963909)) (node (lf 15504007331) (lf 7010483406417541988374) (lf 15504007331) (lf 15504007331)) (lf 3342667))) (node (node (node (lf 1335435) (lf 774704906874748956) (lf 1335435) (lf 1335435)) (node (lf 10846928735012479320070) (lf 136354877866086) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130306155323533) (lf 6272568599774962565128) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315497005) (lf 8560172043696106668064) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552966797) (lf 105560632983563) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745452199) (lf 7896125297933001785398) (lf 11745452199) (lf 11745452199)) (node (lf 14765670548) (lf 6051198665889813790732) (lf 14765670548) (lf 14765670548)) (node (lf 141303956299961) (lf 999903583229689918) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1220755) (lf 8486276978811053899804) (lf 1220755) (lf 1220755)) (node (lf 11732417495893667069982) (lf 9150548940839411433544) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690001951) (lf 7674755338759085572108) (lf 53332690001951) (lf 53332690001951)) (lf 3522845)) (node (node (lf 2214846491) (lf 125355869110316) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821735768159698950) (lf 9150593986731289870426) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1062977070778040516) (lf 7010555464011580047382) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3277151))) (node (node (node (lf 9463472261) (lf 12214255627) (lf 9463472261) (lf 9463472261)) (node (lf 10994736874783114616842) (lf 7527172396562072010796) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 6375989319) (lf 720650711867850760) (lf 6375989319) (lf 6375989319)) (node (lf 16040902830) (lf 855774093852000292) (lf 16040902830) (lf 16040902830))) (node (node (lf 1433745) (lf 1117004867103031372) (lf 1433745) (lf 1433745)) (node (lf 864788446912544912) (lf 9150593966940080570422) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1108007568553951382) (lf 828744804203675660) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17181802716) (lf 936853181466984510) (lf 17181802716) (lf 17181802716))) (node (node (lf 7896026205551422750854) (lf 8486367050803601473564) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115691389089) (lf 1117002666804592712) (lf 106115691389089) (lf 106115691389089)) (node (lf 1008928926440472734) (lf 828747003763834900) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3391789)) (node (node (lf 14966579355) (lf 117660629778496) (lf 14966579355) (lf 14966579355)) (node (lf 4899512329) (lf 1117015860944175200) (lf 4899512329) (lf 4899512329)) (node (lf 135805324288167) (lf 8560145016600784257046) (lf 135805324288167) (lf 135805324288167)) (lf 3228009))) (node (node (node (lf 1237127) (lf 1106026) (lf 1237127) (lf 1237127)) (node (lf 90673421238057828838834188) (lf 963864885774172204) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 101553310987325458780586000) (lf 828759097586614280) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958515) (lf 7231979452087373643814) (lf 958515) (lf 958515))) (node (node (lf 5435957261) (lf 119854284357643) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091751) (lf 8412634137495366893632) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287405265141786) (lf 6493974566855176880140) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3482023) (lf 8781695128555888640080) (lf 3482023) (lf 3482023))) (node (node (lf 120407060603027) (lf 918820093407363100) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624713411) (lf 9150593979034708475980) (lf 13624713411) (lf 13624713411)) (node (lf 123709890896033) (lf 792714902975676436) (lf 123709890896033) (lf 123709890896033)) (lf 3440961)) (node (node (lf 123708011454621) (lf 136352864600136) (lf 123708011454621) (lf 123708011454621)) (node (lf 1663051) (lf 122058139672670) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 8560009910810986151962) (lf 66528037642341) (lf 66528037642341)) (lf 3457393)))) (node (node (node (node (lf 548875) (lf 3539325) (lf 548875) (lf 548875)) (node (lf 1315075282931302404) (lf 136354072559706) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 100344827939107644646129676) (lf 828743704423596040) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13355929156955920744490) (lf 882806692772347936) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 42334217674757) (lf 981884780365135883) (lf 42334217674757) (lf 42334217674757)) (node (lf 4228259887) (lf 8043645207327418089526) (lf 4228259887) (lf 4228259887)) (node (lf 1728707) (lf 909801896486158344) (lf 1728707) (lf 1728707)) (node (lf 7986798679) (lf 855780690921766960) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812111379) (lf 123155772080156) (lf 1812111379) (lf 1812111379)) (node (lf 1556650) (lf 1026926275673751616) (lf 1556650) (lf 1556650)) (node (lf 14832853197) (lf 882806691430170636) (lf 14832853197) (lf 14832853197)) (lf 3227927)) (node (node (lf 88521223397525) (lf 1026906484061798428) (lf 88521223397525) (lf 88521223397525)) (node (lf 13490495621) (lf 9150593984532266614870) (lf 13490495621) (lf 13490495621)) (node (lf 107598678076773038304280644) (lf 8560009908611962896406) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490125))) (node (node (node (lf 1597603) (lf 918820090991050763) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 7896026213243641315372) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707800064226900869260) (lf 7231799291609604079624) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307430383788) (lf 1071944679626948640) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 7527046286980976582794) (lf 1008916276754251848) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040452263) (lf 918834387058524214) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 828743704692031500) (lf 1761367) (lf 1761367)) (node (lf 1153058410315186360) (lf 909834889216999492) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1220741) (lf 7379517370382741323804) (lf 1220741) (lf 1220741)) (node (lf 106115691372719) (lf 9150566955237920948296) (lf 106115691372719) (lf 106115691372719)) (node (lf 105784551419033653416149022) (lf 8781695091172493295628) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195173)) (node (node (lf 2080595991) (lf 136350985551916) (lf 2080595991) (lf 2080595991)) (node (lf 57729259987013) (lf 9150612001129799385178) (lf 57729259987013) (lf 57729259987013)) (node (lf 1062977070777794724) (lf 8191147084731138834454) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 12885426187) (lf 10000375941) (lf 10000375941)) (node (lf 11745452195) (lf 900814490990870572) (lf 11745452195) (lf 11745452195)) (node (lf 14966989007) (lf 8781370829800298774536) (lf 14966989007) (lf 14966989007)) (node (lf 131407076245678) (lf 8781695104366632828964) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695883) (lf 1008923970718318603) (lf 1695883) (lf 1695883)) (node (lf 105564995960976) (lf 1035927976967716918) (lf 105564995960976) (lf 105564995960976)) (node (lf 712777) (lf 8191029985643268849676) (lf 712777) (lf 712777)) (node (lf 210014640521278) (lf 999906875724578884) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 2214780937) (lf 7527172387765978988572) (lf 2214780937) (lf 2214780937)) (node (lf 106115288670369) (lf 8412679180088710447180) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690051153) (lf 6493974571253223391252) (lf 53332690051153) (lf 53332690051153)) (lf 3211569)) (node (node (lf 1318945) (lf 126456722931776) (lf 1318945) (lf 1318945)) (node (lf 57729796874249) (lf 1117018059967381604) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266394278) (lf 999881586957139990) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3441003))) (node (node (node (lf 79174032212100) (lf 16644104312) (lf 79174032212100) (lf 79174032212100)) (node (lf 130304007577771) (lf 8486484153190006341676) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085573325) (lf 8191147077034557440008) (lf 123709085573325) (lf 123709085573325)) (node (lf 679987) (lf 909818389160575014) (lf 679987) (lf 679987))) (node (node (lf 3288604689) (lf 1117015861950873696) (lf 3288604689) (lf 3288604689)) (node (lf 135802102669479) (lf 8043744292016778559552) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245001371) (lf 7453205258689818394636) (lf 122610245001371) (lf 122610245001371)) (lf 3227913)) (node (node (lf 14698111123) (lf 8412679153700431380508) (lf 14698111123) (lf 14698111123)) (node (lf 15235375299) (lf 9150611993433217990732) (lf 15235375299) (lf 15235375299)) (node (lf 1153045214564941984) (lf 855765297758978068) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3547567)) (node (node (lf 1008911880453079196) (lf 125358016593996) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 120410416455883) (lf 5682227753418909384712) (lf 120410416455883) (lf 120410416455883)) (node (lf 13282160193960349040712) (lf 7674584212968361459744) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3424627)))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 15033303136) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912724082829) (lf 7674512142180183867400) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742821) (lf 999900283084193824) (lf 7315742821) (lf 7315742821))) (node (node (lf 81000834017446539126980612) (lf 918839882200645643) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 864791191127326774) (lf 7449468971) (lf 7449468971)) (node (lf 14430134419) (lf 1071931485487415304) (lf 14430134419) (lf 14430134419)) (node (lf 16712130743) (lf 999895880608301104) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161191059) (lf 10469900316) (lf 14161191059) (lf 14161191059)) (node (lf 12752076954) (lf 8043699260418551283784) (lf 12752076954) (lf 12752076954)) (node (lf 15101304989) (lf 1044936278015803404) (lf 15101304989) (lf 15101304989)) (lf 3244315)) (node (node (lf 121506840682645) (lf 1116978477548830748) (lf 121506840682645) (lf 121506840682645)) (node (lf 125907840311429) (lf 1035945569556414550) (lf 125907840311429) (lf 125907840311429)) (node (lf 107598678076773038304034852) (lf 7010501420816051503126) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3293521))) (node (node (node (lf 1409359877) (lf 981870486713761803) (lf 1409359877) (lf 1409359877)) (node (lf 819750800901554310) (lf 7527136367765052981292) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695823) (lf 8191029983444245594120) (lf 1695823) (lf 1695823)) (node (lf 62129856929871) (lf 8781587015776552484896) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 385031) (lf 981896878281670732) (lf 385031) (lf 385031)) (node (lf 62126769446957) (lf 8412679167994082541622) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641372183) (lf 7453151215494289850380) (lf 52232641372183) (lf 52232641372183)) (node (lf 958525) (lf 122058139484230) (lf 958525) (lf 958525))) (node (node (lf 84023517546408279781031942) (lf 8412535038512355262492) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 864796144030826654) (lf 8486529204579442917448) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025162959) (lf 828744804740546580) (lf 123710025162959) (lf 123710025162959)) (lf 3309863)) (node (node (lf 6375596055) (lf 119858981978166) (lf 6375596055) (lf 6375596055)) (node (lf 44535120453641) (lf 1117012562409242714) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273252903) (lf 101165136658454) (lf 57731273252903) (lf 57731273252903)) (lf 3424613))) (node (node (node (lf 13221666949) (lf 13691347020) (lf 13221666949) (lf 13221666949)) (node (lf 33538393350187) (lf 8412634126500250615852) (lf 33538393350187) (lf 33538393350187)) (node (lf 16040845519) (lf 7231862342004387381256) (lf 16040845519) (lf 16040845519)) (node (lf 62129454063665) (lf 855785095410728998) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1433759) (lf 117655261069323) (lf 1433759) (lf 1433759)) (node (lf 1507476) (lf 7896107289032050409536) (lf 1507476) (lf 1507476)) (node (lf 991305) (lf 828747003226963980) (lf 991305) (lf 991305)) (node (lf 17248821441) (lf 1071967769371164742) (lf 17248821441) (lf 17248821441))) (node (node (lf 270357) (lf 900805694495195164) (lf 270357) (lf 270357)) (node (lf 1153027620231119024) (lf 8265123241897275113548) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 53332555735073) (lf 7453205263087864905748) (lf 53332555735073) (lf 53332555735073)) (lf 3326257)) (node (node (lf 53330676293661) (lf 112163608428616) (lf 53330676293661) (lf 53330676293661)) (node (lf 128106595131529) (lf 136347495825514) (lf 128106595131529) (lf 128106595131529)) (node (lf 1108016365720846502) (lf 8560226081394077073430) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3162479))) (node (node (node (lf 109960827576454) (lf 963864884028997643) (lf 109960827576454) (lf 109960827576454)) (node (lf 97318390243469) (lf 1008900881645305900) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085556881) (lf 101164197134344) (lf 123709085556881) (lf 123709085556881)) (node (lf 1859795) (lf 8560226090190170095654) (lf 1859795) (lf 1859795))) (node (node (lf 10805715085) (lf 7517061131) (lf 10805715085) (lf 10805715085)) (node (lf 135801968320663) (lf 963875880890449984) (lf 135801968320663) (lf 135801968320663)) (node (lf 999920078253801626) (lf 828753600296828940) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195149)) (node (node (lf 18143888236557) (lf 8265123215508996046876) (lf 18143888236557) (lf 18143888236557)) (node (lf 11953832472922519257092) (lf 1117004865827848268) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1859683) (lf 999880487445512212) (lf 1859683) (lf 1859683)) (lf 3211591)) (node (node (lf 1335331) (lf 136353133035596) (lf 1335331) (lf 1335331)) (node (lf 927853687049044106) (lf 6493884492663606050824) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136904835915977) (lf 828753601639006240) (lf 136904835915977) (lf 136904835915977)) (lf 3424633)))) (node (node (node (node (lf 1204359) (lf 1105931) (lf 1204359) (lf 1204359)) (node (lf 125905692565637) (lf 15301738596) (lf 125905692565637) (lf 125905692565637)) (node (lf 121510062301381) (lf 5682272789415183171592) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194637) (lf 8191210140623480274976) (lf 7584194637) (lf 7584194637))) (node (node (lf 112711552868493) (lf 1008911876090232843) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702699) (lf 8265042165009354391606) (lf 11879702699) (lf 11879702699)) (node (lf 14832787605) (lf 8781695088973470040072) (lf 14832787605) (lf 14832787605)) (node (lf 1117028512710705334) (lf 8781695110963702595632) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 945840594210685075) (lf 7527046286976412385308) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1423172670715166748) (lf 8043744296414825070664) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 1826911) (lf 7674701295563557027852) (lf 1826911) (lf 1826911)) (lf 3391773)) (node (node (lf 990879889489084556) (lf 112161729380396) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98530627489893313900199942) (lf 8412724223781565628506) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307766132933) (lf 7674593214670058078230) (lf 130307766132933) (lf 130307766132933)) (lf 3440987))) (node (node (node (lf 2483134469) (lf 85769423388683) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 8486367059599694495788) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449747535) (lf 828747002958528520) (lf 7449747535) (lf 7449747535)) (node (lf 7449960527) (lf 828753601907441700) (lf 7449960527) (lf 7449960527))) (node (node (lf 81605370723245044590002182) (lf 112157300195339) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11216124835161333678096) (lf 8412724203990356328502) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 122060220809366) (lf 8781316788803793485836) (lf 122060220809366) (lf 122060220809366)) (node (lf 1711431637323710524) (lf 1044949475108126800) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 819742003734659206) (lf 7896071240443822080028) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1441187619047702560) (lf 1035937872572366920) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1008928926708973774) (lf 7674521155976508391444) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3244331)) (node (node (lf 12819112095) (lf 12214730806) (lf 12819112095) (lf 12819112095)) (node (lf 5436416069) (lf 9150612004428334268512) (lf 5436416069) (lf 5436416069)) (node (lf 131407277777123) (lf 855766397270605846) (lf 131407277777123) (lf 131407277777123)) (lf 3359079))) (node (node (node (lf 188423) (lf 15033491552) (lf 188423) (lf 188423)) (node (lf 33538393350181) (lf 8043744281021662281772) (lf 33538393350181) (lf 33538393350181)) (node (lf 53331750395977) (lf 747672309632122888) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312604388730732592) (lf 936849888703545382) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1187857) (lf 1008926172627337306) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 900825485704495168) (lf 1499191) (lf 1499191)) (node (lf 12765570287955625001034) (lf 8191048000041778364428) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3227907) (lf 1071984262045827142) (lf 3227907) (lf 3227907))) (node (node (lf 85232590831888008332066826) (lf 8043699236229295472668) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 9150566957436944203852) (lf 1597507) (lf 1597507)) (node (lf 123710025212065) (lf 828753600833699860) (lf 123710025212065) (lf 123710025212065)) (lf 3309887)) (node (node (lf 123705863954589) (lf 125357748158536) (lf 123705863954589) (lf 123705863954589)) (node (lf 1044949476249731208) (lf 101165808132128) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 57731273498697) (lf 6493974574551758274586) (lf 57731273498697) (lf 57731273498697)) (lf 3342703))) (node (node (node (lf 221195) (lf 94565113888779) (lf 221195) (lf 221195)) (node (lf 792728653582860428) (lf 1026915280557473836) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 941365585509941392) (lf 1044936277747367944) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023543) (lf 101166478835754) (lf 2023543) (lf 2023543))) (node (node (lf 11879456905) (lf 136348770959472) (lf 11879456905) (lf 11879456905)) (node (lf 1107986675685179542) (lf 981890279399964736) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6510321755) (lf 828755799320117260) (lf 6510321755) (lf 6510321755)) (lf 3326221)) (node (node (lf 51129505521677) (lf 981870488190664732) (lf 51129505521677) (lf 51129505521677)) (node (lf 125907571876035) (lf 8486484176279750525014) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504023779) (lf 8781650059574266019860) (lf 15504023779) (lf 15504023779)) (lf 3342663)) (node (node (lf 11208532131) (lf 14362165334) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 7674476113383164837896) (lf 1679437) (lf 1679437)) (node (lf 128108541542600) (lf 828759099197227040) (lf 128108541542600) (lf 128108541542600)) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 3441021) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 126458467762266) (lf 15235113123) (lf 15235113123)) (node (lf 42336231399437) (lf 6124985639985762959368) (lf 42336231399437) (lf 42336231399437)) (node (lf 13355938164705535475786) (lf 8560081971703559094304) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1400971) (lf 1116987274916986924) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 7379562420672666271798) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 7674728314962298044424) (lf 6107619411) (lf 6107619411)) (node (lf 974951) (lf 855785096081817648) (lf 974951) (lf 974951))) (node (node (lf 7674638256168252833928) (lf 112160655638556) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711688377) (lf 9150593972437638709312) (lf 16711688377) (lf 16711688377)) (node (lf 6241755165) (lf 7453277316283856453644) (lf 6241755165) (lf 6241755165)) (lf 3293455)) (node (node (lf 85837127663781805736280076) (lf 1008892085954936860) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125907840344261) (lf 8486511197877514797142) (lf 125907840344261) (lf 125907840344261)) (node (lf 1035953273856082082) (lf 720658408449245206) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3375437))) (node (node (node (lf 1597579) (lf 774704907143184412) (lf 1597579) (lf 1597579)) (node (lf 10847144907794593103878) (lf 917610) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886822541) (lf 6493929528659879837704) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676941) (lf 909815090625691680) (lf 15906676941) (lf 15906676941))) (node (node (lf 6346382602072256233604) (lf 1116998269764829248) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226795) (lf 8265060179407863906358) (lf 12819226795) (lf 12819226795)) (node (lf 14094467220) (lf 6124985642184786214924) (lf 14094467220) (lf 14094467220)) (node (lf 136905775456441) (lf 1044939579503476798) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537312389) (lf 774704904928591900) (lf 10537312389) (lf 10537312389)) (node (lf 12953575607) (lf 8265123239698251857992) (lf 12953575607) (lf 12953575607)) (node (lf 6510338079) (lf 8191264172823892541452) (lf 6510338079) (lf 6510338079)) (lf 3211553)) (node (node (lf 2214846487) (lf 126455380754476) (lf 2214846487) (lf 2214846487)) (node (lf 1646665) (lf 8486529214475047567450) (lf 1646665) (lf 1646665)) (node (lf 1062977070778040484) (lf 7231916392896497319958) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3318163))) (node (node (node (lf 10000343173) (lf 12214951990) (lf 10000343173) (lf 10000343173)) (node (lf 10994736874783047434250) (lf 7896107278036934131756) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449731143) (lf 7674566185375712411656) (lf 7449731143) (lf 7449731143)) (node (lf 131407076245678) (lf 7674701308757696561188) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695889) (lf 981902372551442439) (lf 1695889) (lf 1695889)) (node (lf 105564995961004) (lf 8486529194683838267446) (lf 105564995961004) (lf 105564995961004)) (node (lf 8120967255) (lf 7010438364923710062604) (lf 8120967255) (lf 8120967255)) (node (lf 7449862207) (lf 8191291221909447508030) (lf 7449862207) (lf 7449862207))) (node (node (lf 2214780949) (lf 864776897476165660) (lf 2214780949) (lf 2214780949)) (node (lf 141300197744825) (lf 1117002666804641864) (lf 141300197744825) (lf 141300197744825)) (node (lf 1004422578034032798) (lf 7010456383720266088468) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3440941)) (node (node (lf 12819095703) (lf 119859653066816) (lf 12819095703) (lf 12819095703)) (node (lf 57729259970569) (lf 1035953266137808996) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407143526567) (lf 8781505945485701529622) (lf 131407143526567) (lf 131407143526567)) (lf 3309929))) (node (node (node (lf 1368199) (lf 868363) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307602444) (lf 9150548925446248644652) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 101553901283135817486237712) (lf 7231916385199915925512) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974947) (lf 855775193363628070) (lf 974947) (lf 974947))) (node (node (lf 2214731785) (lf 1117012563415990362) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091735) (lf 918839884214009920) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610379350219) (lf 828750301761896460) (lf 122610379350219) (lf 122610379350219)) (lf 3383707)) (node (node (lf 14698127515) (lf 9150503880653881835548) (lf 14698127515) (lf 14698127515)) (node (lf 14161584323) (lf 8486529206778466173004) (lf 14161584323) (lf 14161584323)) (node (lf 141302345375905) (lf 855785094202769428) (lf 141302345375905) (lf 141302345375905)) (lf 3473729)) (node (node (lf 123708011454609) (lf 117661435084876) (lf 123708011454609) (lf 123708011454609)) (node (lf 58829979623499) (lf 999910175803162698) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454227529) (lf 828753601236353050) (lf 62129454227529) (lf 62129454227529)) (lf 3482023)))) (node (node (node (node (lf 548899) (lf 3359103) (lf 548899) (lf 548899)) (node (lf 10773348923200854310916) (lf 125359358771296) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 100344827939109294114897932) (lf 7231790284410349322248) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13355938164155175485482) (lf 101165807747104) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 42334217805837) (lf 1008906378532012043) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449485359) (lf 8265006136212335362102) (lf 7449485359) (lf 7449485359)) (node (lf 1728659) (lf 936823494653034504) (lf 1728659) (lf 1728659)) (node (lf 7986798647) (lf 7674701315354766327856) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 125354795368476) (lf 1812127763) (lf 1812127763)) (node (lf 1556634) (lf 1035933474525855808) (lf 1556634) (lf 1556634)) (node (lf 14832853149) (lf 909828289194442764) (lf 14832853149) (lf 14832853149)) (lf 3277079)) (node (node (lf 88521223397517) (lf 1026906484464451612) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907571875973) (lf 1026938369899003990) (lf 125907571875973) (lf 125907571875973)) (node (lf 107598678076773038304280612) (lf 8781370837496880168982) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178833))) (node (node (node (lf 7158066364012550996100) (lf 918820095219302428) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005338427555) (lf 8264961094718503436332) (lf 127005338427555) (lf 127005338427555)) (node (lf 8707854109071898132620) (lf 675614715594063880) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 8560199065293870940192) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980775231620) (lf 109958276907019) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040583343) (lf 9150503894947532996662) (lf 16040583343) (lf 16040583343)) (node (lf 6376054855) (lf 7010429357724455305228) (lf 6376054855) (lf 6376054855)) (node (lf 140754200477880) (lf 936856486981271620) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1237015) (lf 7527091322972686172188) (lf 1237015) (lf 1237015)) (node (lf 106115691372703) (lf 8412724213885960978504) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025195735) (lf 5903633724897170210836) (lf 123710025195735) (lf 123710025195735)) (lf 3162407)) (node (node (lf 4228112411) (lf 109963377180726) (lf 4228112411) (lf 4228112411)) (node (lf 40136939708425) (lf 1035947768177016922) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 8560081966206000955414) (lf 1892455) (lf 1892455)) (lf 3539297))) (node (node (node (lf 11074117765) (lf 13422878792) (lf 11074117765) (lf 11074117765)) (node (lf 783720904639398026) (lf 9150485875051465343020) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040730831) (lf 6272631650169745866760) (lf 16040730831) (lf 16040730831)) (node (lf 62129856913489) (lf 828755801064947750) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302663) (lf 117654858416139) (lf 1302663) (lf 1302663)) (node (lf 105564995944592) (lf 1116992771199942710) (lf 105564995944592) (lf 105564995944592)) (node (lf 991319) (lf 8559964867118130970636) (lf 991319) (lf 991319)) (node (lf 210014103650366) (lf 1044942872669372484) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 270359) (lf 7896107269240841109532) (lf 270359) (lf 270359)) (node (lf 141300197695665) (lf 963882477557563468) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510338129) (lf 828750302298767380) (lf 6510338129) (lf 6510338129)) (lf 3244337)) (node (node (lf 2214846493) (lf 12885770304) (lf 2214846493) (lf 2214846493)) (node (lf 7047028745) (lf 1117018059967430756) (lf 7047028745) (lf 7047028745)) (node (lf 1071984270166999206) (lf 1044917583901933590) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3457387))) (node (node (node (lf 900799099506311300) (lf 16643981323) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 95119232770189) (lf 981879283881033772) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573321) (lf 8560081958509419560968) (lf 123709085573321) (lf 123709085573321)) (node (lf 13651122103079349665842) (lf 936839987327451174) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 5436088337) (lf 125351439925259) (lf 5436088337) (lf 5436088337)) (node (lf 135802102669463) (lf 8265105220901695832128) (lf 135802102669463) (lf 135802102669463)) (node (lf 120410684874907) (lf 8560009903114404757516) (lf 120410684874907) (lf 120410684874907)) (lf 3293449)) (node (node (lf 8043492070650799079562) (lf 963856089278496796) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1017928978064244931) (lf 1035940071595622476) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 9445746397716005126304) (lf 7674701299961603538964) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3195205)) (node (node (lf 8265006124671624773776) (lf 126457528238156) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 120410282221763) (lf 5903588682303826657288) (lf 120410282221763) (lf 120410282221763)) (node (lf 13282196226605860044872) (lf 8191093047033168429088) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 15369281699) (lf 136354475212896) (lf 15369281699) (lf 15369281699)) (node (lf 121509793849541) (lf 8191020976244990836744) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315742797) (lf 1044936279357980704) (lf 7315742797) (lf 7315742797))) (node (node (lf 81000834017453136398098442) (lf 963875882433953856) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4228243495) (lf 864791191529979958) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 8191291192222633558024) (lf 14698569923) (lf 14698569923)) (node (lf 16577781975) (lf 1044931877553094704) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403111059) (lf 136349911810076) (lf 10403111059) (lf 10403111059)) (node (lf 4362575917) (lf 8265060189303468556360) (lf 4362575917) (lf 4362575917)) (node (lf 1810637) (lf 7231979437793722482700) (lf 1810637) (lf 1810637)) (lf 3277083)) (node (node (lf 121506572181645) (lf 100067101294636) (lf 121506572181645) (lf 121506572181645)) (node (lf 15369543813) (lf 117655261233238) (lf 15369543813) (lf 15369543813)) (node (lf 128108474425541) (lf 7674584207470803320854) (lf 128108474425541) (lf 128108474425541)) (lf 3342673))) (node (node (node (lf 2483101701) (lf 1008892084880637963) (lf 2483101701) (lf 2483101701)) (node (lf 1035923583015338118) (lf 7896071249239915102252) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465227) (lf 8559964864919107715080) (lf 5436465227) (lf 5436465227)) (node (lf 7584211047) (lf 8560289137286418513952) (lf 7584211047) (lf 7584211047))) (node (node (lf 385055) (lf 1008918473160097803) (lf 385055) (lf 385055)) (node (lf 62125695672337) (lf 963870382929657910) (lf 62125695672337) (lf 62125695672337)) (node (lf 122609976631447) (lf 7674512144379207122956) (lf 122609976631447) (lf 122609976631447)) (node (lf 893021) (lf 127555697705030) (lf 893021) (lf 893021))) (node (node (lf 118208171532435) (lf 9150404801462079504412) (lf 118208171532435) (lf 118208171532435)) (node (lf 1581121) (lf 1026930673317609544) (lf 1581121) (lf 1581121)) (node (lf 123710025162911) (lf 7010438369321756573716) (lf 123710025162911) (lf 123710025162911)) (lf 3326247)) (node (node (lf 6375858207) (lf 123157516910646) (lf 6375858207) (lf 6375858207)) (node (lf 7047028807) (lf 8486529217773582450784) (lf 7047028807) (lf 7047028807)) (node (lf 61029808136231) (lf 1044936278686892054) (lf 61029808136231) (lf 61029808136231)) (lf 3457381))) (node (node (node (lf 13221798021) (lf 14362402902) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 918828889097732140) (lf 26941055131661) (lf 26941055131661)) (node (lf 1071978771065200842) (lf 738665110377365512) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 13577312605488510992464) (lf 882806693175001126) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1695903) (lf 1117010364392734806) (lf 1695903) (lf 1695903)) (node (lf 12349374612) (lf 8265042170506912530496) (lf 12349374612) (lf 12349374612)) (node (lf 1794139) (lf 7010456379322219577356) (lf 1794139) (lf 1794139)) (node (lf 141303889002688) (lf 999913472794427462) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 172041) (lf 900805694897848348) (lf 172041) (lf 172041)) (node (lf 1153027620231119008) (lf 8412697194487219961932) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6510223393) (lf 7674566191972782178324) (lf 6510223393) (lf 6510223393)) (lf 3424567)) (node (node (lf 6510092321) (lf 117661166649416) (lf 6510092321) (lf 6510092321)) (node (lf 128107132035209) (lf 74774642999304) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 8781650060673777647638) (lf 1908841) (lf 1908841)) (lf 3244399))) (node (node (node (lf 109960827576452) (lf 981879282806915083) (lf 109960827576452) (lf 109960827576452)) (node (lf 130304007577765) (lf 9150593961442522431532) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085524113) (lf 909828288926007304) (lf 123709085524113) (lf 123709085524113)) (node (lf 16510632146) (lf 8781587019075087368230) (lf 16510632146) (lf 16510632146))) (node (node (lf 11879456909) (lf 9329049706) (lf 11879456909) (lf 11879456909)) (node (lf 855785096552431766) (lf 8265123235300205346880) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 990912328639266970) (lf 7010510422517748121612) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244301)) (node (node (lf 15944730714125) (lf 8412697168098940895260) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953940559313576148996) (lf 1117004865827897420) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6913040483) (lf 1071938082557181972) (lf 6913040483) (lf 6913040483)) (lf 3227975)) (node (node (lf 2617548835) (lf 123159664394326) (lf 2617548835) (lf 2617548835)) (node (lf 981897982156300426) (lf 7231754255613330292744) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 136904835899593) (lf 7674593220167616217120) (lf 136904835899593) (lf 136904835899593)) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 105562176487435) (lf 1335431) (lf 1335431)) (node (lf 15369281669) (lf 136354743648356) (lf 15369281669) (lf 15369281669)) (node (lf 130306155323589) (lf 5903633718300100444168) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194605) (lf 8560145022098342395936) (lf 7584194605) (lf 7584194605))) (node (node (lf 95118293049477) (lf 1026926274868150283) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702695) (lf 8412616117599299239990) (lf 11879702695) (lf 11879702695)) (node (lf 14161584277) (lf 5534689831825006821388) (lf 14161584277) (lf 14161584277)) (node (lf 2039929) (lf 882809992917844030) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 7895981168451274506268) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 8265105225299742343240) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 8560145011103226118156) (lf 53332690034775) (lf 53332690034775)) (lf 3440925)) (node (node (lf 990878240020267148) (lf 117659287601196) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217785703672605851654) (lf 8486511200076538052698) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307766132901) (lf 8560036930209727168534) (lf 130307766132901) (lf 130307766132901)) (lf 3473755))) (node (node (node (lf 4630618117) (lf 1116978478823964700) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 864785693569187884) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 6493974564656153624584) (lf 5302214727) (lf 5302214727)) (node (lf 7449960495) (lf 8560054952304818077732) (lf 7449960495) (lf 7449960495))) (node (node (lf 1187979) (lf 112159515033676) (lf 1187979) (lf 1187979)) (node (lf 11216124835161333661712) (lf 8486511180285328752694) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1108007568553951382) (lf 6051207673089068548108) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105581) (lf 1071971072872398928) (lf 2105581) (lf 2105581))) (node (node (lf 963857191810515078) (lf 8043645193033766928412) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11806208975238779502624) (lf 1035937872975020104) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 8265145767599913156766) (lf 8559964871516177481748) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3260715)) (node (node (lf 14966595743) (lf 136351656640566) (lf 14966595743) (lf 14966595743)) (node (lf 57729796874309) (lf 1035951066711900256) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608643239) (lf 7453340372176197894166) (lf 128108608643239) (lf 128108608643239)) (lf 3408231))) (node (node (node (lf 319495) (lf 15301927012) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 8265105209906579554348) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418185) (lf 8781397851398063046664) (lf 62127843418185) (lf 62127843418185)) (node (lf 974965) (lf 999900283486847014) (lf 974965) (lf 974965))) (node (node (lf 1140957193) (lf 1026940568519524359) (lf 1140957193) (lf 1140957193)) (node (lf 30239992635415) (lf 9150485886046581620800) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765570287955625000986) (lf 8781343810401557757964) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3252619) (lf 8781650089261079969866) (lf 3252619) (lf 3252619))) (node (node (lf 10404368998033136959498) (lf 8265060165114212745244) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 4765294659) (lf 8412724216084984234060) (lf 4765294659) (lf 4765294659)) (node (lf 141302345490641) (lf 7010510426915794632724) (lf 141302345490641) (lf 141302345490641)) (lf 3350935)) (node (node (lf 123708011454623) (lf 126457259802696) (lf 123708011454623) (lf 123708011454623)) (node (lf 127556839309448) (lf 936836691275677728) (lf 127556839309448) (lf 127556839309448)) (node (lf 66528037642343) (lf 828750302701420570) (lf 66528037642343) (lf 66528037642343)) (lf 3375473))) (node (node (node (lf 352267) (lf 94567328989228) (lf 352267) (lf 352267)) (node (lf 1062946280693907620) (lf 9150611975841031946284) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1008921229322190992) (lf 1071957875511640072) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 991351) (lf 1044936280029069354) (lf 991351) (lf 991351))) (node (node (lf 14026940553) (lf 94568469331996) (lf 14026940553) (lf 14026940553)) (node (lf 1107989974220062870) (lf 8412724209487914467392) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241869901) (lf 7453250294686092181516) (lf 6241869901) (lf 6241869901)) (lf 3162383)) (node (node (lf 33537050976269) (lf 9150566931048665137180) (lf 33537050976269) (lf 33537050976269)) (node (lf 13758931139) (lf 981902373625217110) (lf 13758931139) (lf 13758931139)) (node (lf 15369789635) (lf 8781695095570539806740) (lf 15369789635) (lf 15369789635)) (lf 3162443)) (node (node (lf 11476967587) (lf 14362214486) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921925) (lf 8559919828922833928200) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117020816129425608) (lf 7231916398394055458848) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 3473789) (lf 548869) (lf 548869)) (node (lf 1017906985415508131) (lf 14630600794) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 44535388872717) (lf 6272559592575707807752) (lf 44535388872717) (lf 44535388872717)) (node (lf 13355938164705535475754) (lf 8781442900588476366880) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1663115) (lf 918834384642424843) (lf 1663115) (lf 1663115)) (node (lf 3288719403) (lf 7527136373262611120182) (lf 3288719403) (lf 3288719403)) (node (lf 1761491) (lf 8191237149027105013768) (lf 1761491) (lf 1761491)) (node (lf 974935) (lf 1044936280431722544) (lf 974935) (lf 974935))) (node (node (lf 1204243) (lf 117658213859356) (lf 1204243) (lf 1204243)) (node (lf 136352328261814) (lf 8486529200181396406336) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305051) (lf 8560081960708442816524) (lf 15101305051) (lf 15101305051)) (lf 3326223)) (node (node (lf 85837127663780156267462668) (lf 9150593952646429409308) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 112713432342661) (lf 1008923971389489238) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 7674566193072293806102) (lf 1876069) (lf 1876069)) (lf 3391821))) (node (node (node (lf 1335443) (lf 819740897712504843) (lf 1335443) (lf 1335443)) (node (lf 10847144912192639614982) (lf 16643981418) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8707854109071898132676) (lf 828744803935240200) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676909) (lf 936836688792567840) (lf 15906676909) (lf 15906676909))) (node (node (lf 7526974222789667537028) (lf 963880280480464968) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452267) (lf 8412634131997808754742) (lf 16040452267) (lf 16040452267)) (node (lf 120960373522580) (lf 6272559594774731063308) (lf 120960373522580) (lf 120960373522580)) (node (lf 141303956185273) (lf 1071961177267748926) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537312389) (lf 774704905331245084) (lf 10537312389) (lf 10537312389)) (node (lf 12953575599) (lf 8486484168583169130568) (lf 12953575599) (lf 12953575599)) (node (lf 6376087639) (lf 8781559983183671934988) (lf 6376087639) (lf 6376087639)) (lf 3244321)) (node (node (lf 4228128799) (lf 11543593004) (lf 4228128799) (lf 4228128799)) (node (lf 44535120453701) (lf 1026940568922259546) (lf 44535120453701) (lf 44535120453701)) (node (lf 1044961022799544484) (lf 792716002487304214) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3408225))) (node (node (node (lf 11074084997) (lf 12885426183) (lf 11074084997) (lf 11074084997)) (node (lf 11745468587) (lf 8265042159511796252716) (lf 11745468587) (lf 11745468587)) (node (lf 7449862223) (lf 8191075019440519381000) (lf 7449862223) (lf 7449862223)) (node (lf 16040706222) (lf 8560145024297365651492) (lf 16040706222) (lf 16040706222))) (node (node (lf 1302667) (lf 981902372551442443) (lf 1302667) (lf 1302667)) (node (lf 97318457409680) (lf 1026920777712959542) (lf 97318457409680) (lf 97318457409680)) (node (lf 794711) (lf 7453160222693544607756) (lf 794711) (lf 794711)) (node (lf 210014640652382) (lf 8560226103384309628990) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1543675913) (lf 864776897878818844) (lf 1543675913) (lf 1543675913)) (node (lf 106115691323553) (lf 8043744298613848326220) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843297) (lf 693635711173345300) (lf 1843297) (lf 1843297)) (lf 3457325)) (node (node (lf 14966579351) (lf 123158187999296) (lf 14966579351) (lf 14966579351)) (node (lf 7047094345) (lf 9150621013826612281444) (lf 7047094345) (lf 7047094345)) (node (lf 135805726941351) (lf 882787995034877974) (lf 135805726941351) (lf 135805726941351)) (lf 3359083))) (node (node (node (lf 1122313) (lf 1106032) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 8265123224305089069100) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901350691461298454544) (lf 792708305905909768) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974931) (lf 7674701309857208188966) (lf 974931) (lf 974931))) (node (node (lf 3288473609) (lf 123152416636939) (lf 3288473609) (lf 3288473609)) (node (lf 135802505339063) (lf 918839884616663104) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610245066955) (lf 7010483400919983849484) (lf 122610245066955) (lf 122610245066955)) (lf 3178761)) (node (node (lf 10671579283) (lf 8043744272225569259548) (lf 10671579283) (lf 10671579283)) (node (lf 15235326147) (lf 1026932872340865100) (lf 15235326147) (lf 15235326147)) (node (lf 1153045214564942032) (lf 936849887495585812) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3506497)) (node (node (lf 864779649745649808) (lf 119860458373196) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 99739700883462732043010058) (lf 5460866824533992112136) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500738633) (lf 7453250302382673575962) (lf 66527500738633) (lf 66527500738633)) (lf 3539313)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1315106069256880132) (lf 126458870415456) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 114912724082885) (lf 666607516339306504) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 909828290536620064) (lf 1941613) (lf 1941613))) (node (node (lf 80999653353768227677749252) (lf 100063074762763) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 8412580088802280210486) (lf 3154468903) (lf 3154468903)) (node (lf 14698602707) (lf 999873890375745544) (lf 14698602707) (lf 14698602707)) (node (lf 16712130791) (lf 8560145030894435418160) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 126454307012636) (lf 10134659219) (lf 10134659219)) (node (lf 12752076954) (lf 1116998268758130752) (lf 12752076954) (lf 12752076954)) (node (lf 1843421) (lf 936849886958714892) (lf 1843421) (lf 1843421)) (lf 3326231)) (node (node (lf 86322065875085) (lf 1035913683316555804) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369609413) (lf 1026938370301657174) (lf 15369609413) (lf 15369609413)) (node (lf 107598678058756990325784612) (lf 6272631657866327261206) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3211601))) (node (node (node (lf 1089541) (lf 963856087935844363) (lf 1089541) (lf 1089541)) (node (lf 127005875298467) (lf 819749697295401004) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854107422429315212) (lf 7453160220494521352200) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856929895) (lf 8191291205416773091360) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 253969) (lf 1117002667811340360) (lf 253969) (lf 253969)) (node (lf 8781505959783715651750) (lf 8043744286519220420662) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6376054807) (lf 7231790286609372577804) (lf 6376054807) (lf 6376054807)) (node (lf 136905708339384) (lf 1044942878038360132) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 5838725143) (lf 7896026204447548293148) (lf 5838725143) (lf 5838725143)) (node (lf 12819292335) (lf 1008916275210747976) (lf 12819292335) (lf 12819292335)) (node (lf 123710025195727) (lf 6272568606372032331796) (lf 123710025195727) (lf 123710025195727)) (lf 3211559)) (node (node (lf 6375596059) (lf 112162400469046) (lf 6375596059) (lf 6375596059)) (node (lf 5436416071) (lf 1035947768579670106) (lf 5436416071) (lf 5436416071)) (node (lf 61029942616135) (lf 8781442895090918227990) (lf 61029942616135) (lf 61029942616135)) (lf 3375461))) (node (node (node (lf 13221601413) (lf 13422911560) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 7896125292435443646508) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 6493992579054663139336) (lf 14966972619) (lf 14966972619)) (node (lf 62129856913457) (lf 828759099599880230) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1433735) (lf 117657073172566) (lf 1433735) (lf 1433735)) (node (lf 12416491669) (lf 1116992771199991862) (lf 12416491669) (lf 12416491669)) (node (lf 794697) (lf 6125012663782550487052) (lf 794697) (lf 794697)) (node (lf 17249018081) (lf 8560226106682844512324) (lf 17249018081) (lf 17249018081))) (node (node (lf 188425) (lf 8043681221830785957916) (lf 188425) (lf 188425)) (node (lf 141300197630113) (lf 963882477960216652) (lf 141300197630113) (lf 141300197630113)) (node (lf 6510338081) (lf 7010483405318030360596) (lf 6510338081) (lf 6510338081)) (lf 3260721)) (node (node (lf 4362346525) (lf 12885819456) (lf 4362346525) (lf 4362346525)) (node (lf 128107132035269) (lf 1117019159479009382) (lf 128107132035269) (lf 128107132035269)) (node (lf 1108013067185963174) (lf 1071939182068809750) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3506539))) (node (node (node (lf 900799099506311300) (lf 819749693805658123) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739125925) (lf 981879284283686956) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085556937) (lf 855785093397463048) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023651) (lf 8560199068592405823526) (lf 2023651) (lf 2023651))) (node (node (lf 5436219409) (lf 125351842578443) (lf 5436219409) (lf 5436219409)) (node (lf 105015642742935) (lf 8412679173491640680512) (lf 105015642742935) (lf 105015642742935)) (node (lf 999920078253867210) (lf 7010501415318493364236) (lf 999920078253867210) (lf 999920078253867210)) (lf 3326217)) (node (node (lf 1286173) (lf 963856089681149980) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 1035940071998275660) (lf 1613893) (lf 1613893)) (node (lf 1153045214564843680) (lf 8560145015501272629268) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3227973)) (node (node (lf 1008911880453079184) (lf 13691076684) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 120410416439491) (lf 6051162634893771505672) (lf 120410416439491) (lf 120410416439491)) (node (lf 136904835916005) (lf 8560027928508030550048) (lf 136904835916005) (lf 136904835916005)) (lf 3375481)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (node (lf 11611185285) (lf 126459138850916) (lf 11611185285) (lf 11611185285)) (node (lf 130305886871749) (lf 8559955857719852957704) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742765) (lf 1071957877122252832) (lf 7315742765) (lf 7315742765))) (node (node (lf 95118293082253) (lf 963875879145439243) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468967) (lf 7527172402059630149686) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 8560226073697495678984) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 8191291214212866113584) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 7084324429206577840156) (lf 14161207443) (lf 14161207443)) (node (lf 4362575901) (lf 918844282260521032) (lf 4362575901) (lf 4362575901)) (node (lf 1810589) (lf 855760899712466956) (lf 1810589) (lf 1810589)) (lf 3326235)) (node (node (lf 720662262378037388) (lf 105564659515436) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8412634141899923931268) (lf 1117010363385987158) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108474425509) (lf 828753600967917590) (lf 128108474425509) (lf 128108474425509)) (lf 3359067))) (node (node (node (lf 4630585349) (lf 1026906483658555403) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981061849222) (lf 8265006130714777223212) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465223) (lf 8781325793804024987656) (lf 5436465223) (lf 5436465223)) (node (lf 7584210991) (lf 8781650066171335786528) (lf 7584210991) (lf 7584210991))) (node (node (lf 647199) (lf 1008918476045942860) (lf 647199) (lf 647199)) (node (lf 11215908654132681342992) (lf 963870383332311094) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 135804653068439) (lf 8191020978444014092300) (lf 135804653068439) (lf 135804653068439)) (node (lf 892989) (lf 130854232637510) (lf 892989) (lf 892989))) (node (node (lf 118209782145171) (lf 7379562406379015110684) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738356162593) (lf 1026930673720262728) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245099727) (lf 675621312663830548) (lf 122610245099727) (lf 122610245099727)) (lf 3162411)) (node (node (lf 10805829787) (lf 125356540198966) (lf 10805829787) (lf 10805829787)) (node (lf 4899528713) (lf 1026943867457142880) (lf 4899528713) (lf 4899528713)) (node (lf 108203214782563847118798918) (lf 1071957876451164182) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506533))) (node (node (node (lf 1105927) (lf 14630469643) (lf 1105927) (lf 1105927)) (node (lf 33538124898341) (lf 918828889500385324) (lf 33538124898341) (lf 33538124898341)) (node (lf 1712209) (lf 828753600028393480) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992432) (lf 101166210400294) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1695919) (lf 1008926169741606919) (lf 1695919) (lf 1695919)) (node (lf 1343636) (lf 8412616123096857378880) (lf 1343636) (lf 1343636)) (node (lf 52233044189259) (lf 693631313126834188) (lf 52233044189259) (lf 52233044189259)) (node (lf 3187075) (lf 1044949469739221062) (lf 3187075) (lf 3187075))) (node (node (lf 270345) (lf 9150485866255372320796) (lf 270345) (lf 270345)) (node (lf 1153027620231053472) (lf 981896876067078220) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 12986944728738600452128) (lf 8560009907512451268628) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3277117)) (node (node (lf 87046201075363972919820304) (lf 119860189937736) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 127557309112516) (lf 666609718516678668) (lf 127557309112516) (lf 127557309112516)) (node (lf 62129454243941) (lf 8781695096670051434518) (lf 62129454243941) (lf 62129454243941)) (lf 3285391))) (node (node (node (lf 1138699) (lf 1008900880973791243) (lf 1138699) (lf 1138699)) (node (lf 130304007577741) (lf 8486529189186280128556) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008921229322191048) (lf 936849886690279432) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 991349) (lf 8781695105466144456742) (lf 991349) (lf 991349))) (node (node (lf 14026940557) (lf 136348502524010) (lf 14026940557) (lf 14026940557)) (node (lf 1107989974287311014) (lf 8412697187890150195264) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 999919527894007962) (lf 7453232280287582666764) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260685)) (node (node (lf 18143888187405) (lf 8486484144393913319452) (lf 18143888187405) (lf 18143888187405)) (node (lf 112713432342723) (lf 8265123247394833252438) (lf 112713432342723) (lf 112713432342723)) (node (lf 7181475939) (lf 7674755343157132083220) (lf 7181475939) (lf 7181475939)) (lf 3260743)) (node (node (lf 2885984291) (lf 125358687682646) (lf 2885984291) (lf 2885984291)) (node (lf 981896882577490058) (lf 630578719320277000) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1117020816129425608) (lf 8560036935707285307424) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3473785)))) (node (node (node (node (lf 1597575) (lf 10470088732) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 15435907174) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724033677) (lf 6051207670890045292552) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693645) (lf 882793492593016864) (lf 7315693645) (lf 7315693645))) (node (node (lf 112710479093893) (lf 105560230330379) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819243183) (lf 900819988146356278) (lf 12819243183) (lf 12819243183)) (node (lf 14832672917) (lf 5682263784414951669772) (lf 14832672917) (lf 14832672917)) (node (lf 1693419988264583272) (lf 104465953243198) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10537312403) (lf 8264916049926136627228) (lf 10537312403) (lf 10537312403)) (node (lf 4362592311) (lf 8412679177889687191624) (lf 4362592311) (lf 4362592311)) (node (lf 6510338139) (lf 909804095509413900) (lf 6510338139) (lf 6510338139)) (lf 3473693)) (node (node (lf 990879889489035404) (lf 119858310889516) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 98531217821732469624815622) (lf 1008926170412744794) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108474179749) (lf 6494019608349008805910) (lf 128108474179749) (lf 128108474179749)) (lf 3490139))) (node (node (node (lf 2483200005) (lf 11543830572) (lf 2483200005) (lf 2483200005)) (node (lf 10994466657705893576714) (lf 864785693971841068) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989323) (lf 828750301493461000) (lf 6375989323) (lf 6375989323)) (node (lf 110620845065368920025317422) (lf 8560081973902582349860) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187975) (lf 112159246647372) (lf 1187975) (lf 1187975)) (node (lf 106114751783085) (lf 1008906379203444790) (lf 106114751783085) (lf 106114751783085)) (node (lf 135254360342678) (lf 6272568601973985820684) (lf 135254360342678) (lf 135254360342678)) (node (lf 2105565) (lf 1071978769453793374) (lf 2105565) (lf 2105565))) (node (node (lf 963870385950048390) (lf 8265006121918684200988) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1441187618913386528) (lf 9150620998433449492552) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1008928926708973726) (lf 8781325800401094754324) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3309867)) (node (node (lf 10671579287) (lf 109964048269376) (lf 10671579287) (lf 10671579287)) (node (lf 44535120437257) (lf 1035951067114553440) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805726957799) (lf 7674701301061115166742) (lf 135805726957799) (lf 135805726957799)) (lf 3424615))) (node (node (node (lf 581639) (lf 15436144742) (lf 581639) (lf 581639)) (node (lf 90673421238059478307651620) (lf 8412679162496524402732) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62128917192781) (lf 6494019600652427411464) (lf 62128917192781) (lf 62128917192781)) (node (lf 958563) (lf 1044936279760633894) (lf 958563) (lf 958563))) (node (node (lf 2214731789) (lf 1026940568519524363) (lf 2214731789) (lf 2214731789)) (node (lf 34638307581975) (lf 7896125303430559924288) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765570287955624935450) (lf 6125039685380314759180) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3318163) (lf 8781695125257353756746) (lf 3318163) (lf 3318163))) (node (node (lf 10671595675) (lf 8412634117704157593628) (lf 10671595675) (lf 10671595675)) (node (lf 5033730115) (lf 1008918473831350348) (lf 5033730115) (lf 5033730115)) (node (lf 123710025113761) (lf 7453250299084138692628) (lf 123710025113761) (lf 123710025113761)) (lf 3375425)) (node (node (lf 106113677893777) (lf 13422641224) (lf 106113677893777) (lf 106113677893777)) (node (lf 127557309112456) (lf 999887086058979360) (lf 127557309112456) (lf 127557309112456)) (node (lf 62129454243913) (lf 7010483408616565243930) (lf 62129454243913) (lf 62129454243913)) (lf 3408241))) (node (node (node (lf 614411) (lf 94565516541963) (lf 614411) (lf 614411)) (node (lf 1062946280693907596) (lf 94565517049900) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1008921229322158224) (lf 8560145008904202862600) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147495) (lf 8191264189316566958122) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879587985) (lf 100066027552796) (lf 11879587985) (lf 11879587985)) (node (lf 12953526455) (lf 8486511185782886891584) (lf 12953526455) (lf 12953526455)) (node (lf 6241869853) (lf 8560054939110678544396) (lf 6241869853) (lf 6241869853)) (lf 3211535)) (node (node (lf 85835946946058649289785356) (lf 8412724189696705167388) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 125907840311491) (lf 981902374027870294) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789603) (lf 6493974572352735019030) (lf 15369789603) (lf 15369789603)) (lf 3195211)) (node (node (lf 15235063971) (lf 136353804124246) (lf 15235063971) (lf 15235063971)) (node (lf 51132727140427) (lf 5534689829625983565832) (lf 51132727140427) (lf 51132727140427)) (node (lf 136355080093896) (lf 792721500045443104) (lf 136355080093896) (lf 136355080093896)) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p31575 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24a7c8cf910275415e031813d1f2300547c84075809201d282ac2a10595414e3288464a06f114481b50518ee21b9a827c05900fe1b7c816504d8fce412e3b58769067d412638887728dff02ec3ba86fea08f2e7c2908b7ca08b19dc7794fb99f7202ea7d0c28f1f412eb608187008eff16d45d68631175d1dd63fe877e8e03021414d80d887eb021c1fa46fd81761bf438087fb0fda1b9c3ba839b000e01a21fcc08707f1410e51086391449410650f8631144140fe032829d01b140d60d6807b206940f6062903b81ae0b1a3e4c7c9100640e640886c6a06f0aac3235035821a0b7c3855033818a0b2a818c6eb0e754076073843d203940b621a805906c240b2817c059205b0ecc1ce5025a04a02ea815c78d08c940a62288646a04f0a9c32350258e021bac03447078e0e02ea811c0c12043034c16343e98c060fa280fc5511e3940761dc86dd80b21b7280dc6fd017540667d18224a02f03540698646a02b16b43255013866e0aea808c55108cd403e2e0864a9f733ee411447598fae1d62806c0c101a60b2a7d9c24f05851b6600780bb1f661b62805c10f05a51cfe3d2873e8edf1fb43b75009821e3e9a3bdc75d0ef51b8637080baa00f1bfc05d4f1d8176119c78e86fc9f6f07ec7db46f58dd61bd2802c4fb090a147426e4f9780ca3e5a11fc07d047d3fd633b8ff4a00701840228f909fe301847f8500181fe0b2a7ffc7950eba1bea37cc73f0f4a1be27ecc29d059509ce04080f504e63f627fec20905ad3fee14e82329ff31a7c35d87f1100620027fbc0c1019a3f027cbc29d1f2d3fd633e869e9fe720443ccc8030f311fce3fa87f28e0b1c1405d4ff181f63f027f7c1e306ad3fb634385210d953fae2ec8f049fd30d647cdc0f31f353f9e226864680d7011c0354fe588a6191a7f1c44d01b13f86156864680d7018403580c50c8d3e9e03181c51f4d1cde3fd87368e631fb439846eb8fda1baa7efc0f100d51c2e02d80bb0e1604ca7eec7390e960ae2379c7fd0de53e767ce82b89fb720343654f078cee3e24406c6bb1e0e20323f4cef10f5d19b62c6866d0fd21eba7ecc04d01493f2e03e805d03f23f2c1208fd78e5e3eee3fe87389f733eec398473383c60d62396c05d1f951b8637e87fb0de11b7e3bd80bb0dc21c1a36bc72d0e661b5c36f86e70ef23ee27eac70101751b7605d86fd0e021b5c36e86e70eea3ee67dc80689fa70d747e8c0bb073a1c047e7c7ed0ee93f3639987a50ef13f2e0fc82249f9306440f34fc786c212cc1d14fc5808e3cba7e1c08f056e1bcc3a5c7fd0e953f06022806a9f7f021c7dec44901b11c2e3858fbb8fda1c023a8c6df0ea13ee6003839c9f3702040c88f9a9f6f0aa403282e304651c563eb87149f5f3ebc3964fb58ff61cb2388c7fd0e211dc63fd87709f671ff437f4fb1821e04ea7d7c7fb0dcd1fa640787e89e87021c7a14fad8dbe1cca7d5c8111f53200c3e44fa785ca04ea7d2c0f5058d3e8e39980bb0dbe1c127d0c1f904453e7e15b8f9d81761d243fd86fc9f37012c0524f9980ca0aa47cbc1fb046501c603080709f2b019415481fb04693e4e40a87e38cae1b8e37187e280db01240364f9181f201aa779c67d1de53e3e1c18f8d8a2a1282101c2030ce93e2e2f986a88133026421846e58fde1b944068f898cfa1b2a7c3c2b106711e9e35d85570f4e20027c2c69306021ab27c1c6930da20c0c3564f818d0a1b2a7bfcf4500593df63af86e5101a3de27bdc1fd009a087a7b9c4871ee53de634486ca9eef121c7bac5171ee704a42514f7183920cca3d3c8030f4d3dbe06b83329edb142c36147eb8fd619b27b5c051043d1e5e40787969ed3146404c81e103353d9e151824c9ecb1454312838f084d3d8e36786a889031b1c32a880d101e1f7223bc477018a12027b0c5a30d8212827afc1fd06213d761868311010a07f4152824c9eb7018407d806a9eb31afc28781eb03d206ec1a94f578d9e1ac27aacf4d192e0ed46464f538e5a1fec3a44f51818203142a04f4f818a03540f44f4d878e0ebc6484f4b8eee1c363eb870c9e93032c068802c9e8f1aec3d987f510093d160ff86749e87113c1fc4f4188a6036279fc51108593cf6337867309793cee0de853c9e731b443584f378d1e1aba79ac51f0aad3cce07c81b903d13cc607c81f180c201aa0f5c1f1018207aa797c06107aa01ba796c6290d853cae2af844b08fd3ca616580d303d93c9e30085fb0d1e19d2792c06101f601ba791c06107a601ba790c0ff06960b2a78fc7711e3b1fec3c64f1b85421922260c4c10ce212ea78cc5650ac61b0a78bc55d0ab21b0a788c44b08fe03042a0455b837a079c0f486d30ab61b0a29fc08706c63c4229dc53f01aa14ea78ac1bd0abe3c4e225854080db018407e83d100d93c46207844907e13c3e35d83391002200c3b04f0d843a08540164cc5829a3312785c5190d853c2626d86bb0f2e3c1e40787fe9e0b19dc34f858d1e071fc43d8c8030f61097e12f8f018d761d1c3f288069dff18a477ec5110d853bee27e83e509c13be627d84dc9def11b423a80d89deb19dc33e85cf0ba617543168ef38d3e1b243f78ef1901e2032777c11902d93bb633986710b9e17241558232947f0c5c18c8a3e924f251c18a89269dd7122c246802c9dd30804151823a9dcf13ec28e848509b53b96159861d04bd) (ReplayFast.packedGroup 6 0x455e24484a6a2ab086416b515382ca0672261c699098545461c4914f890e12928a6c3890951452e18f82e0a2931d5c3e6860aa28f121c25147418f8e1d028a2c51b1f11450e1c785a88c1318c430451418da6078c1aa513f863a0c3289ec50d226d44ee3908804a2731f1c3c2513782ca13c27b0c3891ec144d62bf802ca267147c26f51318eda1e3a897c45f0813186c204512d86de162a895c57f0afa00b288bc503222d44a624484eea24f07840ed80d8a24b0824891c12905ad44861598260a23f07f4126511980fe01e488c511d80fe01f488a511b8fe61f2a88cc45f0811445e03d8079062e074c0c251158aee182a889c6d30d8544463c4871e801301743bc8fcf1f5a3f540048224a21f142c27a510d809e029a85dc1012175442e3798772a2130d841dc9051873a41440345059837a040482c432385160cdc1915107806e039c1e280688eb70a2c19b87050eb60c8a882c513033d3a461db83c31d21440e69385b51a3d440602180a6a1ff113432250fd822a420287dc629085d13a62748eeea1f3031406186468adf19342d7863e8ad315bc35f8568a1ef03ec791c0491e4543d60df813aa1e7142425150f1891e141c29684eea1df038c01e8407012540d63798fbb20693f7612881f71fb943b616380d708f543ae0dc834703dd43a60e48542a1cf040c16350e5806a01a2871c4d50a8943862c28674a1bf02040ce50dd8a2e1b0a86dc149185d43567cd8191009609dc86a50d98ef60e6a86ac1951e3243540f550d79e3207aa86ac34f0d85434e24384a08faf1f5c3cd84daa1a30d343614fcd9f9a089a867c1030595433621c87aaa197018c0e280d8a193071c09d50c7802a07c2862c01303e1430e15082c6a0cb018c83250c181a6079a85fc347217b0a7c80050bb8abe07b285cc5150d8542de14f82caa16b0ca406c50b3853e072482d4f4183923d02858c4871f1d42be2aa8462a15b0d741cd50ab895604f2854c225001a0e72853c4532129429616d82289e830ab47a04fcd9f9a0e82797c0fd1e5d428e1e98070a1431454251509f81fa07c280ec2552039108607981e684f309e4361419581ee065421080a6a13b00ac1cb509b9e8a087a84cc2250e5e1db41ba5097896604ca815c7ab2055425615686489a73055469c50938dd601a269cc14f1a71424602381f0a11f0d741ce508d838a3ec2845c7690d75420e0dd81e69fbb0a1c7ee8240a09f1e342315035811e0014120502f81ee107c054501d811e1be4120501b8d7640663b4833aa0270d9c1b28674a023013413c842501513f2e0d787aa9f8f01140f84f2981c200ec12e8f289f87040423c4fc19eaa04f27dcc73b0e623e827acc04b0322420a7aac69905ed3d367e6839c9e5301e47e146e180f21b82772c05d203128fe02e8fb8924f01fc80e480f887a413a36bc05f0dad202e21c901090130a2c80943e980fe0fa2403c2952069200e21f8fc6900317547aa47fd8a2e3d623fdc0ff1e511fd621b902e8fdb0a3c7e547eb87923d32034c05900d1163e33c858e8b2319e42c8422380ba088a049c0790125090603e824082b701ec0ad415d80f605721cfc05f073d0e7602f839c811f01e4047439b80be0e6a1d1c05f07450e8602f83a0844f0174113422b80ba08aa112c05d044908a602e82288267016c09943e780fe0f9a048c0790121025603c8094848b01f4122469f8cee1a7a121c07d04851f9651f89268fb70c5477245938cf2164a2c5c6790b15163633c858c8fb3018c7e047d78fea1faa3dfc7f50f7d1d563fa87548f671fd43d947d3900620023c3c8030f0d1d0e40187428e37200c38d400f8fda003a3e1c7ed0f851eae3fd901a8efb1fec3e9476b8ff61df23b4c76b0ed11c8e3b587228f531eac3d4479f8f561e7a3c5c7ab0f151c863d587208f9b1f943e647c18fca1f023c4c7e50f111ed63f287b48f8f203c3e347bb901e1eea3aec75d0fb51e563ae87948f4b1e943ec47c58f4a1f1218dc7d706351e8e3eb87a28e531f5c394476d8ffa1db2395c7fd0e551aee40586ba900b202435d480190021aea3ffc7ff0d751d5e40386ba8db7201435d431b8eae0c6a007c6db001d3e8602e8fa09ff701947fd50898d1e3e2a843c6910d593d9e0428f669e57040479543f1810e0fc2056c081015902a604080a88467019411943f3810e0fca1fbc08707ed08ee032823a846f019411b423580ca08d211cc06504710936042824c8277018c09d414180c605020a1c063028501ce0308072814f020405340a581020292055c081015504fe031813e827b018c09e406f80c201ba777c0831ddd05b6041816c9e4b011c7924fc581fa3f12774c0651dd142160dc8fb180c63ec23a3c7e50e8d420e0798081014e02940f4907b03cd3bf63698efca103018c0dc813aa0ff1a44354507da0fa05cc0b88cb2a0fb33ac0ba8d528e970a2c0758337056d1ce63a587389f23018c0dc8f90a0f71b4c77f50798186192283bc251041541d60de8544a0e715042a19071891e13d23adc7a50eb541be35f8352a0db148452d47838eba1e0a835c07901c2097401d808ea0d3020c0e1905aa0cf01940dc82e9027541960dc80d8a0c707ec10f4fd187623f42830c2a70c951c0e030804700dd02ee38180ba9fbf010c0308fdea0bf011c798505d808e3d6a82dc10320b3112c06c46e18dc2)) (q (ReplayFast.packedGroup 6 0x23ac6078063029e34da475c3b7182a23ac8f4926c91d7305426791e909a623aa60ac061182a0e9493b806100c62ffc94c814d18054a662af83af1825495e1d29256a52f0eac64252958aee184c2c652938af61692948c6730cde12fa947c6010bfe15ec2d4528d8aea162a2e8c69524e917362e8866f0b994a2e28a9146a51302fc0f74de1876e3ad266bccd71bc205d46744cd782ee05c466b52878cfa1b1a942c4ab0a854a0e2758540a50318a4051843098730d841f34bed8a121b0a5f5cbeb18062f9c0b98c0097d72fac5f6817518712fae0bb817117d549fe006800520a149f68858090a4f7189c36152798d2249d2937c06500c20ebc1e48c5aa4db49b49375277a4ee232426788a6a4ef131c26588aaa4eb018c939c487097d49be93784c710b549c60318061186612c4647526f80c6130442a526d81a2033403185430a821a4424784bea4d349a4031806124d70534613526980c230fa933cc33188e051460a4eb39d6616d475f5265863e3de4931c33924c31da440c525f88361b0a92ec0cf017e0b2a92dc21905a149662bd85cea4af034405f847ea4ab07c4929c01704650c8e0d38322a4a30a24772524f8dae0892926c673040d492e1ae83a9073549260fa9247852e0892849c51709411d7623190930f21010e021875c8f030f9c1b9876f0f01491606a80c503dd490e151924184d60b1a83cc0c520f148fe1b183f098c3093c12a824d18c148f626c815ca47706ac0868132a4730d0c1855237892248d61b58674a4670a3c115523180a60f7c1cb475d81e201ba15ac5b500fe180c0fc8ee5044a1fb439a82b50eba18fa917c45106d60fca916c7570f9a1812915c7cd0f3948a609e82fca44f018c09e802101b14896032823500460362911c7f10f62162a910c487243f1a6433a52178c3e485a90ec04500e1486e2458396a43315dc2c5456d8a2615b290bc3710bce162a90ac1bb234d484e308851f242619a433387c98f921812909c51f0c220b3490651fd8af647f2908c6990971458630c86310aee4584302520f82460b5a906c4fb0a3e136a905c62f0af21812904c629014609fa1bdc37b071a00b2903c31f1a7d481602780aca4070d4c1588656a4031ecc3f051ff8d1e1b4435551fd8be2168a8fdc45d0ca947e606580bd08fd47de2378570a3eb3bc436451f38a3210b26a1cd4d1a8605cc65551f181020214440c627110147be360827ea3db02040418517025206728f1c0810106478a8f5c695097d47a62879146a18b02f486251d98196031c043808323b2150c27951e78aee16328f2c2c706ad478e28981e3033547861f284daa3bf021c0418509091213d28eec6c103350b863aa812d05c1475e3ab86e30ca91f8e3f18756a2131d5c3da858a9bbf1f343034d4584fe032405e82ca91eb10f4884488184320a0243ec88111ea187443e48818c22185c4404ce79a8a475c6a7817519cd35166a28ddea3b711fc21651d9810e020c8384d459a8a05dc66a51d782e205cc65651d58546080411a51d3878a16244ed51d1853a471a8e7c04f015147361028674a39719d41028310a39301f41438704a38f07ec11a51c58a86030423e51c3820611f2161c0ff06960b0a8e0c44106c216d41d151bf8b6a0e828dec07f087e1eaa8ddc295036a3f528dcc1f5041546de34286c8a36b03fc8d9c1bb01b146c628884170d8546b61a582c4a33b03fc8cdc1bd01b145a614d82c6a1b73bac8cc50358bce178c59e501d8c32460259bc5dd0bc2176459b4f738bc6164c781cf030d3d34fe18a833a9a73018c2604d31891e44da697c5131ee530662bb8590982310041fe8cae806700cc1834c09862a0acc7874c078cae1b8c3fb4033a2d21a440dd81e709560c440c5818d02ca0584840833301ae0a7c25f84c109220fe48cd8033180e30940a48c08980f05548ce8d30806706ec0f7855f06660ab4154828503ce05bc01986f9180e436c6084c078df234bc0a48c070c063062697cc230c0630da37ccd3902aa053c69786031a7d00ce37c91ad006200cc602c14f19391be6602814917d2308c01c86f8980b40746078be7180e30646098c05000e10dc07082550b6a0e8c81a8772a35b05540a791aca35f3fcc26e51ad993a34bc37cc0e104aa023c37c8242a03b2f9c6038c0501c207e480e4dcf820203cc65a4d999b9a373c2d88d98a35713641f351a9853e0cca8d3c085054a03628d2c2a904650426084810d193d40c6818823ea34709540fc823ea3430154016519f83ee096411f519d829a053c6a58c092337417c16b51998b02465e34b86748e730a1c15b8739047d46562d486250c4e02b28c9c28703ee09441205191888a16bc1ce518f8ca20aea206c1bf022a050a0c3c505063202342069111030d4636303918b863a462611e830a859b1e7c40b879d0f9a18c430286650d8d0b1616680c30589461e192830aa30b1464051819ea307460c1ac4f1b88a63c6a8c1d0b30ae146062ba858ca2ff16e43dd87ae8cdb1adc35985750cd945f63d48816a2f71b4436151798a1e444a8bbc50f094145d624784f0a2e718c43645171870612a28b7c4a122db19cc2d1516b89123e3a8b4c1bb22cf0a941995165891212828b1c4530c9145862c5915f8f661f2a8aec6cf0d85456e284848909454476309911ca2b3059418844e38a4e138a304c6110c11) (ReplayFast.packedGroup 6 0x15dc8a452c797a618645e5475d81d21d7215ac2870569372e2eb8dca8dbf110c36f4c338bb230ca40ec6851039463e077918ea37701748dd51c5889647120c3c623030d15be222856e901f03a4407527188ae49c2875c0ff21d5232601d88c8a4ab0a7492a48d1877223422fbc3b70bed484e3189212a47b06bc91e42cd8c220b328dcc035237146fe22291bea06b176481a51b5853e46d2271c48509c544ce27d9132a233186c88c52c5852208fa405c0ed10152026075880887d311041f4480380be200a79ac4fb1e694ace28692b2a55314249544f1d886a3c7276ac1c31da94b0e0e18c8698a700e462952818a324a02960c2a11e414afe0dc813c9833184c60c520b8c22482a80ec5d720394af618f8f789a63143469850f5822a43d285dc1bd21754aee367908689d3070c27441958096065295cd2b1257202a289bc3f507e60da489b52b9802e006412680d707e54ade2da924ea56b19a427052b382ca13ca958c0c3018a093401583f2a55f114c15380d8a55b01fc4668ee711c14aae03d807f0906122427088d88adb078c2b652a982ca3f22953c1fb046509867808260a54b1b0435e84a10ce21ab2951d21121094a862449176a53f0a7411c529d83f608da94dc6190b154a6693f8226a52f039c9274033868600ca941c35d073d02ae07b80aaa0c31144830524fa4fe493a93cc45303921502919c1f924652da65b492790c3618645b3527996d22f2430f8b7096d3184430a861316d149de28784a2a36317948d84bc78bca177c2f48bc6a4e30ecc62a526f8c6a18c459d52698d2e15ec2e44c1593c617744ee4801982a200292bc0fb0595491e18882671eb91fae60a87eb192d30561db8c14a447276c8d8c5e9143945fe2eb85e50bc62cfa59bcb39166e2cca880c0f1220144c60fe821e9f9312242784fa38cea404c7b3c58300593c761af83fd07cd3c5e1008f669de706e40798fc89dab113c9414ecb822a3e9a754c5cd0b920bcc34a81428c87071419946418c82035c3214dcb8aea407431a917e9b9303bc3298f1c9b8f07d4111820f1b0b1cac39746d98776101c01e843706ba1b6492587730eda0dca36cc3bb080e00f407184c706e644c4231410d80f604340d586d88dbf01ec02f84ad035e1b7c9254c838c3e162a619c67f0aea488c34f4c2b8c3e3c12607c5b5248d21c606880cf0c8904be0978c0f19060edc0318061023a0e941d783a9186230ac22c88710a1e3c5c69c8c33095a134c8ae88d49a6f14640cf4c958a2a129a647c6190ca9322e26a853c990f13ac0b6473f847e1cfc8e4487190e2034406680630982456c2a04c83829204ba63cc6251e1531ae207847a981f04bc0aa8c0e98c30acc18a833e98ab31541df83c51dad315676483cb1d99314e0bb80df0121303e097806100c605246164bfb8ce6129a5fbc59d0c012f5603286950b9d23461d892969193097404948a183ea088a40ec6350b6d1cb68f4847e8823104463983c31d5110461db83a918e104be396850f082204ba396c12f1142207446888c90e5a146c69c83a5095a49dc69c8bd491930184400851b1a72018c6468c2d1922153425788c917ab159c35384d311a9234628d8d3900c60edc1e488d11b91228645083b71142495c1d2806317aa0f0c6e384591e32055c6c24bd5825e146c69c88d09143228409748eb876a0f0464048a18a3634e40318061114230b4468c4af10a9228628d8d39095a2152438c3a524ed207662983b707923ac2396c061076e20041d78c968bef0f0c1e68ecc88230e9428d8d3924ed04be09783b7025e018c20883c9029e37222acc28f0e59116606880bf24dd104609783c3181e23ac22c855f0822387c031814b1b8d104605f83a501a211ec60788eb025e11642ac8411083a1b0a2aec8670566212222cc411074a034405f83c307923b2c76a849f253110461db814f00c6372c1e4855d1b9104be60788eb074a018c03088d1082220046298bfb1a6e32346168c91077632041678c5503ea04bc36986cf0ac249746218c6701da17dc19b881d08b222822fbc06124ba319c5ea886710d61944779412f80c20b3c62a849f00c630b464680cf00ae007c00885710d86166c79083970bee319c1fd91b1084a18a4077828919162fdc21a803b04ba1b840978870903b0a240d2805705be0cdc111881d1f452fee6298061100223441d28063075e0ea46188c97190a12c45fd856118b3053462246e58dca3fd25fdc49f00c2033c00f8011003a15c4361859b1e420e5c2fb8c69084a18a44388c6117f5314e0308c73075e31da208c8eb181e23442af9269074a034405f841108f52fd664883a91911104660788eb11a231e4167855f0aba15642088f1700c2033c05f801d0c52108c163824d17ee319c635883e88230e9406780bf00ca018c03083a9076a31646158c4118a632240fa81a50d86104431286290846320c2fd82c717ea01fc21e85ad18ca037c9284c7991d610746078f1711a131ae12a825d189917de2e892790bed23461d280d1019e02fc0308c79191e34e493883af0752325464382cf093e4a6c35e86d3219e225423d88d118d6107c159828310e14a6e0308c8f0752321c1d78c95074a034405f92998d8649be20e847a9cdb0594186441181a202fc208847a9a6f01949378e6c982b0f241e68ed6981f133c42d48eb80c2))) (q (q (ReplayFast.packedGroup 6 0x150a89bc50d09e644dc95c92b101aa4f2a9b5c61726d5508e3718764a843035423c42c9a386040c06b82c8a83f1244786541d822e04faa0dc10103de506606a847ca82f0acc4e2541586021abaa09c44f07e950462488674a81f11241fa540d8c624eeaa05c18f05ad50261f1836f084d501e7ae82d0a80b3ea477891b68fc70acc3f1540386020b4a70dc8ab005a386c0679372a80304949ffc21d05ad4ff636893fb860a1ac29fcc04f03394fde3189312a7eb0b8c18551678622459c18653f38566195a1c6c38d0b4d412e8258818a7e3268415989c6a7df07ec2e7518d8fbe1f747d48ef10d8e1b34332918c8e8b1f7c3ee8fa91de218248c58744a7db18c434486c6a0731f4c81c53eb889e0fca9e3c1fd278d4fa62bd85a6a7cf08f418853e583aa0cfa9f1c2b3067d02a60cc819d01e602a29f0c57b232d29ce53986150c2e2942539cb5f0c4629ca1c9c5190c4a006404f8393264512ee84284baa73b0b8c9ce53db889e150a8edc081010e02f406591daa5130074103824b01b1386e9ed93d09157020c0119398914f145c9eb838f07020e54453812905a6437c16b8305042a3d7470d93d102be4a22453d3d7072a0e241c085170252437c16b821527a204bc45588af228e131445353df8af218bc30353dd8d7a168a1e3c3e5078d4f6e067824ca7b34f2418681bb03313e9614d8fa4a7af04a49eac517095129962638a64a7a7020c042830ea7a300b49e7c16127313b1626684d31639386e86f819f0332473c0b080bf0059386670c8ec50aaa386a70cc54f0a9a386286fc08321bd4f362bf8206a79707bc0cd53c98332067407981eea6474c8c21753c7853609329e2c36307e54f0e2bf867494af0f949094a5594aa185430b861114ad46de2bc8639231a46da9d7d3af1762185c53753af8c2218745364a83a75e185c3088a82a7834f0430a861714b14f06540862316e54efe2908aeaa77b19c43545263a4c61b229ddcc071fe94ee618e93b0a76f18d42ee8654a76b08bc2e753b383920c32985c62526150f1e27d87ff0f2e1d5c3e6851f226648340ac86690cce182c7ed823d078d4c962429324a7631a4c914c30b061a3c5c0af816124511d1631886050cca1b22132c2b30e8a1d8c3ed8265047a0224185819f063a072c19e53af97a618745404a5594aa2dc43118a7ea75b140c2808960a7570d8c1fb4a558c36187452a4bc99792178c2f48b3497932f242f38b4094f34eac30e861914f14eae5e4862114fd4ea602580a496af140427d8b56a74f140c27d8978a74b07440c152cb8a064b2a98ec51f26394e8e34b85830ce94e86293851f17154e7e9cf8ba309fe261a9cfc4fb0a0625f29cecf1706154e4e339867127254e6e1c88430a7330c441869397854a09329cac4fb12114e4e11785d2878f0c7418743c1878e0f041da8ec8a723149c5c1538f86de3c0a9c6c3632717014c1cb5389960a140c4a45387894e0dbc60c53858d2a19d29c1c32f06154e069c089650a02261a9c0c5050a062d8a7becf7d06754df69be85010a06257a9bfc50512154df65ae850512fd4dee284848926f3015402884a68f37147c3cd881322664dde7c48159227d3c3e18f8f0ea6af18e49ab8fab236d4dd63498674a6e70ccc1855315a62a12e2781c6131e0648629b8d3571f564db29b7c6210fa5026628c8098a6db18e434286c6a6d70c5440252378d3248da9b4c6910ce9495607d9254a6cf1f143bc53658f761fba7f5c5750cfe3faa89ac5ab0b4a0e4c89a4f87863a3e1a9b1d26326254d8634b82faa423123c908535f863a3f6a9aed18b0d914d6e18e830aa68719fc9a1404d809a02b29acc62d262548d61b4923494a7184c52953578af218e43025355864a0c32780cf010c42187c52a4f0194f2188c5b34a538c2e185452942639e02098a9a9c1d320354d4618f833aa69f11242b3534d8c2a184c5ae534b81ee029a9a4c6150c26257a9a3c49702d613c29a2c08905054d0e2ec869ea683187c619533f87ae01241ef5019a032206299ec33106154cee18581c102d94ce638d8760a66f15dc30993359e8e1632916c5770c2648b2999c36902323d241fc53318a2a103c22484a1091612241fc532f89962d0a951d2a309814cb6224847ea6571a3c2e95329818a0fe2993c6950ba54c9629384daa5e72f245a092f317294c8e1fc844908614c860e88940965b134c596531f81aa0cca979c5e725e54c762908b78a6374a3c2d5531988e2036298bc31d0d954c5633985c8a22b184c88a53138d120c7c364531182be066a95ac36b07f145268a4865f0cc2182c91584e0a2931ffc8a4879725694c3e2ee92fd25bf4b7c409530d8ce619bc25c530b870a47f2984c2f9260f06fc08a816ca60b040423f5303a46e0fe2980cfa925ff1f7c32a52fd8d0a18d436352fb8d2212e259ec6310c722cf297cc1f107b14bde3489236a5eb00b4400c4930ce91fae40087ea970b149c5c252f38a4e1b92978c61315f94bbe06981eea5db0e642db460d8af218e430652eb819e00b2974c46f0acd4b9e02a8430870f0e1c21852e58c1218c4971c7cd102a1b22970c393043616a296fc7f31fe94b7631a91b6a5b706dc06c52d98fa61fc47fa52d78aee4b4296ad15f0b194b4e3088bcca5a319f478252cf85360b2a966d11b0c114b2633c92c8a597074c0c152c98c26) (ReplayFast.packedGroup 6 0x57c33082651a5e144c361862b24ee12a49b5848b0722151470d80d703fa4dca9b5c4a9083a159a9b1c36f18654bb631792eca6bf1b4c51652ff8f624bfa981c6d32513078c28985709e7f15a42b885330d7a4c0c79f44d78bca0acc318825309ae195a102c8ab061a4e6418882e3040a4a22536ca6d15f14636369851314593ff60af93b28e8b0c141aa44d78c62463426b874494db154c13285131ffa29b2989c6b9063e40649894f8b8d1e3e2a99bc54508d615c27c5c6cf1f1546be3438527090a46bc36353178d9e47da96ac0c50a89203618f880d25b93eae455826502ca4e647b4801d01b20fac29792b2965b11cc23580d894cf13345c190b11659229e28b84a284cb3eac53384d104c9206618f881884cb3eac13288a7143947d63298f9ca3cf13f45af504b8d2a19d47b3c5811ecd3eae7d5904b142144de9d1802ca097412c09486130aee19f416b82091e0a178c7d58a12a117149c26e506d80aa0e5c015821ea09709947d58a1489bb1fc43f787991de24ddc26e4feda3324e8c9e84fab89a204a416b82651f56289c28f8517114e412c2438feca0970824253836f00aa306410f87af03fa3d14778830b0cf64c5a7f6c265098e27fa7d5c12905ae3d740b28265141534fe02a909a97cb0aa42e64b2989224662540c6210c262a02585c63127da3eac3034257841229e2129c6210cf2094c3e987ff266e1f7c3e3865704a2509a129c2530fbe1ec47d491e704ae509a39fc2870e7d2a5618382d294f70c548458d3e94f30c1c16847dda3ea1f7219ec31f0c624d8a132c265067a299e4538a0c8f470c7440c426584ca0cf4508452b81761e8c29542659eee0992528c301149f17cc79b4a2d8c561b0a132c54b04c9206634384850a4e46bc3654661804e4f3a132c51704ca198419e88190252056416982d7060208244e38a4f14ce29445168a5d07ca149c2718ff32579293e5008a2f062a184c33c936b0eae1e7c3da8c1906de129c2418efb09ba149c5a44265867a14641324a2f93d213f4500426582520b5c1049171134228bc50983150c2609943d991e70bca2762517caed09962b5240cc517285519860b293cb0cc11ace3d9901c8cc314340b2942a8cbb17cc83f46598da20c14843433d867a152e1829432878f509c7d586cc867b3ddc4539137067a294c32c853b0d66206498e8a2b078e152c2638b8c8a9719841f29371241a2f943cf83f706d20dac40b867526ea4af43478ac4878f229c89b833d14a6196432e88191456152c1e34a2b898e2d2a40cc4c716f11ace5848ae315ee0f949098b0a8cbb229c32c86b30a9628ac585454b8cb20cf489b88a70a962c245718a5715ed196632c88a7067a294c32e88191eee19e451783c714570c5451543c7898e0f1c5ca4a2f898e279240cd1370cb228223f3c3152116481a32ecf771032197419e8659114e15dc4e083e50fce2a5434993b106020cc416882d300a2047c09e906305f51f9e28f88a7067a294c344851702524f640ac91330f3a1e7c3e688170c16462c365465da26e2bec32cc679067a44dc32e8f770a97229c19e8a53226e152c27d93e50cb2131c5304659a4260f942638a4e8a9719649f2850116ae152c5a386870fcd19767bb94310cba20662638af08cbb484c1f289c0867b229c2a98f770679094e2bb865704a6096c96a94268aa729e430886170c2629ea19ed42d02b244dc453833d263a154c5858ba9171e1a1c802879f102e4af436593b91591154e19e88a7226e50b40ac931d0aa628bc27d881927ca19743308ef90f3e205c95e86c70d9618c418e93b1158d28be98e8a69174e2de418a82b303aa18c4343904b0d8d154e2638aee867b50b40ac9137067a154c40c8a2b898e298a40cd06d0cb2206453081d50c6228ac40888170f321ea477c8f35090611847c78a4494574af436693b91455206634390050f3e205c95e8fed0d8e0c7431893b1145d19662638a5a8aa7131c51a433d8cf250b40ac9137270e4d7c27d8a0909f60c54159854b0cb22df4318855303aa1a2455793b1063a1b34930833c8cb3152c3438b288aa718c43638811102a20647d486e30ed2509c32c823d0aa64d6c19e4b29856613ec18a87e703aa45c4a178b288fcf0acc18a8631231a1b1c32c88190aa61da49f1454b856613ec290854b16fa18c432c87e70ed24efa9afc3150fa61ffc408879727ca50dc95e9439200a3be455b866726be4ec2a1cc4c716fd50de28f852116fd4f9615983150fa61d849f253bf85660c549f25387a70e13ec4e25387a86e4efc33c93870fa61ffc40887972876131c77c8af10cce50e2a1dcaeb15f21a1ca1cc6310d8d4e1e9c39437898e2bca9c3c5192862131c5789387286b0c04a19c12905a54e1e31893bf15124fb440887b10f323ea477c94270906095c0949386a863131c575542f8bca1184826506d8a3e41b29dfc51f277d4b8e9719426a85b1464a15c12927b1509e2bb8606a26f44dc0b294270d22123c8e5d1cb2731509e2449426a26f05941888f5d226e0b449d9830122cd3d1e7a39218a8530c04168542782ca443c89e83eb2766150a826d04d0cb5377e3ab85771bbd29b65d38a6d1762164c18a87b304c945c628c812922e1509657b831514d14c662349318a45748ac3024f01a0260e5a529ca531e01501e33c9336a7970c14a0352b1818a)) (q (ReplayFast.packedGroup 6 0x5ec0b794b9079e11d44428083061205b49618327064a198487890cb11863c1c0328057039a224409888d491870c147ab41cd81be01e40ab8c35185a308c6108c2f0b660a3c1b0843d073a3f3c0e68fd4910b072c369856b02e6534460d81c90da6018c7d3813b1eae0d64a1790b304ea230c0468884a9a31b4c0e5856b063a183c28d817902f63c1aa62cf072989306e0ab814d18355336a669276a99f030406a847aa99b072ca5c817702e605bc369850f0ad613a40ab8c00a99711249e254c983961b4ca63c50f0ae15316526808d163152f600a94bca9871c0418554c1838e0502a5fc07d00f63342a5ec029072d52e60e586d30a1e52e2a5dc287057552e60368570930326040ea8942a96f1b3c2b84f13838e3c4aa5ac57b0bde1692a59c201054608caa58c10f1fee04ea953d2a7008e52be06181f0a85b0454a1654ad81f207baa55d06329530bfc02882d2a94f00241ce94a58016003477254a383aa074449d50af875e42baa50c61d0c2e18faa4fd48f09ea13c42d3949d86c64faaa4dc10f027d52661558238a92f07140a0534f8a5e4d3c27754958cc20c2c3808352a9271b3c83f54918d221abaa47c67309e213d41b593eaa6a30c5c9a8548d8252456a901c635230252143d8831d0fbe480aa13d173063a509aa45c5150861522677584a0a90f124c25f5485a5ba1fa480e544585fe0b4aa17c2ff05a13e7e07784391f3d1ed62bb87b50f9a51142c653018c6250bc1ab82b1277518169808604a9073d0c25c548180aa4f8a6efc6791bbd51fe4ee89df0c5e2782a3ec063061a0454016547b8b6a16c475a529785124a5aa3cd059097151de12382649f7b06dc04181011f7951d631482c4a0a703bc829502580b24092a39c203046d51c6221924aa8df10dc258924aa8db021415180d8a8d710f41b0839aa8d30454961434986921b0a84bc1b3212d519e7018dff096635fa7e4c5091f91225607380689113225418f88889d4f3a9c2da8e9ea8cb11140fa8f4ca8c70eb47675461828e0514624545f8cde0beaa22d2e1041208f413e542785620d4a8fec38923f94b2e18b92caa5d314449744dcb8d0a372a8c7c28d231d2f260518bc8a62f144498b53878c264e1a970c613284d15b6369856ca43318a497051438c264862464c6252285038607088c8a233140488c51758a0e45d20b1c50d02c545963139444a1b714248b2475b821e4afa215c02b21b510a60d3875a86eb10ac3608428807f00fc1da835d0b120dd27a6c5b51e9a303aa2ec0471efd4dbe33c936ea8b713f436d5459808a01baa2bc1011fc55156104859296e751545e9861b16e55156308861516e93de628f8f78a8a70204043842ea8a304dc25f544f826e0bea536c083010202f40638a6ca89b15f41c085a2a5d7032497548a9899a134c454544b8b8e19d2a24c1e32209511e34b85cea88b15fc10985a4a743044c0ce4ba381864bba549d3a115262e8aa21c02d02c20c32a08c6992821510628f84dca87f0c340dd9166a2eb14b48ba4a6594ca29d2a1ec3810916129a400c695100150ee041808506214f8e04393e2a0e341c427994398896150a455c0ff03dd058e0b188aaa43f123c90f5431809201c2a10c0c1284150be18e9044a85b06fc09e542b862a498aa0fc34306194f963cb9132a7c70d8c01653d98c0609029e8c36907e14f3e17d82f7038a04f29e5d21f250e507a96ac0c125a94efe1548234a7730fb42134fc19f820bd259fc50d092e058c59f93b1a7d613d259fc50d167e13c41f981631e913b162688ec4a6d70bec99fc1170ce94cde1d883cb18e54cbe2d2857d0afe0b5c817c11f0059013e027902ea5e700d46e352df825e2132959c2ab04692e0675085551c112a4e2908b8095232a4c31c8a90a50f1a6440052759c2a31ec0a58db4a453145c775802d0242128a85ac21905053eae05191f29ee7144c8ae4c19822619d260ac1bd0a852f2628c90fa972f30544f04b3f8a1a13ba536c1ef032d239604b819a9157125c2784883a5be4a1a330c3272169135e2899112884744f4959849507e508162118661040a0994457888309ae22ac33e8bc90aa60994289812905ae49dc25482090ce20dbc9148f7314da0c7497948ab8cc2135c4418265115e50d49978b9689af2cfc26b4883840a22ac132851323d2121c34c9221024e12848e5927511060df44724b3f84ca22bc289812909520dbc9b988f78cfa3c0a26bc265115e154c33082051156144c6978129286a0b4c16b92770952135c1048f5d0ce219cc1b783910c02057c914939d183201c419785cf0f5e2cb477887c70fd646dc59f420584ca059447b830d1ed23d742358331040a0b4247bc165061a23dc1978faaa42f1b3c7c24fed8d3a386a47bc2652766076c2b448afa2d623da211c2650a261b4c36181e30ae215ac20e84231ffa12840cd8489090e22ba79fc4bf219212e2540c3df267e07c247cc577242d23962c2815f0316063c8e6938311c923de289838308de3e3c254848b11ee1af4218842703223d0c2b448f78a2615c42b381911e8610a2472cb2d1e7d22be28986bd266e4daa452c0c301820cca441c8ab1fd9135e54088f911ca23dc452888309ae22ba9b5c51326d6062c2b553878aee18129bbc5db17a14dce2f385e313c1198613286610d9e386e0948a948cc304a416b8f5d02ca) (q (ReplayFast.packedGroup 6 0x1e447ea85ed2942414c23383210a4a140478347c38016194414680ef0ea60ae418a85af076210dc02f8bd70f861e443ea8fd520a6119ca5085010a461a1c1908fda8f870d74657800d000e194414680ef0ea60ae412785af07621bac39887c300d208942f58be7194a161c02490631946094478b8ca68ea716bc1d8865101de10dc3a687531f9e1e548c883a120a6119c1ad83610a420fec65994e1a7d632da83bc1c5027600541d783b7076a32d45f38f2f197100ce0d090771942420408a8141193e06b46568343114a00ca83bc1a321ea327a6c8c6c5196d1d2e0fb9076816b1d2c19b81a70169350e2f88627251d025e04b819e82ef05dc6a14c3f987e053c6c04d2d829e05540ab8d2c882b10548684cbd997a09641288cc0997b32f412a8d90898704e42614d77a9c235dc2028cb4a9c3101c1fe8cb2a9bf0a2c81254dd886e15541d78466a9b747548e88280a9b305a41865459862207041855385a70a07540e88900a70b271c0e7890aa3b315048ec80d8a45b03f4a2c4919862a0c5c48c4c8987660e9c644522b81f601ca8bec48727093cd68be8f34a0931894824516d871245b48bb50498a2a0e3ca2948db8712434a45bc50f229922ce46d88b709f622ca46dc4fd0a02236a6edc3e50c2a48ac26d4d4b86023cda66fc6792459335e3148f0a981318746044c558baa0ee462a41759a96338c0ba8dda989f02040418197018e02f40f7851321bd2fce2d98c9297e305d466f482399ae208a5f7cbf1189e2fbc1288bf2989f095412c8c4e8b13328c2c48cae9fa3017c0718fd098bf3f3c1ce4c218ef63082626c803209248f25f8cbf1189a097462f51358c4a44d22d1c6250b452fee28a838f17f62322a6bc6150a0a1f4a7b7d4d70daa150c3498f6ea9af1a4436a539b813618a414082830492040c9cd802ca2c310c4216836f07c64582a6acf8f0706122c99154d3973e479e124830a973f00b40b5830c96af2d5c8f38b9ea9a30a04a66c0f5014d4e9e9d3898309fe2e7aa64c3190a061f4aa62d05d06b152ee1f193869e7713ac79d54b9848e0c2aa44c1e30ad5107e20f910ca4fb038ca35840124f9515e30c91098aea44227a3c6131e8d4ece09d802704754dae8b987e925294bb672f8db505be3a927c3c27d1f0e0c2a3dac2b10f694ade1b484e707f149ae17b82fb038a4dac910813ca483092418851e1842218aa84ec0172139467e02580aca2d3189c10c9292a197189c2d250c98a2a0e3c2504fe1a50e00b2794c1c327653b7e24793d09da3177c9764c2d80b2016c02f8c2c9ce3039c32994ba9cdf141c289816c9cd7145ca444d49a3d2143c6a0c0530941333e24291e08de318c430341cd88a63f820bbc177039a1bc263ac72f0e56082a61dc6250b5530be28b84a69853175c240c6350d0a1202612c085054e515a0bbc1770de105c60bb8171199d308e22292b69843069c0768706983f14542544c1b8ace04042b54bff97fe39bc76885b51dbd2ffe5ff8e6b0b5e39c25ffc5b30b623b4a411c82319611d3e3a78ca4904735440b98d468e9f35040b98d488e5332bc6528cb1088a07d41ae83a91e991bc6672817119a5075e1d4835d03f211147a641cd82ea377206fc08f143a28a42eb8a22811f023c50d85dd142d023e2ec85e31441022e167835880af073409494b9039a022c4128057066a151c411824f011e307a05ac1d70e521d3a047c0df0076023c37886f70e6e1ca40eb80b5034e068c0d28c1b233e055c61483091845208ea5c808b104a208c610882c904b055c93548238a8e0cd4a5c805703961b4c28785710ad6022c5ff803b10460964081814d02ae45a4611482381be208c412808f21661bdc39481d7034e06940ab8c2897ff022c02b94b9066a151c6008bff03961b4c1ac8c21859e073260fc2cf105930060ab814d18492ffe5ff882d82ae20b25ffc0df20d63ca437b80b50e52075a416c14d183d0bae11c823505d6080a393c50f0d851c9601283968117143c0e6849d00ae52e436981cb0ad6071c08785710a8e04f429681570a7e043c0e3813d0956432434c80630896014c06f808903960cd45ff819b05fe1b0ca178c3b18e631d41ac8355083a09d40d1829f20b620b40eb882501161c9c3928fcf0de602441fd8891074a51aa5ffc063010605b48c38325239a404ca2141cd82a60732461c44f247d0736a5c86d302ae072c0e688c311ab05345ff48c3a3d2143c0e384a3091a04f20e6c50f0ad505ee10085c10469015e0e586d302de05cc0bb805702f6230c0e683b71a8d230e0bd81cb297205bc0b981770da60734600488589aa05b20e6c50f039905ee0bd94b900ae0e94a6481cb0da6143c029856b089605e43618359083a40240ab814d185a0ed461a859b072e404c3528600879b0f341db8dcc88b30d9c1cb41cd8ad613a4251417b83961b4c287856b0da6072c28794c900ae0e94225835702f31b0c20e889080af53240b994b903961b4c28794cd0ad6112c8bc812300ae0d541ab82ff020605e48648c1a82f3070ca61830b019e490202bd4cd299245e420e860f0a1e1b4c0e5856b089605e40bd81732972015c22c889106b20c140e688849123040c23d4885a012306a0e6c31d0a360224041830921660d64a6282cf04f5015e28786d3039653342b581c9063a048ca649179083a183c225851b02f2) (ReplayFast.packedGroup 6 0x32b2232c2df1f421cd43bd84b1250505ee65280f902f632ec2328ca920ba07c465180490e5105ee652817b19521196658810d19721f1465a806d195e0d741da85b3051203e40f8905f005e328c2c481f5213105ee15080f91f860b2a086ccb108ca32eca79810d088610dc65b8cb507aa3caa086c0f91e4632bc2728ca502f63d0c925810d0ef232747d68f9105b653c22f5c64f0bd553c645094f0a9e732ac9608ca8a9e3417c65154ef829a3282a76c27b04a22662a75c1a5034e53a664e82ef1959539e0a58c9ca9cb0bbc99f81429f5f3ebc03454e381fe328407d814b17cd53860a5813b1939537e25584b3205543f60d981af0352327464f90fd1941407e21c901ea99701d465854a180c203ec06c5469a20a51a29d9c1a705161eaa148c07d05223f525d6c289051e32a45d68ca6a72f32ac1748ca4a343404c8d0536783624ade655928585d2327203ad1c901da017c21a807f00c24a14654817b00ea1e447ea81a70352068c6568cb7193e53740418651197643e47a05285a50a32dc87b8c11195e03ec076843503e2005485787911f9e51aca3784ab193a071c09e5285a1ee304407684350aa2118c3c88fcf095a51aa928c649197501d67e7946b095601d40d281a3193a50b464f407582f6017c03f843501da1eac3c683611f9e0e742d680ed086a42bca6e8c110ca20f4c03a9079197505ee142828705120a346538ca502f632ea8e4c3a7195e01241d280709f1307d4144843700be03bc062845308a232dc659807f1f1232840d4855124a21eac2d9878d197247241d38f23195d472621b84631e4630427c4c07f086e017c1d78f890ef23f3c7d68fd5044606cc0d782db193a43f464f51bd873a16cc65c50f3875e017c65480ef006a01a437387711f6a43cc652828903ea1f0c1118cbb05b6114c2288cb7196646f4a3581b3035e12ac64e840d193d43ce1d78ca901de00d403486ef0f2a1bb43a886e70ee210cc87985ad231e32ec2298451196e32cc03f946b095612cc64e93b3285a0bbc64f8cad035a537a8c7cca901de0a3432891d50572094465350f3886603bc8168cb308a232ec32885238a46119a82bc3af006a1f52829c341195540ae0a18c9c9aef07ec16b474b994e328c654827b04a2268a086c4e5194a0a2407c805f1e4632bc1ae905f1e6201cc651802f07aa07d465a843701de51bc08687730ef2327c3958fad04460b7c656874b0612329a272c46519760aac2e08235002e3cc2232c62d09ca32746bb8465195135de87b8caf088a3d0c92587791f5a41746518d77053a3f126bbcca5052e16d40fa822b19560b7c1a590bd1959119607c81f101f23c8c6578f43088a006403983a507aa492c65a8fcf0ca203bc3c8846508ce0fec6bb854d29c1139607c84e5196a3f6e1ea807289cb32ec07c8f2303721394654905d1e62328c0098f9d01ae3f168008fc3869632aa7ced03f0e51139665d84451e8603e47918caf06ba0ebc1cd8fcf0f22115c0dc865101de414c2338d770a8e15340f48cb7089e150476a84e503393e26a358f43895612c464e81b920ad1f5607480688f8b175407c84570f8a0f5c03947c580923cc23d2c0ef0ca6119a3bec25105711c0e1ad8ca503f603bc3be878d0faa3f3c3d2844500be0ecc23385230b5a47548e38ca70552472465681b1193a08dc2f6c2e91955148e1d984450fea40b41d085ed1966148c1a48cb68bd716bc6578589075646449b385ea8a53113c95b432185c632aa110c0fd04420e943814221844203ac82f8ca084433f1465c864f052e11142da8f070e9a03f403082b1294e0aec0d08321195a14a47a18cb71e9a112c1b091a7044232ca1adc5b5088a03bc32887c317ce417c65094dd075e1e447e7839d07420d6c1b085ed095a32cc65b844f0f8a0fca783c5b5088a3f3c398839d1a6f003460747c381de0a5c15ac3b3184508866548ca7051e08845f380e718460eb465782af881e532a110c4491952329c14781f90b6a0894398874d0e6a18b4110808700c203f47e28cb90c9e0ad465682af10121b1406c8ca1037a32da15ac77b0b6a111415a8cb7095a0ed41d042b58892072415a87c31942068c3e28c9f09d60fd23e1c77b0abe0ed43e142b5850e07e42d982250e6a1dec0e4807d0c9e15bc22282b51a6e32d465980eb089632842af87c3074a0eac7e1840f195d14a614485b11e86089439a877b088e3c1c29483a119613d0e327828903e600340fc8ca7054a093412782b90e9a3f3c8c88cb09e0f193c2d88d3700fa01ec772cca70612327a69bc28900ba3b947ce81f303f2093c9cb8ca697af3b2c65547c5839606940d18c9d193e34dca34434983421944077843706920e747e7879120a6119c1fd854727d63b540148c9f035a06ac6568c9d05de04ea1a4c1a106b60d749f58f43195e142c20b84eb193e06b40d181ab195a328464e82a906920bbc19947c3a50a46fa3a9c033195517b61b08cb306ba32bc005828d0ca203bc21b805f0e0e40ac3ca83fb0bda32dc46184e721e517b607786510a9a119a2b7c753231e1d4c2d783b1051a1944077843700be2f5c15c83150f860e743bc8fcf0f8a1e943c885eb0bda15bca50905308ce14049b787ff10221f1c88e8fd5064214947c447c38ca20a34077875305720c542d783b1086e017c00587c307421de47e787c50f4a))))) (q (q (q (ReplayFast.packedGroup 6 0x2f9a0ebc0330c8d02ee03d8a3f294e0b6c83b403380660a6465680b1194a045464f811701d20c8465a8cbb089611246588cb709ee32cc2da84d901762f9c07380e5195232841db81d7164e11b487540bb993e03a465a84491966112c65b84d91976043465080eb195202ec7f185cc817732943bf8cb080670a6465680bb19560b9401940bb886602c4652805d022a327c03d800f002a02ec3828fd50e2a3eb47e7871319763c742248cb1196a16d469b8433018a0e743fa8c4c9e3b045464f807b001e10cc0588ca500ba02ec38a871319763f547e780c5020e0054659923d196e112c6588cb50b6a0d84816839d189b2f9c1d2806e8e27041c2298451196e48f4659464b89aa0fe465943218036008408480db01d203642268cb48533045489f40b18bda02c2099c0b3197611142d6807b0212050434a86750b7a32e41dc87530db902c60138232801f003c14280270466003c0588cbb05320c8205cc713026502c60078285020e009c058844d08a6114465a8cb1196e32cc05c823b05b60ebc3258c9d0966425c389cf4b28d5192e013800f050a02e411d811505de0c3205cc0b119621144659836108a632dc2268cb5001e02e408385ad0b8232e41d8839d0ee61c4491e80b30232327a058c285001e009c058823501671714a2540b180520a140838109022e125c08c8493193a0fe464f8cb30c9616b46588c4d0a8a32da007c285194a0a5c65d8647194a0a5c65d8451196632c41b08453196e006c5d68cb5051e329c1448ca9052a32b405c80b30162041c1848c9f09b248f438987171f9e1e0c78e8caf248e328c0fa800f006a2f9c87b91c923792eb614b8cbb021211345d64bd7836606bc0da8c9d193e2f5c65650bd821204f280fc13d19393f4e0d4901e9dcb17e406f8cb89aef4e4c9d147c5888a32c236fc29b1aed08a62d682288c6f32c41d286370b5a16d465291d119461f1431a880a8c6f32c41ae8437074a03a41ce8fcf0f22202c3268cb90c6e1b147e986df195a01f477250ad995e32c41ae843700be021c1d280e90212113c8568cbb217a3284872806101f6528481f8701053e32946538cad0b6a069c62f8290a1cb115c1ec50bd88ae04341ec50ad889e115c08482a129420f627e2cfc519413f8e1ea810300e53c861508fe283af32942d68cab1e4246b414d824f194e1fb40eb8603195e40561578cb2845708ac0da81a9195a328482990bc9b23419c655422b876603a4222805f052601f43d586e7045640542da8ca523a2364280ac07d0526111407483b30db908ae02f80e90e0a3eb4383877b076604242d687f529e60e840068c9d0956050416d822b272d3f4e074805f021a43dc6508caf03523c6e1d38fd284870a74163824f089e0c0c659902d0ee63eec78d8ca70526180c1214f1b889e32cc816877b0dde0ecc07482671b2343946514807994e07cc384c29327b10c0e2d68709194a0a7494f82cb058e536c31385f9060632aa384c5ad0b6a3c6c65d42298b6a475465241bf81fa01ca0bdc109050a0a34a508ca881d303a40768708821332c40848ca502f632740e28cad052a08a465a81b9194203b40df8be7076610dc92785b5197603540699014837f06fc6c843d1874e42b20dfc229196a10dc0bd8c9d037e327c03d81a10212329402e81b9194203b40e28cad052a3f547e781c7196e035406983a5095a0e848df85ad24a105ee1148cb5086e042465284b1029a32840bd81b703762f9c64f8cad01d2201a114d4f517ce04346508f43045232a4a7a8be707a2439c65c8109194a071482e8cad19460a540fa94f704490f4639a877b258a439c65c94f517ce042465283a507a232c465785b3250612b42589255196d08a68738cb929ea2f9c0868ca1021232940d0828901d64b141d283d1196232bc2d9835d294e08a42218735196e1dec0e3839f09623272962d4f51b222f9a92ac1c71939439ea7a8be707aa364606080729aef099c87342298172042465285b3088608a465b81c70392327416f8cac8e1f03ac0738709994204345f34109821217b46bb4109a4aa0422190c321195904260848cbb1b222f9a161c3b71961042664e80d30e1208cc16d8cb124aa2f9c0a58ca1195606dc0de81bb021232dc65682c3212d1c26060801703e253e4a738be685871c243878fbb0ef653ec0f981fb0402328c65392c5049e09441618ca8a9f708d42d685c1196232e422183b929e553e665081bb036e080418954f78b6632c2a7acc0502ae06e46504d91a9ea052c64e81c5195a071c6c854f5994206ec65681bd1b2153ce25983a09aef034c6bb8232a9e3099c16354e38402329c011801d052632eca718f41196e12cc65854e3850e538c65454efa96617b492a5299877216cc94c546f889e32da92acc9d21330434a774f9187661f52798c10d194203b41d283d3195e1ca43e294dd0ca232a47988f43829a3272798c5ed24a91f16020835d01da10dc02f87910f2a3f3ca37924b073a327425584ad0b5a32dc8ea81c7194e01f40fb8293001e1c1c08394eb028517ae1b0839c821b32c40bd810d197250ec03087c5196a01b4657835d1956417c7988589002e00548338c9d09623d0c7c8823525660a7465d85eb19513e4611893e920b213044fb4f439e62005c0868cb90f8a32d4036905f0b1205eca599255046e4fa43a544e58d8a) (ReplayFast.packedGroup 6 0x3142d68cb1064632e40868ca10212151c2a88cb70e0e0a1c1458ca7195a52cc93c921f0a851c1e0d283b1086e017c38387710f56002c1ce47078ca61d240ea82ba852732c419187071971068e65883231972068c65282930e0f03ec07e8ca9196a0d6c69b429399620c8c65c81a3194a16cc0bd8cbb28760434650806102120a4c2c48ca902ba0a846268cb501b232cc21b83b108a60d8465b839d1e3e202a2c4cca502f632eca1d80610212162406c844d006632d22c4c323197232c42d9817b1976043465082a7055a329c65685591ea62022149ccb1064632e40d18ca50b6605ec65d943b00c2003c08482911952194c65a844d00da036465782a7055a0eac6538cad0ab21cd4232877b193a42ac9414291996205ec65d8323197250ec0868ca100c204240ae82a1189a32d406c8cb301d210dc1d8845306c232dc1ce85511f9e1e442318c11044301240f841a382f632ec0868ca1055652648ea92b3238e53ac6538017194607c403e8cb100be0c8c65c80db01f603f46548cb5050e094421b91f482f70c8c65c817b0b5e32c20bdc17b196a01b40d182210e52328a110c17b196a32c42228323197201b465783ab06ba0e743bc8fad0346329407e822119520a442ac8ca685230a6ca7841a3852221846588445064632e40bd8cb500da32bc1d5835d073a1dec07e805f021a32848ea8ca705261624a7587070e1e32a414e91d1046a068c8b282c68b134754653929f253a32a413d8ca304a22692148ccb1088a0c8c65c817b196a01b465783ab06ba0e747e7805f0c5a50ec0868ca100c2003c08485cd0b12011c0fd802d0b0217247548697193a3e5ca598f99034a32a46538cad0e1e0a422c4c62d064617340bd8cb500da4fa4a7781a3864632e40bd8cb500da16246518cb1088a32bc1d5835d073a1dcc7dd80fd28760424653874b03ee40fc14e844919660b1c127870882f73c1c4308cb1064632e41d8864d01d2111402f943b021a3284a6e87910f2a3f3c1ce83a106c212ac25684b1196632dc64e81a3089e05ec3834f0799620c8c65c856f195203ec1d8864d01d21114316943b021a328408485cd207e53743c88fcf073a0e841b084ad28de32ca69bc289086e0ec42d987a50f223f3c39890a8864704346508f43064632d431bc3d5037d0c8e0848323195243dc07d943b1a6e313431b8cbb196e113c8568f9d1e4a328a69bc10d1942532c6594637864632a4a1d8109189a32ec1918ca921ee32bc07d810d194218dc0394c4d88a20a84a504759801e42f20d1cca1021206a40d18cb7193e113ca3484eb0a790c8e6588323195e1c4602490a286b704342aa8ca086470d741d3843719560434650800f021204f409d8fa709560b6c656839b0eee1d6419142a5886e0e9c8474075821a328421b845108a632cc65b8075239215443d28cb8806732c40628ca50066328c6268cbb0f8615bc5f38cb91e6201ca019c28900be03a4219835b197611442298cb3196e01fc1b083af00663f547e784ad073500ce0078109035206cc6508c9d021a0a945f3946b0ef21dec7d686ef0e2200ca626c2b101ae04247c490f317cd1cfe65d8453196e07cc02f80e9086607ec1008ca3194e094439f8b27a1fa28fe0d981b529d11dfe084903f253e03fc650872d99560ba4a734713806a036c034471185b604ea325d29d05d2301227bc035051a1c3c6118069194a1b9c032873702120a348c98c23194e51b465242c39972192c07e8be709ee0b0c654464b997213dc6548fdb17ce0b0e272870f089a192c1618ca70dce1c4465282ab201d0b0e0868be7020211340078109058601a46028037027a32bc1e7872c8e23003c7da85591f4216b416d9081193a0b7c382d0951959192e0868be70202113404282a720ca301227bccb91fc62f9c65592c109cb055c650432188f6144423f431385de1392152c00f021242aa14ccfc3194108de5f3870f1952003c08482a1053a0a6c65d8ca5194e16c42ac87350ef632c41dc91bf095604f460241d78212036c0748cb528761c3c6548f2119760364658844903ae0d84659422986c211043b8839d0b6a32942d6946b0956017c39b807f0452329c301823719520a7411a81f3048908de00781090e1e1eac0d8901e84530d84220877104520e720ebc3b9232105760818f20822f113c79d400f801e327408b909917cd04ce2da8008822f003c6024009801252941d140bba14e32da058d02d1965006e00d8c9c806700cc03440af912a00ce0028222803742646028be6801f00cc0078cbb054e04541568312801f003c3978033016232a414e8ca5053602ba007c115193e00cc0588ca90536329c14e8ca503f2006c06b800f020e00a47dd8711048a0574301864a816332c40588ca50e1e02ec5f38cab022a327c08b800f004e0ba40998236817700cc06190c681631f1402e870f003600cc08a8c9f00f6003c00a87050ea23eb40588cad01762f9c0868ca11012193c3288cb91e5e32d205dc01b00ba045464f807b001e3f5465883b71e0d02c615280af994e07e46078cb0803700cc0618115193e003c00d8021015e06bc0d181ad196e32846568f41021a0aa465d8be7194a32c41db8c22806732c40eb8cbb0042006c084803301b2036c14c8cad0162329408a8c9f001e16d422283211942068c05d432181b604346e783af1846)) (q (ReplayFast.packedGroup 6 0x4682001c0650212000c65a8fbf196632c40018cb500ca04240178cb7089650ec06c402f80162f9c1db843d00fe000c65a806500ea1c3c0058be7005e0b0c65d828d164e1b7481285ad006a471c651402f80ea002c5f38109287603642268cbb0b5e0a345eb89268007019403a800b17ce04240178cb928760f2c06c815d196215bc65d873f08a6114411d8cb719660b6c51f92b7096602e4a3580030ef61bbc7c8415d997232c42d6843300162f9c1e580750ca61c3c084856f1976114c2288cb7196640b43bc8fcf0ea21e443d2880b0a8e32840f783351ce20af4653824f1e2d00be03a8cb102ba16b42e08cbb051a19440d1870f00162f9c7c8802f000e00dc01a87f5195e328c3bc859f03f61d4410f824f0571068e328843700162f9c1d9870f0dce1bbc3b887950a45057665880750562002c5f38109238e328c01a8f910dda1d448c782350e7e4892086c2870ef901d6654807500160a445f340b188f60c8423f8629222501d614e810d197201d40588cb100162f9c0ae8cb3034a32bc1d68cb1021a32e4058807502ba32cc0d28caf06ba0b0c0d18cba834b0f3c635415d9962043403a82c3197611140ae836101d20e743b98fbb05960b1414d824f194e07e438441a3888a3d34a3281f919461b7c65340e980160edc5f34075816232c40ae8109196a03a465981a3194e0214380903f194a08340318c9d00162f9c03a880f052a090a03ac1a5036201d20d1c1a305310a8616d875319390a660748cb3196232d414c829d9fb2329214cc23d02ba002c5f3902d0ee63eec0fc905519760c2c384829f1f6503a665a80b101d208341658293853e0c2a115c2db05be40aa106c10924ba1c02074c0b10212021c81f8ca5196203a465d81a3204e329a0d1c23d195603961a0830a816332c406b81a3059610cc0ae810d00162f9c1068ca51f863284072822b196a03a465d845308a202c465b8cb31f9e01fc8dd8243a0a632b2074c29701d108ae0058be71f863284072843301ae03440658059001e0424161905b08922eb465d8cb7196606a403f8fd51f9e470440184ab203d03a60058be701d20ad2058c00b17ce0b0c22880b11969083681d86c101ae08ac1068fc4845752cc7cb8280841b002c3968be683470574658800b17ce068c65a820d218641542288cb3205a1dec3778f91006a328c13a8242841b10cc658800b17ce05740d18cb501d20ecc36b927f01ae32ec6078ca5041a32cc2278cb70456329c92182cb04874344655420d886632c40ae800b17ce068c65a83b301d249fc36b8cbb181e32940868cb907c6090c22a41a3821a057421980d701a2032c65c800b17ce042416190cf20b6112465d82c7196e32cc0d18037006a32bc65183cf0b3e09d48bd86008347093c86781a3194a083465186df194e180c3f6420da492361410641a386c2433c0058be703460e8c3b98fbb05260c4c64e814b05310a4e7fd94b3100d068e0078109034508361b0824f249207d4a32872f041a0e947dd85870c021c248bd826b194d01d603a8cac8523055c14c415d82ba32942d68cb10b6a190465d415d8b5a0a748e891d5253e057465a90cf058e0a043138f831dc905762d6810d197247546538641197632c40058be704560c0c65b410d80162f9c0078109287604342d6815d194a1dfc8e88291194600d465885af077232ec034845108a61b9c6598cb70ee251ac0d1ccab09664a14a6f415da9ee0436086800b17ce018c602410d821a17540ae85cd02ba043465d943b00162f9c0078109207e32c40d18cb5089632dc149813b18090a4e0058be7062630120d1c00b17ce0ee4a1d800f01d2068c6518f9703f61a5c8d08caf054a00dc3bd86ef0fa90576a1d800b17ce0574652877f23a2328c14881a319610a460058be7001e039411bcc051b2232820ebc2030469068e0058be7077200d4219800f021223d40348cb30dce113c3b88cb7074253cc95b94de82bb043465d943b00162f9c084829702ba036411b8cb1088a068a0aec29700162f9c06b843302ba32c40d1c3b9249d05760058be7001e042460281d70ef23eb4852813a821b50ec0058be7021205741508cb501b203a4219845108a632c46598cb7205a01fc3bc8fcf1f5a068c47a8035194647440868ca483470424a1d815d196a002c5f38451196632c4816877b0dde1de47d68fcf00fe114c65b8433079603a4150810d194a171c3ea800b17ce003c01b8035195e328c0bdc1fb234104360058be7001e04248dd9299195a0b6ca70833300eb0d1c650400b834616b40058075052232a203ac00b034616b4658817b19760c8c65c943b00c2003c0848075196a113403680d9195e0aac15382ad07560d746528ca7195a156439a84650ef63274855839e80eb002c0d185ad196205ec65d8323197250ec0308109086e0ec4329858905560364228807519661e441b08c5e8017068c0bd8cbb052632942e385c5064632e407d8ca901fa32d43298cb1076210dc2d6810d194204240058c9d06b61e943c887931f9e1d441d0880909565394656400b852632941918cb901f632a407e8cb50ca632c41d8843701b6068c2d6805f021a3284030800f034a15443d287910f261e347e78751073a0a941d0880900160d846578cad0f5632cc02494e327c515460d1817b19760a4c65285c501fa32d407d8ca901b6) (ReplayFast.packedGroup 6 0x32fa366c48923d2192e29690f1055e18fe9518568845713f411544bb897615aa319c4bf021e3cfa301c1652731075e17c82fb0552075a2f6cdf31b2e052c62b45e7a9660c2c18882a903820cca2e3c59b0bf5162618282d08adf126c3614559890e451c2508053072e00a41b384b9097e071c910813a8aa33e4c36645338da21d12291c319062e28da27bc089197a363c12e8d9e89cb030c8604465824a047c7b344558c624b821f8c44907e1111e21f91aa888714cc26043e9a33244da1f3d12b0432056a1d1c11102d90e7e025934a873b04440db816c871b03cc053c04b014d0dae24b84951e190d6e1ad85d70bbe276a1adc9dd0bca285a1a4c5db143500160028bc70692179c2f08bc486932f1c5e68587178e4dda191c5e320890c860138015043d0c4e0238070860744ac2d342df88be1952163c36b07ed0b0e3098dde857b281c2bb8a02857715ec2f8838c85731afc21842b5a95250ba153c217024a0b5a151c1cf06761da428286ba854308bc94391a0853b021c227919a801b00346838cf104a233fa14cc6bd06a50a461488ee10c9e3a5a148c64d0ca23a62131cb7b0a422e7212cd437174109161228d3302aa309a122c14f0292302a121cf4f0a8508ee6ea8c99028e35ea11bc0d3046908b6314847a84570f9416684de845318642eb85750caa48042c5420d80ca05ea0dac825187d06b624390c8834f047c8aa41a58632188c046850504c5068e30893de82bb0e0c60f415b8c4e16a2099c66f0ce23d8208bc485211504361b783e31791042616b836f28a9041679493da81d30c549b740bb82564dec16b40b7842e04ac16b40af805a3bac1be8c2e80eb18a4132403781ee0292019c6291f5500be21c81b50f55006e15691b2801f10e4071840109b2056c38b87150f061bdc1f38007012100360068e7904b238fa006c25d04aa38f2005c6bf033d002607690cc800b2cdc81a917f1689000e20c91ce8003006c001800b17ce000407f84e4800332c46548005194a0a243ac84ab00021b9c3b88fb501d200240198225001a0e7a004c75909560004373877101d232a40028ca50512002c0018fb5001e32d408284370736003411182db2101000600781090276002c5f38ca9000a32943ac84ab0006036c05f80bd001e0b6c34c8001196e12d41db871300d2328c01b8f45234232ba000c28900162f9c0018443000206a46508dcf075e3e44057800721b21cd2000c00301b6002c5f38059001200cc65a83b30001001600781090bda04ea000c6fd00023e42001ccb1001e042400180b7005d000e0018ca5000a32d4019800b17ce01d4144870f076e493a017c01b215600ba019c5b5006500be00d8063017610f40178cb28177001465a807500063294144870f001204cc019c5b3058632ea017c005196a002c5f381091f7e0edc0028cb500ea000c652828900162f9c3878c2319760b0c15385b3194e156439a8fb50ef61b9c1cf80071129001603a8003194a0a240058be70e1e04243e18033076610dc65d924f0b5a00bc6538085054e03640318c9d0176206c02c8fd5204a1bf439880050262088a05dc1b1017632b2017c003194a002c5f38075051210dc38783b3249e16b43e18cbb006600bc38240bb836602ea017c003194a07e403e843700162f9c1d9807505121c3c02c800f021200bc7ea86fd0e6212ac1158222805f10dc0058be7076601d40018ca50512003c08481b1193a00bc11187351f6a1b9c44a8007027a12ac86c402f83620a82001c0750e1e002c5f38059001e019400180c9050a0aac15182a91976329c656807d005e32d421d865119620ecc2b7810d1972328c0fd8703022e16b42e1863f0d8a180c65b8cb323420d2478d8cae822f002c5f380750e1e000c14282a3194e00bc65a8cb107660434651864b195500be0018075005e0e941518ca700fa0aa465682ab19760a14387800b17ce05743278cb9079e32c4657844506ba00dc03490250dce06d40d681a70ee208a465b8c9f19420e6c659855f0956045a0aec285055632ec1518ca7055232b40ae80d700162f9c00781a3034a1d244048236834b01f4387800b17ce016408487370ed61eac9d981b5035a328465b8c9f0abe15041228ed509aa00341f48cb283470aac3e28cba82bb002c5f3870f074a01f402c800f0c0632cc1578caf006e01a437386ed0ee21d440ae82b910120aec1278cab19420cd48338c9d03621eac2238cb70abe099485d415d874a18cc317908f1961043601a825103ee40c4034402f80060a8c65382ab197601d4387800b17ce00bc65c864f02ba328c7ee810d0c061d3465986eb055e441c657415d80ea000c1558cbb005e32e4327800b17ce019400781fb02ba520465783c513c105760058be700060a8c65382ab197632cc3018cb10772277a017ccb102ba405400182a3194e0aac65d860302ba00bc06b807500162f9c0d18ca301d213da0d1c59f253a500c2fe415d80162f9c65783ad005e000c1518ca700ea0ac40ae929d29da328a0aec00b17ce32bc1d6803700060aac65d84450546329c03e82a9195a0a1403a870f00162f9c9b39024805f000c1558cbb088a0a8c06b80c900ca01d4387800b17ce16b42e1822d005e32cc0d28caf006e0d741d69050805f32ec65382b100162f9c30189df075a32bc0178ca304f609444d3402f801e))) (q (q (ReplayFast.packedGroup 6 0x3bac8ad9277016648fc29e944500b601ac6c686c51b1101ae0358daf0d8a36aa035c653066e273a02dcc211b8237146c18da31b7636f470c81a9051a32ba01cd2a7008e07c406191c70d2e0f4c142943b00c207ec82e9013018a030482f806d074a04b401c805b0e1602e4339857b2522418c16994451f6e510ca6992770a7a386403581491a9d01ae0358653020f273c0e789848173011c0f880c3238e0184a1d92a70d2e05ec246867480d705246b0405ba54e011c0f880c3238e1a5c2d682db20be50ec036806102f6306408885c5059e016c0358eb108763ada035c437088a3af202dc05b09620e843bb870d029a48ec6ee405b829a383201cc12d008e4a9c0f880c3238e1a5c18e82f9059e0184023943b03e2030c06291c7254e1a5c18e901300d60fe40bd8107025a0a840d880db05b63f7c82e905f074a1c2c65980390232125c96a805b104605240008d471ae2003c6b9403985b64f84831824f0072016e0a681b10962052405c8d528073016c01c8ce91a06347c03f8428807306c402d8cb51bfe3544712828b00721b8265ac07900b610a40a28d6287f33c5ca6983f899671c2c82f843b086e32cc81b8e2b028a35d2659c435086e35c40a98e2480d74a9c02381f1063a030c8e383d320ba3f7c096806b0d2e49a42e482f920c619cc16791ef094532be02f807f1b920d8403f8daf198216bc7e84cad863e0c5c80d4c21886e10ec21a8ed28e1701b482f870b0556052461042a18d2e4a441504c2182a6361a385d05f00da35540a68d3b195e359a2f5c0471969106651489ab05662742155ccaf05a50a160368cb3050a374c0368caf1d750a1614282ab00d50a1602381fb195a417420c83a50e1632cc65b82d3253a16b40fd8233050a3e6421b805f20be32bc6c58dd11b8601fc61085ea883307ec0238363206e32eca59823301ae32e483183f30832105c13f4cb986c632e265dc1fb008e32b66568cb499730e141f94cb79b9a32bc75a4467887619442334cb5a95e08d2659c14d0e16417c0a48d56995b32b4385c70b029a4a9c0308cb30fb2043c17980bd02f532ce1678db49963043c7fb813c8e17400c714806d1c6210dc02381fb00c2417495381f11fbe381416d80bd0186036c67691c700f21a5c8d08107021e04440898d8b1bc602cc25881ab1c720a343854cad995a1a5c2e485810ce601b402383a505b6018482f82d320ba07c47ef8fb7195e02f4062830d1f4605ac08383f9196238747148d8b1c5a06c425880b8996305346e98dcd1b8636b4666843b00be01e42144cad995a35f482f82d31c7232bc0a28dd6995f0ba49534cad859e3b02636ce391c5216d46fb4c298a0e1b3c24786910a5a30a425e47458ae206f42b342518d3e1fc47d4874504a2181a634c7b11f521f4c8a1840324150a3e280937e848307e414782408c9b19346368651192d1936326864f18d1301e60389630a062d82655c6771ff132a622883f287a30f4488590ee994f02149574ca580f63f2a611c0dd1845328e06080d508fd20262a7854d1c61017602d805d1b390dde1bb8808994312ac76284c71661327e96585032275327680c92dc99133b1459184cf171529f605186292645296652c8b6b0c4629f252cc6210c3e2962642c62118eb187c4cd4c6b88ae1b5a62fd0c90ce62322627cfa929753136342851f0d9530fe33c8f468cb7117c32d472580261c92261c535098530e609b811a985315ac0dc8c0e8a570c7c7be44d980f6136421f852a984f3c5426046e188021b82608c48722ed1b8621a86e080d30e940344c0f9836079c2b54c0b8a064d4a603c5010a0a2612602c2cb04f52f9e0e9935097af355ca308d8a97a72f4c700864f1c652f4e329864d1c0d1546318855097a34bc45804bcfa21a09ea3c1c7831602073c4c14bc78c3a4fca38ac5090e29006e080801a8693177c1a44bad8512468a5cec305189d2dee1d88c888de318443784b3f89fa333a59bc61918512c9e283934e9017009c40542058b0e081221ec43d18711c5e369871687a310dc1e8426984d23e92592c26d1ef52c6e2289026961712b4a384a3f8d9e4ba2493c50922510e360c8838c873b062c1ce48f580f252fa20fc4871a9103de07b841e88570094215489580c2517240dc61325c50f1e30983c6901f1844585442981d610a2405c015167d202628593b8900f14448fb48038a0244ba276c4ed26651fd658d852116491fb62a68ea08fab03cc88647c580a23dfa3e1c59f0bf64cac30043c387860edc1d783a919090f0e3e183c3077632323e1cec9079232023c9c50f0d9e159a3c1c1d103aa25123bfccd704c91df629087068ef3106c86847718a2e434a3b5c651067d1d662f991fe848706f412147538c5a220a383c1d30e0d0b7e30d82de8ea308bc103474b8f6215cc2c547498da6144c8c191408e8b301c34f473f8af6232239bc69526291cb634a848709711ca633b92d88e2f144ca444715a1b60abc89447138632187436d401b889a006a387c3170db51c262ba85db0b6d1c1e95e926126a11c160988cc28e0712249bd909a8dfb306c23d85668def1bdc5e8863917a51bde3188635179d1bbe70b8db7029631f2376c50b0c4a0fb41bf842e807707d412e803b18e91b9e7e0813a8dbf188ca6446dd8c3218c497f91428daf1f7432a42298c6a08a227bc4f7197a) (ReplayFast.packedGroup 6 0x12342458217042200b22e0c72b200d16ee2e085bb24d5101606280d503cd0ff620287a708020ff468547a79d56101c68644059a1e3ae42028eac8a3b14743d340af8a2e028c0ce816121be0a9c16b8211015d3546094912327aa49dc02a921a963f2ce42668b1e962313345884d4f858a3a1a6a4c6730ba5351e0b683a306420b5a142c1e50ae100460088284994f0044653453d802214f2035c01100d5016e008805a836300440d846e180221b823e2c0110f89006e008801a8e9300443a4430380220c0a1b5c01106d50f9e00883e6853b004414e4d3980223d9a699c01120951196008846487d300441f44d1f80223efa683c0112341340e0089480815f00440574cff8022534a5cfc011173d33c6008912a99d300448ec4cd980224e6a667c01125e9333600894c2997b00447354c258022309265cc0111f7932be008947899430044a4a4c918022510a644c011265d31ae00893e298d300449e546618022198261ec01124512cb60088b2c9847004498c4bef802244d21bdc01106f52f5600892148e030044380442b802210aa5d6c011233929ee00891a6926f00448da49198022449a45fc01120b122e600890b291130044834487180223c3206cc01101b121ae0088ef6805b0044016486780223baa431c0111dd91ef67d487bc90bf0c5c0e7833e90bb50b417c42a3862e0a8a42dc6130c322d0242ac919126e0c6451848519e5a0812426c20925292126172949690830044051918525022f247de819c907f18a405182808f6b1b8c30c87b50cad207e3418caa8bd70f942f5456d88ae146c2b647c385662662259c2a709651ede6309423178d17466508c8886cb092428c80a30ba20d941b490fa8ba30044a21802d06124e82259c01122b244f4124805a87ff06dc0c581e6848b0df47c640cd9f722eb205fc4b307a101960088125205d018e07f92ce80c3043c09e401fa67e04f2008c5d10022162400f4011803e17441828010803b175c90140118412007c2e886d1019a02fc0318061002200743568f39048a06d4338867b0baa04a40f4850f22ee1b0c1b7859f00ca0ffc7c7851b043e09d41a9831d0d9620443d887b710b9019600f85d10da202fc066806300c206d4122812903d23ce4356867122ee1a3c337806510e21f0a3a9c5791da10dce14b8c2286bb0d741b945d190d61d4c435881f25be21ac28785d1099a215240fc06310ce133442a8d392522146c5ea930f10bd1eee3128efc8f6f164c45c861f117d1d4e268885a8e671afc1ac46f98da61cca26dc3fd09b519b63d894548ba3236c2e885f8868b0d1436146458d0e4daa2ecc2cf04f251222aec7b7011a1c840c443ff803e1e4c1e793fa866f14248ab42dd987a053c6bf412f97de053c27b40d19ec619c493b40cf8c4229ea00fc12f003e033c42f82dd01a2033c097801f10be133416ec86b0be62132068c85500c634e4948851b0ea5033e16e80cf00ca1734068864685bb217c00fccbd10ba007c16e833707fe033c2d680d10c92033405f869310ce3d8c31a85d703de38e21ffc337003e0b7406785ad01a219241ff85d710cd0ffe06680bf00ca018c63681ef29260ffc2ae8d9d0b6a375a2aec0cf019a0ccc030814f0962222463f43ff80ca018c0308c91029e366219bc0cf017e0b2c00f884900c6018496f886718020f7c34286350bae186419b8c6a85bb1764435401f8bb221ac96f85d5197a32bc06680bf0d4e21742ba82dd107e007c66b81e7262e49b216ec8670c32033c05f82cb1092018c03083150aba32e4600904d0ec2115c3d883d906de4a6a00fd2df10a232f442e88670c32212465786a50baa16b406880cf003e0074180884110c6161432283f30c5e0ffc18b881f0cea120c891868d0aea018c0308209059e163433687af0f761f1c2dc92e105ba08f437c8c3687ff186433c80610c5e31a43ef865508ae0f641b7945707fe17aa65ec5d9025e32f442685f510d532f696f806119770e241ee45d9a4ba19fc43385dd0d3e1fe43b487f11f5232e42ec883f0432189c13e823d0346218a2ecc5d910b932e6424806300c20acc6008c608bb3219c097884d26861fc43d885750bb24a6c1b785870d3a16b403085f907b932de2598dd6996b0dbc86d48b98c32186c45c4cb3814618a41414caf819a02fc0318061195e079c0948244995f018c03081b4992f1a3c3564c218a1e159a3a9c06517aa4c9c2ea875291cb15d42eb858a83bf077c4724c1980a64fe25ddc4891ddd2dee5bd8c9728c63b5a5bdd27116f632423bbc5f507121aa435e86bf22dd1c36354866f0b4d1c2e30d91fa8dc34f0c97a45eba286457c9c345c580720b422e1c9730a4e25a229ec08325b5139e27393732446286a273ca292362278a222ce350aaa3b8201cc039062510d603c807f19b110a6273844f27a10fe696a8568807307ec01c85ea874310d420084631ffe024a155c07d00f201fc67e42a18a1e12a2142ceeb094d00e602381f101fa00e41eb804703f601842e185bd03e202f47758674836350447f0417b896212bc749411997762f345e59213175502e62568db2816709fc35e857080d719d402dc497092a00b201cc04700c250ec95381f10186471c34b817b02460b4c030804707a60a14a1d81f10186471c95382ab018a3edc150870b007207ec82e80c11fbe417c03683a502ba)) (q (ReplayFast.packedGroup 6 0x45da817c48723d2107c0918d32a05b3bbc8b3502b9b3e3fd2812c81f1575407e31887df1022509c32b4ab3811e0dbc1c18ab3125a4df43418f031f674eb47d9850516bd40661c583791bbe219c93b5015811e1ca2559c6770db632ac3d986650d021a0c2c58ab2a023436c27c88b31fff12847ff84a8a01f1a542438633229d402e28a83831f1e0574a298fff8916377a7fcd05f29893d064bf831914e11b864bf831715f9023e04786e11e82178c6e24fef92d614145a5408f9e821b8428785e307b6023c7df8dd09fc743d42604fe18246122c4384fdd87061e9a7d0c129224630bc10e8fa09fb705948b340978a2e04a470d912305421b4c0f194491ea61b0c04b90109ec323cc88e88ee9e833f6c370c6e107123d0410a821d2876219c2ea8389094a3d842be8dde9fb738fc34e80df07b6143c7df8e329e9734e475c47158a5a43c438a8f4b07e53f6609f949b091a49da5a7cb7f22d62d3a7bdc60f21722da215dc21d05753d9e7bd85051ecd3f5612482069fa3142c3148431084e028404d83eb0cc233fa7e2c11d066d3db67b68fc512093f2e27d895c9f8b13f44844f6d8a0a13fc4f34eed921a14144f54ee194ae25d2705c4cd156537662668ab698df52e406c4bf19b62053c63740bf9c2638446728e0b1c1a02fc6c04b85871601442544a3b861651641994997a63a3b823a7c30d0616057ca3b80d882cf0c1c92d411b892604d40b3811a82e31d3c0b88bf11bb1098e131851f1709250e7768f6d128123f64cb8901062a23f2491ca3b12460c544a14a3b862e0c6451d4fc382d64e626b3cd6705a13efe34a84870c66451a7dec06505ad3ee603282d29f6f07240e284c0925b24b4281850515490a3e14789e90a062412431d3ef10c53ed6194830a925b24b428089309f674eb44c14fad93de141448846e18dc217827d5c90f0a0a27b27d2c52d09753e8e34a84870c6647a27d0c21510cd3e761ca838100593e4ea1d8517025250f489184a3091a21c2370c4d31f26134c34e8d9d2876133437089d49f271a746ce857b22fa1742524c505162d290e7c88a430c2a29227c8c6170c462c5a7c4c4cd13a93dfe31490b899032d644b184fd12f52d6628284ff16b11b862bd8695090e107c60883810dc1315629a84ba91a331544688c81077a32327bed33718ee0ee47584f7b92ea13f44af4f6d863228e27b3c4ff16a93d363128f6c9683244c18c89a894973d345a0861714953d4e944804f28913d36308861d1491265e18c8317132d172e69c85ca9e9710142b44f4786fe168a754c4931e39389643384a09977189c88943db9c4a17541ed850f197617848b688b707121af41ee90030ae211d47e34cbb9c4a50ec9f0848b091a21c475448b986aa15ac45c857087b738941ed85e107123d0410e943b042a219c65d8f0d859e129265dc3db0bc238941c48f41043a32ec0f880fd20be417432094331e1a4e1470b8bd320853c36a1d85d51e1a0d6435e944c9e87189c85a4cbb87b6178471285d519753d06a1d85d50b4e0b5c792c57d1ded17a606180d708f917862f0869d172d17862f485e114410f6e71285d50d2e15ec7a083890b4e3d0c7128f251e8217541c483da9e87011c0f8803921f2172a7a0cf411d893aa62bd8697287617549f48395276a3aa27a0ce250af6488279dc57b072a3aa2792cf251c493cc622692689e4b1a5c2ea926924b2113411886469e43377c8aa4f1f9bbe129a261c48709853c7634c94509e37073c4c04f0da85e511409188709e0f21c42be8c689def15fc6ef41ed818a03540f64b6794a62d948db8b669ddb0c5418b89209dd70de461e4ee58056006410f4ee1a7222e6a769c75b05e93b4624392a3228d3b2617f942f29560bda75ec0c125613ae624486749d330e2c74c83e09d5735040164ea990ce465a74cc04509493a5e18b94d69d270cbc749433182d20cc41864e9386620362215c019085539e6a16830c9ce30b94805813c9cdb19cc2c084a31bbf04ac6ef4e6b8a1e19cc2c08d41072e45da42ec85d061938f692283f29a8335042514e2b883e0e5c6084e258d3a037c71e86990d3a50ec2ea8e2b1c4a139a715ce2b0bc638fe2688a12850b21ac14280d89c7b38ac2f18e33899a27f2716c32526124d52715c69d01be1a742738dc51ba21a64a1d85d51c4b143c869841f24e60de409b802d1a72373270ec52d242138662668b8e9bbf048c0164dd59a72511a6e9c5070ae215ac298886a9ba313344fb4dcfa85a0bf26e6c22f288d372602d83e89b8b13445064dc1821e0bea6dec32d01b136be4958505152d36762738d9c9b5b12446994d9d9b3a27826cfc7ef1de21fc47d484551627462c8b9494f90ce09124a5cb131296253a6cec9db1fea1fbc77887f11f5219f46ce830b063a45cc4ef4d9d847a11544ef4d998cc20c2a420c519108112ce0b28e6d096607248b344bb890e143c25d4d9186de304225dc4bb23d12c7618c936e8feb1fd428f85271639363e05185190335362636a8f0a9b071b4c7f747b58c621ed23a4c1e323c61d2438b4d7fa60e0bf26bad4bd00211c1604687049ae7140c6554d7180aa219a6b3cd471eb9358e3d787c725c1355e2438d329aa7219c2514d0f8d820a0a686c95709a22542589c4ff0a0a2c4a4a5c4fd1295342e68585050a062c52685c9510a02252a3d3c4a705ae) (q (ReplayFast.packedGroup 6 0xdbc2878683011e1a7c3fc876921623e8c46d9051211e4d04825898a8e2b1a0c047869f0ff21da43c193511305095e0898adb160242c47d1850f18222b9458688db06de4d0458441ad899a044c341808f0d3a2bc434f87f90ed2386c825896c82273fb426884d3099a044c04782570e2a207c0d688310a1e236c4958daf152e0c5c85d4831835a24c454d892d154a0c5c1c48615201e32ac33f8abc903f134c266892f15320c5c1c490db155e13fc6ec86110e511c565448a85151a1b8628788da84af3fb426884d3099a044c04786e10e2a095c608836f103e23dc54e481f98220dbc33b90b10cfa1a7c78187f112663a5c5534257957624c412b8613062e13e461f8cab06de19fc8078abc8e2b134c266892f15321c5428284ff154645ac5574715862e382c30987288dc32a245428a8d151e30448588fa306de0de45438a910e2a17ac545425795762ac43098fbf21a64d8c55e4167a092317c864838f1fc2307a089c1670d06023c34e84cd09a6134412b86e1103e143c0898c11035a236c5218e1b10aa1b344a58caa8227059c26684d30dc2023c341869f0ff21da434e8113148a386c4a681cf18c22c82089c167099a134c26882570dc2023c40f86830d3e1fe43b487f10fe619dc45b838922ee436c089848b1fda416448e8617195620c40e794d709fe31845a748319062259c438945b18be256248eca5b123a298c27f9076903f1a0c047869f0fe219dc49d81ad14e6207c5238b15062a0994a6b8950903f0e2446d877109f2207c18b8315123d24ee0478a5d1d8a0c5430b838904ca32ac86d871392d213fc5bb46e184ae134426984cd02ce1a0c04786e10a1e1c4c46d81ad14623e4434f87f10fde3ea47788ad88e271a0c34e8677146a2b4c1c490db15d62bcc34f87f31c3624ec27f87128dc3023c51b90b50c2e13e428b8a3d1955095e26981670d06023c34e86770d3e1fc43d88e1b0dc2095c608836f228636744a18c1121620de452987151ece1f4a12bc69d1c361a0c04782570d3e1fe43b484cd02ce430452f896b039e31845c746e18d3a386c341808f04ae1a7c3fc87690fe2134426984cd02ce1b844a08a47215a34324a0c08f2162294c4a0894326fa40924a0c6830d3e1fc4781836f21a613e4074881f062e247a370ca5d1d8a37144b490590c2e03a427f8ab321b62dda12bc4d109a613340b38683011e1a7433b869f0fe21fbc3d88fa91de2095c70d89410dc230441b7914312862b5ca6b90b11f462d9a370ca3315a5095e56a8aed21623ddc5708a3d29ae24fa0b3c69d02ce134c6ce8683011e2b4434f87f90ed2412c341808f0d3e1fc43d886e1099a3fb45718257182242c41b783792692450c7e54257811e1a744b5861304ad2b8e341808f0d3e1fbc77887f11f521ec4370850f1fda1adc5718c111f7e0dbc8a191b713112b8e35b84cd1fda1a0c04790bd12d52b4637084d3099a1a0c047869f0fe21fbc7d48ef115c6086462f90c715a22b4c30a8ad99f4646dc56c4ae389a6367404786831fda133437089410d3e1fc43d886771b22535c57e8c1121620dbc8a18ae295fb13343418aef0c262bf26c8c08f0d3e1fbc77887f11f521ec428786b715fa30447df836f228646dc5834afd811e1a7412b8aee928324ec6c889408dc3134426984cd1fda1a0c047867715fa1a7c3f886e10432317c8638b151d2e2542370c6830d3e1fe43b486e120962542370c6830dc23e1c858934d103e13e49be938f21a53e1e34f87f90ed21fc433b89691706535c30985771e0a2d241048629201609247c346e18d3a1adc12b86e095fb134426984cd0d06023c5768ad5218e430c57e50c784320e241f350c3a1622b8430a90bca183023c3418613217b15dc78282092129095e2bb82571e0942ee30a8728a16b2bb446d8ad49b23364478150b39432186451250af83a228da856c1cf240d42ae2bd917ca15323a488b883aa14b0c4c851d21d05ad426610a8a78a12f32cc031883ea12b1a7453c4c6ba50231ac019508fa096263a83bc6110e1d3f2e40f87151ecd322691683ad18f52fee8f886272802322256fc617299128ce51a893b15de28cc58e94d709fe2b7c8b58aea9193219c124924c90fb21f452a88c91e4a2fea4adcfcb12b5251e4a381d513090f9e90780b707cd3c868f88627289a45947905065a0ca073c9908afca0d345ac83b4caf81ae32ba6cec69d1b3902be09480ae90a31464428446781de119a7d0c0ed20d12fbe7a38bee98ab47b47d044c389863152472c61911c9422e2869152826717d4099480b8052202a7a3c57d1e8d10d603d8434a10319846664cd9817a33622acc6910ab141de28a94d48c0b18443024caf819632ba650d43b194100260d48008816b03ac05a400f835e003a7b7c1c91edd376e27e8dda973f4f4c5cf5069886e42ba833d3d328f90f9e8f883e699ff4f4c67f47538d161d4a5e8c7830c2641940e7932117a141964a081d512fd0e9e7578eb5074e3aea82dd49b05a5416649c84cd146528f6291893e946728d418c893a928b13445804939862a0c5c266891c9237246c49c83191465246e18a8317123524964928a3d06322512492c315062e249282ac6711a91414e00c80a100a64c8a828c9611552412e0e79350a07f0e341ac503b9fea1ed43fb4f01816e3c0281bc695206b121c79f5031a032) (ReplayFast.packedGroup 6 0x2a62154c2a905d5152e26984cf1429006e00d854b00362aec5688acb1516006c167837d03c61b4c8c28f5295a3448c00d4acb9516006c7c98ac78a2e1c9484e8129224635c42514abb8e920df22bfc2d70afe15f40324a9f8a422762545d3d7003513a65a28b1908be2cc2103d4611869006e27482071576006c54f8305152245941c784f7149b023c4f144f794962afa274c2071576006c182859b0607278c26889d8840f2aec54f80270036081c18182cf03fa0cdc1888fb502d90c0e00d8027002e50ec18283031521081e55d801b05fe2a7c013813f002e0c1430085ff042a350c62f857f232a16a436090db094219c41be84e9299e2a2410382011f122a845918a4d026213da274c01b060a0df4300857f042a16a436084a10d7a30842b884e9283d081e1038a8b0ba52afe4e9899913c6240c2828ab186321ca22cdc3050b352a7e00d943b153e2aec55f805510ce0b3c5584abf803650ec182920f1f3a2a4255dc01b060a1742558c30524ee0df254fd43b153e2acc5584ab58a0a2c72559c48b1bbe0b5a558c01b060a45dc1be4aaf8256389254fc01b060a0b3c254850f06f9298e43384a480370b6400d43fd9b3a293459c8b1912ae19e40d24243a85a0bd200dc2d114c650ec1fe801b0486298c02a850f20da0b4c10f849d03fe3c9c7ab9113083a2a663f58a919b3a278a531c2430da6006c16981230c8a45dc245943b10e245dc33886d30d5a143c8898bf705a604ac10f913114c618ac011847308d63662531c6d309ce444c4688d9d16862a6459147598c822344a3f8b971d8119161398fe88487090c1be43fd842a0a661c08a728037006c16842438d3a0cd4121875880370ff400d8219041217ec7ab800522f209d414c831d0c8a17462698a9087fb006c10c85fb27fa0df653185d08037006c1be82170422021c539836310ce45da1bec01b06fa084410b808714e60d8c43390db09423e341fa86bf1e9e0d621bec2bf0422085c04388670b0208648148f270b92173434b8f9680372abc10b821104320ff41be86bd0c520a641ac8725297a219c1f48a9f15621bbc30085cd00360ab47f28c2095632abc1fe837d043218a414c831d041211dc377860109ce1fac322c64513bd0df68bc821104321bbc300837d0dde1fac2e843fd955e085c108821907fa1af4360862905320d640dd8ab105a6048c95291771cd61804338848b10ce3d2406486470b912ac610b821103d202f471243fda2f22abc10b821115620b4c1fe808110ce12847c686bf207d0ff610c86ef0c02139c10b821104122aa413f808510ce1284837831d07fa0efc3224ab188ee1454a298e24955f085c108826704ea0afc1609179155d0df623b841b06fa476c5394aaf955e416c0da83470615298e7628a62955f511421581231bbe3d24063922703d206d2554c515085d1bbe3688c9686e716c40a78db319860dcc6db45b1829e365a2d7c5b118b616bc62e45ed8dde51ec2f64849909239e2552cc970bf52a8e7fd91a506ad16c62d88bf293df023c51343fd87fa27ba54fcf971f320d4a54ec47723f220c254dc267278d19164f089d50c8a276a468c8d116f52a665a28611167218ac1ba86870c62313c80f4a978bee2fd2548c4cb13fd05e6369834b02f2112c2b5459b8a1e18042cd9112951f378463d48638ce619c44314a8b8da6309422685450ad52a2608190ec8c9b193464d4a4387663b8a02bcc4900ae2ff21dfca43077e0f2c1de8c70877f31ec1df8eae950b3df454246d78c621b5a531c4cf09962e2a16cd21d06260b6251ec6252171090e18286d11f0a16243568f3920b619c43478a3d05a6190490e8a89048649bc5314a8985a648742fd859f21922a1e23b83c284872cbc4aa8b2103a22cf41214a8598f63aec1d98eb484b350dc12c45818b02160c539cddf05a5298e6db814f18f9296e4de813113fd29164f983e5141524ee2ef8a2291e307347f3856884b32e2429382588eb327343ac8a4485770e242f882bb23fa4fa436082cf1275090e2908e1704863afa3acca27144a0c143ac86d1210e162479c85f50d5a19c447882d300a23e0c104905b1f1e3dec0918a5b098e2844287917722260de41e983cf0c5606d43a2821103ca3d246504a5b803a2e32478cb9111e2131c5de8f8f22ee143c80c91e12225291e75b8e610b663b02522c9cd144e0c143688f391f06162484386ad20b61a3c51e85fb0d5a0b4c09586710b3a167c10c90c906262fb423b80ad036a3d3c1fa83c307fa2c5a521cebb18ee0f147564a3d860a1b44356868f0ce23ce428791770b8e1b0a51bccf1244128d69b2869e92b32d1c27f895892e7140427e850512e510863a28420946715e431c936d095a16da518c4cd1695260e3d88fa9228650249c3494b891206b41b184f4928313fc27e895c8f03242c27f8a0088834454970835f08821e0249dc215002124ce04280811a8924c6042808105011b363668c10925f45d42968fe292570e7c1f0491d818a029a459d1df116522de1248855862251641d148319e8e21c45f7481f8542406438ac21105ad1a0e312928f1875095e1bd815a835b12249d88fc88227044c0d684cd09a6134455a8a9f157e42c42878c111f462aa446d836f15964d0456341ad9fda06b426884d302261a0c04782570d3e1fe43b48715103e412c4a9481f9822)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2aaa58bc2d1042229ca58ac4cd12d1297626884cd14b92c3626884cd13e92c1627d850113cd27be80189ef03e12c062668b8687e311bc1f84a7d8a3229f257ed20f206d1f560f380ff0faa09ea576c2b314bd1f8e30e87e295d74b1c30992d2885f48d421746b38d661b6a1d3ceb51d5e32241d3495d85624d12037c0bd00dd247e287891f18411176230845d12b92b8e1b7917695b70e341cf857082172b5c96a810b125d2b661c08dde95af1bf406a8c0e929f04ac4a78dde95ab15cc896424384860c32520c69d09a62c7a4c3c123025600b48098aae86cf0d9c2c2491fa5aa24ba332c1d5123d0d563328354884f00dc21349838caa115c4c14949956619d20c1c1cf0305247e0e7891e8b37187c35d45698ad225240ea89868783166c1e08a4095a319e48844aa1a73209341d143c18b360f024a4c56912912a6656e8aa1195a255a54bc38329150936069824d28b12a4687a9167038a0c323f1c3150fc52a2e88f8a3a84c31414046826095130de46ef4a55876e3b6a522c04f1e324412103cab3048a377a0a8c151040e305a521d0d306f927be23a857092770f3c2b8492f8e8a079c2b848eb825613a2468c1ed260910c62188889a65a10ba406c0d7263d200624893688ef319c4337836c8a8b15142d38bcc80d70064015808700d60fd23acc5750b1d0f0618b892887770f041dd8ecf075e3b321ddc3bb07523b5a2d3c6190c3e2dd22d1d4d104f9166e18c8315129115a60e881cf1609152e30c880c8a8b186c30c8b6a89d3219c81844438a8a15a220bc14d1b61105636786ac87fb140c5a943558cf24cd21a8d0f5211a0c321a7ced306a10aa61bc83dc8533057c0bc42698d7e0d3c0cd417986520c3202bc4cd09a22d2200dd0a504d21b4c00d8057285e0a6434c81788533015c134801b285e1a6415a8487182248847a28599043d05e66088eff04323c0202bc2690da6015c00d92bb05520a6410c860106aa0d6454881791f4a0ff21aac26905520a6413a91788533015c13483550da60d640bc943b0552006c20a82150532304220ad2bb0c023e946138a9886ab50ec134805706aa0d1c369850f11710d5681e82690da6015c1aa80ff03ba32821fecc270fd50aa602b82d084d3015c00d82a904d10d2e2cf85fc85d73b6c5218c9a84d3015c169805704d20baca1d85ff024620c42a542eb8a2a006c243869505a23d1485582d322fa04ac2c0821f0c52476a134c057003609a4154c6d1210d09a602b826905a509ce091903484d3015c16882690432152a134c05705a2048c095801b2876355c2ff8477055221c41c0875882f34214169410b889611ea02bc0571eee006a02bc05702f2042c13482731eca015c0bc810b04d2110c1828a9884e7105c20a4269883a1de2085c1790886015c1a6943b0036042c4188f470f763d3461d85a3092609cc337929129060dd4789930c821705e402b834d1efe05e402b834105fe006c0858273064209a41ba830d21ea4b0c260426982160c8402b82ff020609a402b801b2876040c2608f2908964202085c10b05ad09a6810813a8217015c0bc8341069a0d2c17f801b11120c2c18690f5022213044978ed504d20dd2007c10b001d05e6221943b060a006c1fe817909d2087410a82190b360baa274c17907fa110c18282ff0036169c31390ab05d505e627483fd0886015c17f801b02f21b042d382191511169e56a85a489ef35f40aa8c9a89d3110c00d82ff07fa116456a85a687fb015c1a084e907fa41b4133830a87fb015c274820908860d0418288eb11a20c2c11e826707f913a616b844300ae0d041a6943b060a006c274849f10021b0c00281790fd60c2c13584f682f305e423b44e98886015c1a0834d06960c1400d88eb11a20c34088892f09ce36742748b3112ae0744718492f8ae215a429a8e6e91d7015c1a082ff00362226185830d053643d444484c08887110c182801b215617fa319c6950c65200690785f78256355a20fce31076638a20a8cbd702a2052c69e405780ae107c167928b003517ae2fb88eb152d178649d8a28883f015c20f82cf23d2006a2cdc57b07990bae3f582ea855341b4154441f860a015c20f8219003642ac52a4459859e453a20fc45900ae0b3c182801b083e00148a7836f08ee456c3f5947f1b3a2ce45958b430bd62c6220fc01b090e015c1678695083d116602b84430b2e0c1400d917d0bfd110e1828600883f129433a805508b10f364008dad00590bae4f185e109ed0aa62fe847715a1015e175841f0f760b5c2cd82eb0da650ec18282ff0036015c8428a8b184240bc28d87eb28fe2e5c44189e280af006c175841f0b360bfc49786d328760c141ab90092522110c2d385a5219648fc902860f090e12ec81781cd05520f3402b8abe879b0c144f785e1148a2ffc5114057879a015a2cdc2eb0036166c6084ad191a22a4220fc41f05ad2a2e79584c0883f0c1430084e705d61b4ca1d82ff0036483c26184bb083e30446ab8fb1151603dc795805715220f360a783cc85d70bac62f8ad095ab19cc3378ad38c660b5a568c3050a97152c5484acb8c26184450d42eb85d60b5a55dc4a10d8216a2545c5ff15310baea1d83050036121c907812b05d602b41cf8d330bfe3c8454c42eb8256483c00d848728760c1469985ff05d63d0c52aca550a962e5c55f42eb88ee) (ReplayFast.packedGroup 6 0x24ac46d89cd06620b5c49c83170d6e1f5458a943b11d622dc65a874a8fab24ac46d83db1fea0cc418b87f10f6219f44888d9f11f22552198c08912560f6c46d89cd06622514a1d82d70256483c35c86b70cfa3fd46cf87f10fde3ea477891b715e6045c2628aff15ea0dc624483e886630dc4a1d88db12560b5c09589cd0112143c475802b20b222dc1248cff0662436c2d187d5065e1af458f4a5d8cfa40aa4e6c8db12560b5c16883db139a0c5c243920f025650ec1f483431222297447bc36f11ed297634c8a5c939b24ac34c82d105ae0f6c044920f287617dc1a189cd11ee0dbc52ed0db171e4024939437192560f6c04489cd11ee0dc44df41818a4e06024a5cc1115aa488246dc2d70256483ca1d870b1256252c1ed88db0e51263e5728d9f15cd25864c7896091b70f6c7fa87ef1de21fc47d4890509fe236c34b8d391d72279a4c7cd9f12c5256e3b48c609297256c147894a92b7252c49583db1fea1fc43d884fd0a0a187c484895b1866162c2b98eb90d2e3eaa4adc36f2541252e495861f07b61ca23a5cc3307b623dc1ed898f1fea1a5c3f8874b1d71252628283549283178c4f8492b8112044a384c3ad0e1124764b9895a863714244a541ad8a1206b20e2c1c506351d462c187508eef13ec4a0473d84322fea1f3c21907cd09162458244826704cc3bb42518c2e09422ddc6970b751b9618b8c9e8c7b1844980401d8c320072012c0251b5913660628a80896750ec25941af835e1362076c0ed1fa518ee28a8cd886cb0cd478d434d8da63d4a18dce71292d096e2c18e6c83ef3e4c6a841a9810a0d920c0c4851bb5022604791230111025e2688b008113025c52e8ff5003619f412d943b05ae483c05b81810112367c7d9831b035234e40fb88b715662a246ef836d07ea03541d1830d063a0d3437241f784b6025c52e818101123fd433e8d9f063607dc00d43519e52150a0fbc50905ae436c595894b06f209240b48c3b123a09ea0d4c25b14ba1a74194818105ae50ec5b4801b0bf206a40fb434da08e147c08b8b8683533fd433e8d9f03510c6e34e832903020b5ca1d8b69003650bc57e85f9035207de45b8a8912562aba0d4d0db06de30cc2688bbc83030b5ca1d82d100360d341a08ff1061a0c2c135824917da2a241d180d523860f62044c25b012e02dc90782d7287629741948b691fea1fbc77887f11f521ec452f8ab5228646dc1b78b931a72022442a88b70ef22522044c25b012e02dca1d920f285e297416b811d1fea1fc43d88a5f06522da47d487ef1de22ad48db8b931a72450c1b79295180e1ca47b083510e36093c19a84890a123ae43bc827b06160c445f98089014e0c740ac80db1d7a1b9482284ef0c7a18ec1f18c2d222a07dc11f873d1f760c6c80381a903011de6a1d823d049244546ef83e30ef12e4e2668b92956b2f042638b9494bf006ca1783290d3a121c57e85f9144a450c1b784a1125724ac6874a5d8da6096c16b850f14b9025ea1780970652371204bc6d304b61a74287809705ae297656d801b05ae04ac168943b11d600ac45b824919fe0d0413d490f873a507a385c32916d10d561aa8caa84b750bc12d46df8c6a1c2a12dc08f04b631c48918afd0dbe19dc7fa87f1121e188452e94c9162929764f48ab51215243e57e8a5c8dbf19f419486770d3e1fc44878a5f14561b7c4864a5fa6fa2d747a08c3e921f29c42638a5e8cb7143c9af425b86521a7406f832918e2448c1478a531fea305c3fb86e318ea0c64486890b120a243c7f5825b0cb62d0263ac4d1134131c6287832926bd2496330892498bb12248cb4c5ba1f235221d0c63116d9075e09b81d681c7038c1d04c4f8a1205ac4a54c3f8c461ca2613d18726aa47546134a378c2250321cac4871e3a0e5451b4c3b8a860fcc4934c27a60e0bd24a6c4d3099a2532588c4d3162130961e785668be30e242f893e8957f070c06c432986522afc1f34b8f9afe0c3255fc329157e431c00d4abf8d3a0ca416b909523e22ce456c849d27450ca68918328924b42046c1487d849636621a1d1d527e90ca6194942f18be0d0c43e86970af64fa42f88eb90b521af436090ab02163b1243ecc5f065250bc047887d1fea1fc43f78fa91de2236c3948923236e249246dcfab236e3eb21a1c329072a50ec1c4808f241e28dc34e8c5f10fa2afa194c2d105ae50ec34e808f14f2483c095801b19e20e2415d85a90d7a1b0446d869b1d72261c42a824b171e0c741948343163e411437282630c6a09625c7cb8f0619305e33e8ff519561fc460b936f18e9305e4d1862313d52afe2e88abe98170304a0c4c05a0262d3a565cacb216524ae7ef892a97fb3f7c31b837497eb021404080bd019230125f9cfdf1fe209ea5ebc9ef2439299652e8a64979b3f7c82e827e979717a486742419fae0902586cb0d178b27fc2638a14975724544f9808d13552e3e1d1839d018247925bdc31718152dae5b58bab07ca2f2a5b3cd6325292d6e9cc824d1ddd2d4e18894591a8d2d3e7a290e0968b47b409487a707160de45a1c71500592c16190920e945f2c145174b3d96de187c5e24b39a18e17fc7904b31966225f427e89649663141427f8b5a965f17c48b44b2ba3be436c544915a86d719cc1b585a89647269c50894c912212c8694e82d0962b134458a4b1f90d615c2555c61f0c32)) (q (ReplayFast.packedGroup 6 0xd6e00d890313c226b44df89dd062e073c18f8c9c853f0c2c14f8a3a86930d241ad8a20815b061c2fd801b060e02b4386c4a5095219c435f86a8815b061c056801b060e436c38686bf0d4622dc4c3470da1b602b490e82cf0bf6006c18386a91efe19c48bb81eb0a7611dc1e187f50e1902b690e949b059e17ec00d830721b602b43388f630bd607ac3fa853b0e1b4e1438640ad80360b1490e82cf0bf604ac8bb90db094214540f5853b015a11dc1e189990fea20b4386ce211bda311c8e98e348b8f34b493345aba48a4c120c3cf93030e16ac00d85c7060d0936126816d2731171e3209431071e456c16b859f01a211dc29d87eb28fe1fd464c81551af5061e2d5801b060e061c790849f0d4e49ea0c3c5ab059e006c183870d030e1b3c35381231539061e22b801b023a0dbc1c7849d093e11dc361810b0b8e527c0ac880f0996241c4f28187133927ee82184cb0c6227ea407c11d1332240c0c389d28e1b006c16785ab060e1c3435e86a70d4616948098ef68e1b006c183801b058a50c424f86c30b8e1fac320870d03d64e1454489e08e1b1e4c497851b018628ec11e89df13c226b44ee8579101d16ae2d5870d043a0854531470d85ae16ae094801b060e0b3c2d58a3d0e1a11dc65186250d86142c1d191668b571af435385aa8e1b28f4167921d00360c1c1e183e70e1a175400d8ae4947b006c18386cf0036143c51e90db02152b969c28ae4905b055c0a6882d180209745f44ae5a8fe1ede4f089bf0f6e2662399c7fd0e652b5624e83d8956b114c2e94aaf87b641120ebc2d300a208540eb8c68801b17f4002800c9553268c1598a1a95132f4c7188e390ca2381208ccb6b023106065118a270af206024aac69305a6048c4aa82d08ea309243a84985889e1502031c28100c60a0a4a8d1d5277e0c2a1e8cd6d1ad200041e88d6a83af19cc2be81d68fab147c3ea445d92a211744c241d78d32075c0164a759e8a1dda52fc699289d15465148551144d06064ff89f31416060451349cd8a1e2c7a4d3c38922ed263e34986cf0d55262e34984148dbf177c36f47bd8f7a181a3e4c51b0f9125a60e789689307037c2fc8419058a25824b9c9d1062e24522fbc1230bed258632086f71d35257619286dd984e1a5c716460584220b42086c6dd021a18124aad3cf1f2a471c17c80d30279047e16882d3024a047c83193ce846f08dc9df8dc1279d08de17c82f7046e0182444c88908ed149630c862113510a5635b85d7230218d4a428dcb0f5e1ec414a8ef10fbe4bf432a86570a4a3e7a487c5d7121d251691a83f6928329d40e889289273145c0938c19185d24ae093838b185d24761228c3d0722049c2544911a1420e5c25247dd8fba2f1a487c63523ad1fa63f488e48eef47342d144278a2a109c55443fd92e624743bb83fc91f311c41ec42758c5209d419848db892630e213fc085010209fa45ec6190c62260a156c2ad0ba5201e7758cbc8f03161c2c785930aea186459e47798a52044a04fc519013e4b9a1c3c519013e0e1a2ecc6d30a2617643a445298ef202242948217042209448f685170252354a294c77904a2161c8c685288ef309443bc801b0a3247b40948fdc8ef3094400d85290da6078c403452984ca094204cc0fd013106668048ecb033109461288112898b0c1c58b437799f216d46904251811e09421b6c46f0a220e0c6109177054215c42948f9b06e90946262867d1fea1fc43fb87ef0f623ea477882510c521e0430992951e061ed4104836f0036145490790b128a60b5c0958377236e215445b8b931bbe219c3bc8d39246a0db23c0c251098a41ec2688a1086ef50ec00d862906ee50ec00d846908e21984a6c8c6e8e8b091c06c437786ee3f42128cff50e8a094433e8d9f13511d164d3825180361e047fa87f10f62131458e84ff0e8a15dc94a825122d628223a2cff50fe2161c2a9867916461e047fa87f1163a13e42c3801b098a1b4c23783830ae2307c8b58745121e359a128c67d04a11e067fa89110cfa367c48942518c6209423a5c7810a064e5232dc65b09f613fc4c2465b9742140c4bd44c58b0e1d2c4a08331041223e435b8feb0b0e236c10b82110e96196c33e8f050ae615dc45e8b5f16da0f342628b4c91f3161c19882090cb624ac47c83549257161c5b4475986de1d6246dc5870e9625042c3874b0cb6236a47cc33104124b5c7d948db920a0a3c4cd8c8515611d2e04783310e96082430f865b0cfa30ac2b9857709a2084410b943b04123fac5de83cd012d1f5629089668e970cc432d82090c3e19dc33e8ff518561fc42bb8b228cb7044c00d83310cb61c2e1088217287613a2012c02900490cc6194833113d60dc63ea808906520cc4385874b0d72250ca1d867d0226023c34f87f10fde3ea477888db062e25ac4c58117236e483c05b897506e2262246dc08f0cfa1a7c3f78ef10fe23ea4089943b15de2c2408b91b7241e02dc57b8371160d1f5619483311dda022408983db0e161ca23a5c74b0faa0ca419880890226236c04782d7241e1ca418b943b13163fd42fb87f10fde50144c448db9ece38749be47d5811e1d2c19883290d6e183c35a861514a6262c7fa82d70fe21fe408e871b0ed2073c42f895d03111d2e044832913920cc619888db011224ac1ed874b062e3fd433e89608e9719f44c78ff48663) (ReplayFast.packedGroup 6 0x1f5a2e2c2190651155632089e30bfa0014a3f8ec113aa1a1c34f8aaf11061fc43fb87ef1f521f04778855513aa171459a8575109232dc2db45c5946627522aac31d16662cec2bb86132312181a29fc301009d14ce10480888887023c968441f8c22023ca064417809e1aaa20ac8a5216d0f464f58a191436283452b8a02856f2aa44e4406f802601ba111c8c30a7e159a0cbc21b042600b2075c41f189101c64df8707120500ee00d8306803f3f7c20b84150b8a065c00f803a808f0a24450403b85b6295453182e90a660a24450872f0e621bcc3a680eb02a6000200fc197082a105c02381f114aa02f406082ed007619cc00f81b103fa0c2a01dcfdf00e218dc02381f1082a105c0cb8a5505da02f401d8223095604dc33a88950b2e0f447724223832e105c4248a54832f01c431b803b082e3f7c11182cf032d088e03886370076171420a82db1fbe088c14488a10e5e1cd439886f30ef61d340758d171a3634546628437249612ac65840eb81d6097483581cf056d088e03886370076171420a84171fbe088c22186530df6101c2aa46fb9cce0ba40a68dbe8ca7398c0a682e91b71155607086fb0f2a3e82221c5551989088e73282e9029a36ea038c07101fa07c47e3804705ad01c6038803b088627ba038c03b0b8a1054038845704462604221c3d7243900ee2e2841500e250c403683d3007627bc1118980807701240f880bd28620f4c0368415082e01c401d8ec71d8605341ed8dbf05d2043c73385b31baa288a01dc5c5082a01c44a0803b0447194c1ed8a28807750c41e985c5082a0b6c20b8fdf1c8e347422181f500760a241114941859e105a2e2c41505b6105c2e28049286201b41e981f1074a02f407d89471d1a3a3c74582ed05d2054c21b90131ca235842d9810f196200b425581f31f9917162e2894093df054c6b649419fbe340474481531ac23f1c07e8e8d0db23a2a15cc6bd057115561748cf4882b105c2aa82cf2246072c20b8071060e17141ab86bd1fbe1554167828329621b4c20a8cc5128e09744a08251065224840e88a70928f05346d145558396105c03883070b8a0d5c7ef800b0da6295487a8ce705ae011c0f880fd1216054c2aa8d6c8b8b3fc482e82d6882f3f7c0e58153029a35946d8921d0fb203ec07e8e851d422e044a38e9f07a63a9469b85c51ca501c67ef8071150e03f420b81531aca32c44f79490950f01c40f8804502a635924f7c711128f34247508e9d0db23a7a299c1531ab9110e7348947029a0ba46e14071860201c20cbce451c8633bc36c8e4080e301c47ef81290396295487a819687a3093c0a983d080e314cc36781cb150e1aa4a49869300e2109452a80451f8e3fdc4f780c501fa141c2214a878a66072c3678637298d298e0a98d588a67072c29993849303054c6b7436593020d940e88afe80e301cc038921d0182005409d8a55829a054c69a494782ae054c0a68c7f1ade52c46e14107928e07440834a3d8d7a0b14806870105010b8617084bc923f17bc86548d594e2074c51c442da8760fa2040c081010e10b2427cb550a4e2d2a3fac3db06a90f160a6814f18910eae3fa83ab078a310a359c6190d651fa63f492fc8e1b0e2462a45c78e4a52f484e8d06882b05340a981571b263564a588c5086070c0c20a89d90b8e1abc263869113a9171e20a89d9098e27542e3884f210e121c35f84a1094617ec6a09431036a043c6ab45c78bde27744f086350c82385a181c415060514f626889e2882b105429e850f25761b3c4c589d50ad6383425894c11b01105620a89e31f123e8c4f1884f07b638547c4848718224e8c79d86008a7b17fc5cb8e14882b1a3c20a4425827e050400a80c103e105ee0bd8dab095a369a156d24520f24bbc324419f9a5a04bc0a48153183904be69688d5180502160428da71b52330436c8da4810b053404240ad87fe50fa042ce0119c637f436c8dfe809f006c183804f010a02b42bd85ef025e0b5a056c08500360c1c056804f2246067c5ce868f0e1a0154563821f20c607fc2e7419f8a2e2e7434786a70d86448c453825b27ae122c2468055158e0e5c1069131083a10940cf819d0efe0c2c3c981e1055a2ad429e412f8d1e218c33a40ad810a006c183804f0d1e02b409786a90d7e218c251412f815a006c183804f010a1a9c2e3915b025e456c2f783130d1e247c02a9013072e3dfc4ced13116a5247e60f8a86825f212409745c780360c1c353804f0bde02b4042915b24ee0a84245850f00aa1b0c1cb841d123d0b2e4ce89c3056627f2056c2d7010b04a490e949b059e006c2e380c9017a02040428bf5059602b442747f59c3e0ee4620422d858a433c081822c8b8f006c183804f059e1a3c907812b1a7219d475c801b10aa40b4a59901720a9061e06b9032809f50ec027412f803607ac18987f50a76171a056c4cb025e2672027c18700360c1c2fd80ad14aa50c45318055059e2b1c7728a3d0a2e013c3388910958f084428b891d158d298e89180ac809f1fac354804f0d9e16ac0cf4a55815a061c2fd9123062617ac0568187224628f600d82091479034e45580d3200128f64ed89e1135a26fc4ee831f290927ee0a48155186908b606b822c901f52cc94f827a86b727844df8c9d13b902b60c3835b101e02b2416c6cf1dfd203e2fd9431069219044fd8a551935))) (q (q (ReplayFast.packedGroup 6 0x16c40aa8d5b210a001c3ad8699005e396c78c85630aca157c6088487083a32bc37e4007801237cc01e8c570b6205546ad9085005e396c003806b08da00fc01880831d2500c602f8e4f001237cc01e8c570b6206e40178e5b00d611b4003803f14f63934143855f1cba151c0aa8d5b0eb612ac842803119e6037402c8de522ea06bc72c923707e101ae0048df3007a315c2d881b902aa356c842810f1f8200246f9803d18ae05546ad80070b6206e40f4818b032607bc3ad9085005e396c1958d1f20e23c54768405f801237cc85f803f801237cc01e8c570b6205546ad875b1eaa421201ec02f1cb600246f9805f0abe39740368e55007a0f5472f8e5716161dcc3b6900320be356c01f8e3a80bf00246f9805f2006356a02fc02f1cb601b40048df3023a05246cb93d51e6500c60048df300be06446ad81550061017e0178e5b001237cc0038fdf18ae01ac0f485b102aa356c1c6846f00bd01ae7ef8c5700b200bc72d80f71caa00246f981a1036e06f40dd81b91bca39747298d9700f6051c6ad90d5071a393c1fd841301ce0a2c72c835f087e1bfc22340319fbe315a017c02f1fbe00c202fc01b1de500c601780091be6017c6ad8f9b03220e34003806b03723bcc83d81e8805f00c4017806b8b62315a017c02f1caa001c1104031801237cc018875b1ab6017c0048df3037204f400a806a8063024401880091be643d418681b9027600841a3880d126d024601880091be642fc52f80091be606e4373405f82aa315a018c02f1caa33cc0048df3000e088462b8031012205bc2d883c902aa356c3ad908500be12ac91b8e5924fa395a02fc0091be60244003802f1caa088462b81551ab616c43ad90850d3212ac08783c902de33cc0188e5724fa396424380871cae12e43e2805f07f65272048ccf3000e00bc72a822118ae00c40048df301220e942d881550372356c0f481e70eb6421402985470da6387437084870d321ff41c18223285e426c72c824f01c50246003802f1caa088462b80091be616c40dc801b03cd00be0178cf28013001c0ab8c570012365c0a28fc71ab501ae00381f0801300240a98d5a807b001c039400982ae315c3ec8007800e315c0048cf301e60952004c8951cb6002472a802f8db2395a004c03d017a031400480c3005e37cc5d6800718ae225472d80c10b6205546ad8061021e12dc25a90130f8a017c72b403d8012225472d83fb0802101c72c949d1ca900be4a380079cae03c46798009112a396c01e8e55000e0fec200949d1cb1001e44a8e5b086e03e46f980f119e6002446180c11f421e443c78fcf0eea1bcc6298d5b005e001c1cd84ab09622282017c0f119e603e46f98c531ab6036c0608091005e05bc0b984d50746379201ec0f91be603c467988c3112a396c203803d1f421e443b7835c80bf393c71d85bf0dea0382017c0db0182314c048843d117d002644a8e5b1cba153472e8e57130233cc0048df301f200bc4928e58805f03e462b8031112a396c21c88c30eba225472d80c507f6101c035400980f2017c44a8e5b0872230c06d80c5005e00243c6846307f610042038e5900d74f1472a402f805e225472d843902ae315c07d8e4f05160a1c7298e4d00d61e3c3ba86f3012639641b08401088e27ba049c8951cb6036c061809301c238ec88f824f0612250404a409387f6101c049406b9186225472d80db018a118c3d283fb0802397c0358e58812739541b18ca8805f39840178e4f01f603fc12a8c56805f01e402f88951cb610e446180db018a0304146865108ce03b43c8878f0f1a37cc37586f30f5600bc65280f90b7e06cc7298de518ae24946cb80311cb2045404983fb080e04eca168e5505e23b7c7a28d0293df0c246f245bf98ae415c71d406ba45e32a483085bf00d526060798df301e2251e0ab8c56928305cc6f2492598ae00c444a8e5b0872230c200875c9187225472d83af1cad22fe6ad8e5902de05cc6f28111190d22860308d96912b03f462b810104ab055c6f94093812609541848e4c8faf05b4186473d8cf218643ff46ed9f3246647ca410d8aee028c8b084570219194e346831f0c6a498a23fc3ed00c900ce14e88bf00650e4e3208ec0870b0c14377437f90e20ca2149c68f0d510806017904e824b335c0928219107d04960928385230a363c08880830402065c1bf9235179108061c291851b1e04440418201072633c40ad837f049200b2100c38502ca363a092c385230a363c088808304022fbc350812484030e148c28d8f0222020c0cb8f470d42028c37682930402057c32986d4852719bc90c8385230a363c0888201107e48241098c6b0526433a1c2c2010432425a100c73d040204942fa801a8403021c05e80cb23c600cc5e4838508fd04960518627043245540d3873d1e8620fc2bf85a9024a0e141bf801b0bfe00b40c390990402409c82a919684bf1874604918b04bd1e9e28b81290f4d1e561248204870f18a4611838718d51d36611803285334c0c38b844b05311cbe19291870e5e1a64a2282ff285e475454d834e8e5f461c19282ff23aa0bda14cc01b053211d449246fb941a131c4fb44ad9d4612b474f40eb81d61bec1dc83b118891bee71383cb18851b7626a853a824f049c43346ab864a0bfc36e4653848e09241c98b2d18d518de7bb9435009e50ca303c4850a4e) (ReplayFast.packedGroup 6 0x42e00d89bf1206073c00d89bf12060c5c10480ff021608644ed89df280e140c28289d9105a274a085c9e102161eda07fc9e30356274c00d89bf13be185407f8903062e141480a40ff8356274c4ef861513c6023c00d81132246082407a87f10f624a544ed85c501fe50344f041ab8036278c0d58a4d1332278407f81b0835726fc0e28903062e14f44ec89e30b8a06ac4ed41c593c60714314812513b61de41ed80f50fee27843da89de838b26644f180ff011e27840d8c61d281a277a0d5c58709ce278c4f086190e5206ac48184ff13ae1b347c441ab9fea1fdc37187f113c2144442886bd117a277a0c3c5ef030e52d435e907f0bde1a3c0c394b50d7a105a0c3c9ad0d122784085801b043226fc07f8999063e50aa085c63113bd03ee0778439040103d61ed8ff481772af418f8afe81370b3459f40938d1a18d418f87dc80bb0e3c28a88671e3d00fe1c190b108de45dc1b682b909124ea47cd83f8807b08242a98592804b0024169803b05ae50ec30085ff0b3e167410c821527c20dac5ad800905ae180410a93ff05a600ec2ff85970b3e08642ea82d3287606c434b82d70626006c9ce8f5d04ca373c19785d30c5a3f9c47883c303961eda004c129004a02ec00440379356134c4cc4009804a487401f801b0912026c07d805d059e00245488a8b0226139420c8dfb18c6052c6d04009804a122404d80fb00ba0b3ca1d801b07d217fc320800900563b944a88f47007a3eac4d289cb01262882004c025013603eca1d848907d217fc16d805d059e487401f8ddf0f8a21c40fe86990012155401b8a8480bb50ec00d805d07d229e204dc025091203d4168803b00ba4e8c8cc809a80bb0b4401d82db00b9026ea1d8dde80b7016c04d83eb1d2503d61278025091200fca1d82cf0432084430084e701ea09bc1238ddf09ce1804012943b003600a45f686d50d9a061c6e482350c823b0401e904081eb0b3c743943b06160c4473e8111050e00b4376800703f208fc39d8731044a16b40188392804b009416781ab0c0203d401d93e100363e4c39f90ab093a126c1be931b0d7a042a0d5c025007603d4a1d81ab23324e8c6ef41ab804a00ec07a8697059e50ec33993b5156503fe4f087c3137d03d6012803b05b60b3c02ed21d068600fc02e84e70bfe006c07a80ff143e288452e8a1681ff006c01f85ff00ba139c07a8acb0c8219fc34f87f10fde3ea477880311c9603fc8db89de81ff19fc34f87f70f823a6c64d8e77051200d46e38709186503d632089830dee25841278e4b193639dc0238d85237101762ff85870652288c4f18a290dee19042ef8e9b1c96326c73b828925e5009607a812905a201740fe8051287629cc07f8025030e0864550418780362a4430084e71b6a044c52d40ff85a201740fe801b01ea04a411e8aa1022608645058915143a289c37b897309fe0b0a07ac2d100ba07f4a1d80ff021e03d453940ff85a201740fe8051287603fca2f9361036229cc0c383810ba215520c3c0ff26c217fc168805100ba07f4a1d945f036204a4550821909ce0e9c2aa40ff85a201740fe943b12a210ac6ef40f585a207f4a1d80cd01ea2ca478386990bfe139c68383a70c8200f44ee40f5838a090a066c95105de0bcc594885c80bb04a442a40098c02139c8318e7d1d0e344c0668008807f006c91582c5201a00fc16982d104ce0864188829f0c02139c0f7805d28660e8a02ec2d105a60144a1d8211022237243208ec1150a51fa01fc01b058a50ec80681870076088c07a803f1102180427380ff06160b9402e82cf245605420b9d43b297a341a02ec01b058a50ec80681870076088c07a803f1102139c300830b05c60b9c18880c303de48ac16b82810222191c891812b04ea172c12a403f8076006c162943b04d6099c124803f0c024a3c79d85fe807f00fc186803b00360b140c381ef28764034111826b04ce092416b81ab00ba030c32380ff2456448c5598ddf07460cc48cc8bed14461bdc8ea86d518da0bac0b941ab85ae50ec103405d8baa3c84273403f8036061ca1d900d0076088c06182c50c8e099c13580f501fe036c0f7922b05ce0b8c17283090356017427383db2526288c37b8b970b5e0f2c01f405d80360b14127922b00ba173491580311936052c6eb42558dee0bac4f141ab8c024a3c2ca85ff18b619d202ecc491bde01746768e391bc638c46fb8d8b00f210ec0d591b9052e1702111ce93199907be0c3900d0206433c380938283d3061c448410d863204320f3c5ef22d106de31a85dd277506ce1bb8d2a835f38a471183ad189106861fd8370832717bc149417392ae073c8bc8adc828f26444be83e512c905162bc86150f7a16da08ac57d0b51043628286230db503ee0138fc281f30914755405ba21e490402d40f38c621464314810c81e31a54a43903681db207c30288ea81c7091c193830e81c3023c78140a5a6460294994842681bb1a4ca0a40958cfe28d42dc40318062410a049c2b3062a0cd412782d1058a08245f0825e812343d4a60941d09e101ae404844480bf3d44260403d807a001a02cce731dc616d476b403f9cea16cc76c403da8f6291a018c6350c62287a017c41b0a1e11e2004c60109ce397a003c0091be600bc72d803d18ae16c40aa8d5b0eb6421434c80070062121c6579304806300246f9803d18ae)) (q (ReplayFast.packedGroup 6 0x1b4c10381e5164e366201ed0db06de0d3407d84d321b63e241c4803d042713345c6403d811e3fd43f887b1291a436c8ad805323be0de418d8111005a0e241b7808f0662084401e40fb89a645ac7c4405780ae523407d405780ae0cbc10984fd01f613345a693d706de0d3633e80e080af015c07d88af0693134c7c4432f80ae03ec19788af1f262902197c0fb1f26084c27e8a308427084c07d808f0cfa1a7c3f887b10436449494a421b899a2df2109c0fb1f2613345bc40fb899a084c35c821b065e13fc26988c5118e03ec5bf432f8426086c1978057011e259c27e8959129a057401f896f0c5240ea197c213099a0d244b3896b09fa0cbc4ac43498a0a13fc5a3832f16f10d1e46f80fb17510cbe1229049219212341bf421b92da13fc5be421384360cbc86d8213068e13245c6896d071e14145a6434793b6254c1c78a488427094486d836f0d6a023c33e80f50fe21ec42c58573099a084a197c32f0cfa32d4070432f8436436c4a6850516220e3c520421b899a477c8ad848921b645ac029836f06f20e241988c4f005a1f140ff867b1fde084e35a825101c231746198b9080af015c10980570d3a0df486d836f0912456c8ef916b06f20e247d98331189e4df43e2867b01c1015ea468ec509a213345bb84fd22e2015a109c213011e220c9d386310cb5084e35c8549065e0d1c34e834911660d344cb83290426086c403837c869b0d245ab86b50aee44942214349868e152427c808f024a028c3148245099a299c99188f7170d0d1e13285490d720cbe9d385c30e2613fc26488d911ae03ec12c430f81fe4e1454440eb83d603ac038430393360acc4e042f39896053c6c640eba70a03aa178c665215e245a177c1cf03a22b82175d1ed0f4d0b9e18082930c6617ea171c50f20323ffa170c21105050b3610c94288517184c80a40fb8c22023c7fa867d0c62107c80a87f71ae64114441828b0a0a1b8c07d8654852f06ec2728332852719c424382298a7e1ab20e5c1cb0a0a08a4038801b03ee3db461484cb120d08a614b813305723db47d58eed21b60dbc07f822905260b0e22b851b0f250ae609986cf0a1e47b4094881f1459072e14b86b50d721b3c287885313da0ae409989eb0aea0b0c7b6912302524f5c104881f01a20d341b78591133624ec4e087b901fe072c4ad42c3826627ac3678f85135e523448282c313820c142c48209003a03fa161c1cf063e327407f42b980e2006c0fb8f6d1852132c4f242978d9e0e1434790890d5a07dc29f8c291ed90a4e367850f0fd22cdc1b78457095207e41ec429186de4f5a084d3d702520422146c5e301fd042e099810a835f13f42428527166e4bf440887b10f32136c472412f86022552031c3ab035d002e35e8063001503fe02e89cf051203fc4dd405d825e28a432c805d13f90a2602e828913f9075e0eb857b18d10a260978a290d260c0443486ad28521afca0181ab890e3d144c3405d80ba06aa143c30b061a0b4c16881fd23aa05ac0288dc8825f38fc02ec05d025d0a1694e880e84eb0e941a4425f8a2e247212ac5e3191d09363888bfc8487145c5a241ed862a07b211fc5831b9908962bd891e84471b4c142420791720d62100c0c910f907e60228bd683df124425f4183862e060a0f6c61d2241075630886d6830f50ec3a7405d830e485c02e4187a866061c097c9bb025e03fc4e741b18422354a0c3c3011a5e38cc514412f825e21a414c412f92261b4c434805d025e047432c8305070a006c5108f831eae1624356905b0baa17d41048ff90ce2209450d857501da3e3c4d48525168227c42c685050ab901765148e331452017450d825101ea1fc43d883db0cfa289494a8f0304120dbc1988c110a2a42c4521405d945201740478ff480bb17144d48329042a087433b891310d21fcc08689f10c4a0e3c02e842700520fb4126412f860a0b4a07fc0ff03aa073c5098913025e34bc4fe412f81fe075450981cf1226144c0e5833505b6133451486cf0c6e2a4409493d70ae2054c23a80d11e4604ba07fc0ff0362284a07fc18713fa03fc28d852b062e34bc48940ff830e27f419a82db09761b3c07f41b1830e27f40d8851b0a3e282428492a91f92244c0ac831726a2140c3b0871b274a04748a341b18e0e3ddc4894187830e06ae2638a12830f21a40c38a090a4e14ac2658315062e01c44d489130252207a0c3c33505b6061c0d585311fb506ae9548187830e27f4283833512260c5c295851b099a28a47e486cf02d2303a0c3c33505b614b46988c2901ff044c514407180e203fc0c38f77009d061ea19807081ff01c4a1a80fe819b0bdc17c81fb019a419a085cc55224650cc2cf81ec80e301c44d6810b285203fa038c01b137e240c0d589d903a603fc344831f036227543488487030e01c49a88b7b0a361d8c33182e08363240c0d589d9003626fc54f8706830f006c4df831f05b6240c0d589d903a60c5c07f89e106b618640c389da8357042c0d881ab009e0b420d8c50f01fe006c48189bf039e1b3c18b84c3181e146c2958f85135906ae90b80fe8217042c0d5885b13b506ae10c8a4a8217006c48180ff021617540d581b103db0c04167804f038b451c35f907e836326fc4f08903062e03fca488f57060627544ec87fb11a207b460a8687153e140c1488be3207106ae00d81cf137d) (q (ReplayFast.packedGroup 6 0xc8a045c0df0bf20c1c5e68311247243d40a8406f85ae50ec02f83791bbe3ddc02f838b2162022ca6680a7116e00e457e907901b607cc7bb90b10662017c1c583790712093c67f8249114a0cd400e85f901be01ba045c2d100723ddc02f838b06f242c445b81ad19fe09240b4827b068202c2040cf7700be0de401c848701ee02049078afd05ae3cfc142866f28763f546ef408180be3ddc07b806d079e0e24858803904222cac04091e9228e0b4c0e2808b01e23c4c396408b860e03948f7824701be3f9c04586f709ed039613380e4811714a41e8408184222cac7bb805f07160de4091808080bf00e460890d3229e436c80786c10d7e04dc0ca827f011604e418383e7162e017c2fc82a880bf4244a58805e8117434c0ca914f026e1afc167808b1ff21ccc08083d8832b04dc01c900f20ba065400e83dd218e17e20cac039229e434c35f8137027241748078c1121620f9c5e585f907c104e61679086826f434c35f8039090e04e40ca81ef210e483c806813b026d07be01c8a79032b04e401c900f229e00741608b390bf23f1c1ee4139a1a61b043b890b1229e0a0c880819507b104de1838691097d045e920802c816322948d48bce810350ec08b802c80df1bdc4b087391d0500e613e82df007201bc34c84871e8a30148f581372876341a037c699090e30448a790db00a23d140378b4f097207bc7a88f1321220f62037c48723d61cb48cc813702723d242a04039807209f416f8699090e3014175803904fa0b7c1588699090e006c9108c050ae6304403781eb041200142fe834d1c2901be243869905be09f401c8c0508b100e613e8217007202040378a5f059e09f2037c69900de3dfc0408039026e0bf4314851514be0d1418d408180de18a428a848723321a6413e8f451aae3d2405e8081016224ca037c48723321a6413e8f4505be0ac47158397065e129c09187c51e9202f423c87c500de0b3c300821a869b15a48328bd108850cbe243919904fa1a64360832f02461f14041924704fd0cbe243919905be0e5c8a74039890e0b7c13e9221065e145c1a6850f056216f401c82d300360ba40f584e702a10d36028812308590cbe243832f094e0d26a1d85f6865f09f424382df26f2006c8cc83970c523cb418d89330bed0c6e15891e90da909f67bb834904fa50bc858848706620c6c2508d4106f20d345fa832e869b0ac416f92210b0a190437b85f901be22dc70e81eb0ad238e218dc34904fa0b7c34c84870d82143c284849f1262488445b85f70b0a00640f784b91e263d4497c427da1620b7c34c8487228e09f48a79221114e1b041c58ea91262355c18d434985ae0ac4004432f890e3aa41f442dfa2aa4884313821912623c92158c2df0c4e0ac4910859912620e5216fc2df228e1a64a14943b03550b7e1588699090e1b0435f85150a2e142484386a92442404c16f831b8b0a2d3c00b877685bf1a642de92911d523e9c5c742b1a1a61afc7c2427d86f2453a10dc3bf00e103b61e280ec8427479c132412595d62dcc0928a82840f1b4c4e6411783fa4cec7af40fba9664a7c13e40ed986a055c6c54057890e015c79f401d860a0072054c61b0c3e2b2202bc4930052005402b914e80bb123c77740578cea1654488401d8da2006c35686711f1e1b4484380570dde3e0c59086b1003617d42c4820900ba007405480fb13ee3fe482d87490c6a0e9435682d32876175433880ed0a1e45dc3228a53184a146c97e88150dc6195c1588353214e04c41b98c3681f7162402b86d100ba18d4356867b01f61b2418e835315360c2a07dc5890412015c368805d003a1ac400d85f50d5a175433890870c6a006c7c78a0d102a1b8c16f8a2a8153162410480570da2017400e86b1003617d47c189b6812f2efc5da936b1779015e2c482090da21ac400d85f50d5a0b4c7c186ef2876025c3a480570baa19ec33891770a1e02a481880ed1f1e0dbc61281fd233e146c07d8ac5131229dc3828b6481f71e043d78ef126b61b2a054c6d1210e3e0c7ec40978dde283c26380578da2421c37789f8807b015c047869d01f6025c01e8dc51f26171458a8a650c2e2ac201ec0a90652143c01e8f930b8a085410e8aa10946453445488668153025c07d8057011e02a439486111c3102a607d84d31f12143c04b803d00ae045c08980f50fe21e6410388af224604a41098b85094602a4a12848302b2137477d884e8427448c17591ed04224062103c94328760b8c45b881e822f023c07d8097022e078c2698f89007a1b4c0ee820720f61c2c198420786da351c7ae8330822f1b4c31e8e18812f025c2698f8901f6084c1c49177091a122c19484cd119e21c207dc057011e03ec08b84cd0e5218645ca411781f6134c7c4803d0436025c02b808f040e1a0408b869e840f1adc0478ff50fe21ec41038af1062e04244b64207919e1adc3bc808f285e0424171896d04220c6453040fb81f6023c52e40fb8c26023c07d8ff50fe21ec408440fb81f6184c02b808f0e522c542bb86130d3a00f418c8a652876110c104833103ca0b5a07dc5770c261de401e808f01f619f47818f0506de08241509123285e1f941988bf503cb22dc4a740fb8c26015c80a403d8692456c07d90db06360444029848923be142402b808f06f20e24016803d1b8a52341988211059e154c89887291286) (ReplayFast.packedGroup 6 0x27403f807900fa03c467e84350612057c68c8019023701e403f807d19fa409c2a08d2702331b146924019813a10d403f8079026a01f467e816102be091c1248077018a019403c807f00ee006408c8d3910c21904881823519ed046603f8079086a0e746758801027a331c0a58fc717f103c609a83f5058e0fdc1b492f726ea203418681350232046c0784135813a14340b2819b248a01dc0b2843500f601f403c8cd1049204d4211850d033630542868165291e1a442478674826b11fc845409d826a02740a880a30276236409b8527027104ee03f813b1162484c45d415180f601fc47488e322661e743cf87cd102e0c34188831d04da3d846268149844a218204ec135013a028c28680771016523c08b849526ea12ca09ac165026a3ddc29d413b80f601fc03c880301661e149f288e0826f01ec45a88e711d208ac46c4135826a028c03d8137116a239c47488d90c6213f48d781399eee232a09bc18f014603c409b86910272238405988e28273058404e807700f601fc03e91330a3e1e7473f87890f9a09b4184824922323d846488cf12026056a09bd403023504d6051940b04da059416383f507ee035c1b493751475046e28081350236228a09ac07f00f2200c05987850f2e4ab208dc07b11c6223c40c88d2823301fc03e889b11ce23a430487cd102a4fdc44681650d262512078c07f118222ec9098165116102d603d807f00fa03c47b980b504e204646f3818f031a357c0a98df882331b3c66b8119085252748bb41198d9e144c13c811903b63d6416b41198a261b3c2b540b58d9e335c28980b511ea059415586cf023102d608d84351ee609bc3678513016a15ac0c582d6816b01e403f811b086a3dcc1358d05049e151c0b781c30612346405a8ceb03c2157c6538d231a4e047e32880fe8237144c08d819b03c2076c28986cf048e0a7468f856682371b3c66b851302ca0466a09940f0acd03c636780e9023203c40fb411981d20ae436780f198f221440784103984a0342078c07f00f201f443c889d11de23b40f687410c1103a600e886c81cb140c280882a816701fc03c807d100644e43044021804200a458b8320816302c451180b301b700e409740b3816602c4511942928060144349821f2262426c7af933d01b612241d140db8d260c0408f92bb04c902ce0588a232852500c3498301287608540eb82368163036c4d280b101ea1fe43b4831501660c740728338816702c40598329041203d43f88743061608f43ed828881cb0acc14440db8b8a02ce50b8a1f01ea19f46cf828881631cbc4e540a78162029c12785870d3a02cc12880f50fe201ac482890101d21d2c8ad916b001102ce33e862102520b5c104828d0d3e1fc43d882910b2502c6294824f0b0e50bc15a9131230d029e0b782510c42029c18c83db04121ca40b78503285e4e144e380f50ff21da463080fe814f05bc12883db063218841aa85031fea1fc43d89295142101ae0d0820900d6094430f83db014e02c418c89488163029c035890b0342082430f8feb04a20f6c28087f5062a248c33e80f50d2e30ac3818669288224f2053c1a1041201ac12883db0d3a19f4615857324422992035c3fb0d3a250c9be806b124228e446a82b707f619dc19f876114a61f4a035c62307f64df44a181a1041219dc40287d30e421fc4486808d014e250c19887030cf6456c34f811d07b601ac0c440a78cee069411e8b52812f19d41b384a081170cac6de400f801e016401c808b210a025c9c684c1037a029c878839d22cd029e0458f7703d5025e0458f77182207aa045c039060e003c0458f7700b200e42438097014e52f424f938d016202cc87880da816720344528fb708f629ec8d480b281b7036ca6787d681b718fc29a87d681633ddc01c806a814f025c7bb8039182201aa04bc00f1eee016401c8bdb012e4e3460880a713b6342c05882510c3e2a62053c059271a304423b80a71c21025e0458ce51eee016401c8e0f012e384420080b1014f0ebc706409780b2029c23b8f7700b200e460894bd299e025a058c9db04a22c62053d0f108ed003e05384c100b2453ca5e8f7722b600e404591e9014e04ec06a9421247e130487a806b03720c1c0bb8d4d1c22384c6728ddd001e383a053d1e91eee00e405381c7037a0c1c0358d4d02923602053c05922b6453ca5e8f770072025e0b6916681173ddc880803901160e3405380c1012e3ec40da409780720c1a045c0391529020634481d480df040c23b8629111101ae2b4825120c9017e7bf805924f6156202cd43b00de084459580811eee017c1c5837907120dbc85883a50072121c6ef802d20620b4c8a386c10d7e01642d6869501e21cb432e917d128a43d409a851b1ea2156c18385730a8244340f88a81154610cc2ea806b0a52022c04b897f12be3b844c6409797d6208c0b8929709a2107c5dc408b89a22eda035cb69060e0ff410481190b1e1ebc3cb87c7011601ac4c88bb320fa137a045c14717d6208c0b8929702ae03940ba406ba7ce182a02cc06f0422017c1bc8ddf05a600e41c48487169e1a44183867b165642c49d5929d228e1afc360838b005a40c410480810bf2037c32084d9023603942a0808b04da016482f941f21ea03fc32689fb029e34f202cc64100d60d5c18e809700b206cc5ff840116ba2d7c5b18b610c72))))) (q (q (q (ReplayFast.packedGroup 6 0x239c36a91171e1620e203bc00100de0cd4089807b00fa03d43f880790e8607b443d87990f62017c30c808f00fe01dc41c80b511c2138c4a588cc80ef00040378335022601ec07a87f100f21c6c3d887f300be18640478677062e1c3c27f88e1091201dc43086970cea15cc2c581cf06de3f140bf407780be1864000806f066a044c07a87f10cee1fcc38784ff11c212243d88ae311c9017e000806f066a044c02f88ed01ea1fc43a180990b8a21ea02fc00100de0cd4089805f0f961fcc07a405f800201bc19a811300be0004037833502260274430807b00fe23bc07a87f10f324f8403b88e309c642ac4694077800201dc24b849506fd027603f807d0c1901be000806f00eb01d434f808f000101d633e800080df212c3f88fa900de3d843f887f30002006c2e283290412085410e807511c60274474887f000219dc479826515be20ea04ec87f000219dc03e87bb11820694301883a80eb000403b807f0f3613a4474406f8fe23ea403f807d0c12219202fc00100fe01f496680f4803303d488d911c800303a442580010032017c18b807b00f2073c037886f26a21d8438d818502fe13fc08e915b10e901be00c800110da0c04037898b10ed01be00c800110da0c0402f81cf062e01dc03d807f222e1c6439087970ece44cc263833b10ea21cc18e82871ea9000602f81cf00be0c5c03d8079000206140bf84ff023a456c42b40018e421d9c000884326a2017a000c05f062e0064436800101d201dc03d807900fa1a4c07f82b303da0b143a3876506720c741808de905f20bdc143930680bf0004410401980de006443680e900f601fc03a805f1136236427f809d0e3a1c643aa879709c6137c27092ab1196146c333866b0d2200e425e888d025a452a04ec06f00be006403a88d909fe03a444d831700f601e4059405f90da1b3c03a801900f601fc03e809f0f9e1e7c060809d014213fc271805f062e4524964861111dd017e43686cf01d2017c44b40a1803203a403f807d1132237c18b92c909f2141479688b0813f21b4367801900fe01f404f80c10c1a02840c98860818301ec03f88e109fe138c26f88cd0a3600e425d40a180fe01f4050409f80fe01f43cb809d013e02863048f60813f0064074889f11c223b418b84ff0e7a23ca04ec86d0d9e189c393407580de000403f807d106a01d43ce87cd1072182441d407590da1b3c00c8001106601ec03f84e3105e017e287805e80df006400080e900f601fc0378829106644cc04f879d104e1f344368001059a20dc88e883880df0064074807b00fe01bc18b889922661e743e6889f10da03a403f807d223a183444e81e710c101be281801901d201ec03f807900de226489987a10e4607440c2406f8a060064436807b00fe01f488b81d30e321c843cb8767226601bc16688df25922382037c09d0675016e33c859a8033000400c805b00de01d4432800100fe01f430487d10f9a1c8c40a93f70142208403d8079062e1414059c1cf0309028643688b5242e221a03ac0e50142184405980751055028641c88bb222e444488c406f80b60064479806f118221b4050800100fe01f441d88e9062e141428392c924f623ba050c6cf11d101be00080e500de20ec03ac07f00fa0c5c88b871f0e461f3403a406f8c2a230202dc01901d2227c44988a301d2000441485050c2a21b403f807900fa182431880b30f9e226c3c586cf0a0e30a4204927b112e115c44e86870ace15dc3e4401981d2212c24480c100de21b4074807700f601e40138015005205ac5cf8f2922ce016c00c406f818221b42858f2d0c524574074807700fe01f412281190142045c67f84eb061207347b78e81023601ba060c86d0a160004314915d268e13bc1f6811901e204d4060883911ce0c5c0e98503222e1c6439187211de21eb43b386c70ed6155a09ac50b10da18a48ae934709de0fb403b813481e3142c436862922ba4d1c27783ed023201dc07881358cf61a14430811b81423d2a08cc86d000201dc03f807d107623a447990a9062e140c38f92c90f9a23bc3068197029103c628584ef268e21b4314915d0182239c29088cd00b2133c45640c187da21b4285862922ba01fc03e92e5063a33fc050c0a10c52142c834937b072218ec21840b5814601dc0b28f691b1e10d447a81db07d61d12000c86d01d202d4000409f863e01ec03f91331fe63de204ec31f111500060008264813301e403e88f303da227a03ac60b0cbe1aea037c63510c1019631a80fe80330c04669400b80ca0672000c135013a000400c806f130a002a037c07b00f201f406080d502be33446c78bd50619002e04e81350002006428c807500f601e403e800b19a2336c6c7819d048e2c6c8298cdd035201bc19986c519a901be9ba92452569002e000809d00f201f40058309241233ec4558ecb19c2053465f400ba3ce002c06180d7030d002e0b0809d026a00043bf807500de4a04635809f00a6002a037c07702c20e1c00c85190efe01d420784491972347c04c884100de32cc9048051163629f495a84ed25ee48d49ba81430d1e1a8435188611dd217b200cc07500ee01fc03c807d23e633f421a824702be0c247f3874d1a32349c7888118800303c404e80790032000403f811b248a054c675411b813a01e403f843500fa33f41848d1902be04d408d4019826a) (ReplayFast.packedGroup 6 0x26cc4e28099067a281a01fc03f02b901060a1825101ea1fc47d487b1001a0e941ed85870cfa04ec0a38b53047a281c07092950516445402084030881051e0a1825101ea1fbc77887f11f52051c0588a070297184c8db41478286094407a87f10f620f6ca1d867d0276281c6cf92950516082464082d70ea2253a0a1c13b01de0e940a188dd12ea0d1c5d3414381de17140a1808f1fea1fbc77887f11f5204ec9d7897b176240548db8b5926162eba0a1c329042a17145508b5b02764ebc80a814302263db43dd874a82871714a2293e1013206dc058413b8286280c09d814714150526318929501931ecc064413b92120c5c128814905a2257409d8af88293094407a8909062e0bfc57d867d1b3e2be20a3c01d138a0c5c48441439212051c0a185c524b625e45d98317060a2be20a1c1490286242418b8a0b24b60c144e241499212051e18c899e828750ec35b80ef0cfa0ca42e2808f042a2a84169869f0fe21fbc7d48ef1236e0aec535831912ed04ee07a87f10f62023c1049295027625d418b86ab15ed04ee35b80f50fde3bc43f88fa90b8a08548db8b5b27c202c2035c06b123504e60fe8330826f004400641358a7e1a9c173412d94a2003208acbe726724b2a087cf7304c903de2eb809281e31aa435886910a7d03be00d800d022503263e5881326ba1152063d013085d025e1c18374812b3cd462640558faa170a01bc0c70196150a017c2412465008631a85d70aea186416d80f5012a4c3c0db8feb155e1fdc02387c10dc61cc440e93b7086e03bc010402987020452012c313286216a2000c0010529008600091ba801b01c4002d0a5001a0c0400283c30bd60084014803717ee00340028301004a0f0c2f58021005200bc6068f1902a6310201bc2d7005f0b3c947801b0d7a1b04116802f18c900a600285eb07860034180801b00520b3c94786bd0d8208b4748802f8c020ca493d841880530034017800506020edc014402f800a17ac006830102ce1802010c005004a003418083a900420a82014c5eb0786006c30081e922aa03c401440218bd60f0c00d82cf00424a3c30081e90c4e0ca420c80299d22319a012c00d0602001401282cf229e0df2012c005004a428c1e14025801a0c0400281bf0bd611dc010c6830c01003600282d908210016002800d0d2e0084014830105d2009492c4029a7c212741694021801a00140178021006e0b54029810f005100de01b802e8043008401bc3010c01008602a8697202616ec0108d77025a00b2017c00d1a9650c400284e7151e0ba4a2385cd21f21fac2268fe7005e032412d400d806e17ec006830129222552006c00d05ae00dc002809705da404c0068055025a0e5c28a81b100aa006c09a409785a6003601b85fb04ea50c45478005006e17eca18801b05da0b3c809938b0252127424f87eb083a42e407b86d508d611cc04b8a3d239a0b840064037a862001409b8139001200dc16b800505da404c1728055042a419a01bd431026e001409c8037151d04e6180898f150a2a740879402826f17fc2cf9428823734fc16b4029893a10b2002c0290602002400282d680ff4bac11a400580520c04a1882cf00fe19c434b834b023600143f580ed003649dc2d5411b84321684014830100fe1a5c1a582cf2862006c3f5811b148a362423b411b80361fac86b819e80ff01fc2cc8055042a50ec433867480ff01fc014830100aa0b3c00d811b026b426c243803d1305046e02a9013072e145409681b080ff046c014807f00aa0c0410f8601047d01fe014811b025a0b3c108817300fe4282096c0550036008c392821f0c5224ca08dc5990b3e17242cc859f288e08c4a1887eb1e62191a014c02926c250ec168822f0d2e083479d8020805350c400d813505f20bd434982d100aa0d2c8e381fb150a032406180d7025a418c08d80291f7213940da4135826a1a4c17d8f95285104d600482d2825b50c492d8005151d046e418847a806f0f6c2f0400d801a00da08ccc0105b903ee108875081e3134c20c40e9a53a03ea072c49125f5030640690e8816b1b3c14991768167133c50040a18bb6281204fc213192102765d28f8b17350266a0b899e80ff02dc433406f8c3a074ca64806e80fb4cc41f94079874a3eba03bc26f226101d62258abe809b058446d4011a876004409180770912122c243887102ce17c437b8180802345441c482d7043a085400886c123fa288c34290c70e1a219c64a804d05420cdc549939f0a764f0403c807b05fe1a6c33a82c70c821bdc76e80751af634a481c817d028d01ee2b481eb08320b1470140798e1a431c1c482a1066e454429d8a93042a08744338c95009a2eac68840778712048c86d8389025633c403b8871157501de38690c700562a8203acbab17b101be3b08c6080bf02dc8918211100d0066179814d02ae30da000c00100321fc2000c0750001006602f8077003222ec30f800100de0cd4089808f00fe01e43d8878700f60dbc619858b081621842b984fd0d2e3ae4470407b8f3201ec8bb807c80f701dc00c88bb00f601fc241848911c213f4270407d80be006400080a700fa21ea00cc05f000201bc19a8019022501de02f800100de0cd4089801900ee23ca03ec00100de0cd40898039007901de000806f066a044c34e807900fa03d43f8871b0e8607b443d862900ee)) (q (ReplayFast.packedGroup 6 0x1a7c86d948d0fe20dbc3368330811703bc01f82e3002647b410f8330811303bc01f86b70b0e005c34f87f10f6204244ce833081032b3c5668a57155901d603a8513197501d6369851300ea3f7c0fc944880eb01d46c187170036007418e907b23c603842ea85d901124c0c22b844b08ea022c07f89bd0102289a070c0751b061c5c0e4801b003a07348f180e101be4c0c5f2886a81c301d46c1851303c61be40cc80ec80eb0afc16091e303c6144c889827703364c0c03a871681bb00fc004c01b001a002454a40db89121b4c283801b20622c9c06d8dd303ba088a06dc0c3040103360138d74814b02dc5a1409787860f64038405f884215c202ac70d01dd00fe1c1803f22d605747c7848b0252015484486bd0149015601f801d00be28fc1c190b102ba04a48b580211f1e122c33884830266029442a860f0d7a18a4a3a823d0d521d2c02a80db0cf223f440287ff1e1203343cf87a91de20f8c77c824d02b223e418693a9063a025c22b85571f020d9206dc1eb20ca0adc70140cda16200fc099916b003a0574094805f147e0e0c7c7848b014a183c3148855047a19c435e86a90e96015424180210cf23c241f1824d11f24ea404b845701fe2cdc5074055804201544cb825904c619e428f85230eae1f340d18a1080bf00fc0ae8129003a45ac28a90b10a764b54367846f125d00fe02f803f019a1de40b38dc4819b033401fc03f0d7a18a41b6403f8a2a0e0ca29824522e2017c77e84c5007d03368588bc4814b04ac28a94531bbe22dc052407b8c82296c37b8dd680bf45ac858805f025a04ba02fd0b100be11bc06680db01ba00f429d807a81bb036c02f846f286a1b543bf40db819a017c2348471216251140958123285e0bfc0b3821f2956008c0458fc120460d3a066c05f08de0e0c28a862928a6033c066942f04223ffa067c12d01b5033636a8f7e80bf017c3148a971fbe0e0c1ec405fa2d6017a04cc2b5285e0bfc831936080bf026402f90b11619027654480fe81330e0c0ae8f8f091602640228fdf03e24ca41ba4099870642c41f085f3025d01ee549807a80bf22bc01f4029a6f2426a00fc01f1c1100860108029003a2712014c05f140600a4085802080bf017c4d98029286a008202fc0cf062a017c19a8099019a027401086791e1e072c51740cf80be267a066c05f040a00a202fc0ff00be00a418f868905b60cd44f38a070c62206c11e829f241103260948243091a229a02fc02901fe216406680c90bca017c03840cd80520dbc17540c981fe1a242c382bd140e320c31880c8816719e4067409d8c42186453740938bbe01c2010ca0b012617145018a071416008408980f50fe21ec404792950412448c0144093941603fc010808f013228dc503405b9256201a010c05b0126282c294802101ea1fc43d883db0139024e505805b0a5203d43f887b107b6024c04ed42f04124a545d840939416016c294858700522164502809d288a1194049409d9416016c0148a070a5203d43f887b107b64a54079853281271a5c15a942f1d92418c18e8ef480b7280c014805b00df478c14c405b80b60994014405b8b8a282a026cd3908ca0132027c2ff0e5e0c9434b80cc808300340274005843215fc0d3862705a20014597825704924f341a180e8800b01c400d800514f100ee0ec93108053050c00e80290076050c48480b300b601bc33c8f8b008226cc4e2899f14020c7c3108b7a80df027455c405b80b600ec3388f8f01660104014813b013201bc57b8ba9174a194c55c406f816601ba02dc14301660104014805b0d52175404980ff138a26cc50280f7133d024e5348af717522e940498ab880b7050c36780b3005204ec501874b00b502ce0a180a186021a4c096943b28523e144aa86bf0356451a020c14301420e140208629126600ec02081e502b902860a1801d028602cc05080410276016c416874a8167050c06d812d028502860148a02808300a40208a02813b16b41c285f3013a2bdc5f3877d0e0e1d7c5bc851b1de24d6439b404181420ff4020813b01fe186433c8a0113ce281422f890e814301040a186cf1f0a0074037c13b1eda016e33c80ff138a26cc2a58a048083050c01d8f8b07fa279c0a1803b1f1617cc09d805b0ed201044848a0101ba2f9c4d94041870a271201dc041141601bc2ea803b0036003403880291212267c50189c51366188433c80a1039e1f9c3478f630e9501be01d801b001a00a409d82c5013202cc5f08909133e03fc50189c50a4a26cc03781cf209a49941618a0081670384014807101660034027813523d1038601d801b058a026400680711d0e013ca4980b281330264504403b807600a4070943b00e209d434786af001a013c2fb81c481c3429401d801b01c207ac202882d0d9e143ca49907515ad038600680ed01e21b3c070804f0d4609cc0e240e180e252440a08ca30fd500ee42c802900761af436086290ab217ec29f8c96807700ec10880e1059e0c4c0a886bf0d42261a0a8c01b001a421c361949b0a1e051e0f581b481c300a401d80e1042e084443384a505a61a942e340e1842e0844433894f214100ee168920f001a013c35286a705263cfa014c0e10432189c8f88f21218e45541f38c5f005200340958ad9093a2c5c2d1803b0d4a47320a1c041141503860208a0b026604ec00d800d01fe) (q (ReplayFast.packedGroup 6 0x6140b386851035002e007943b0622092401485130015003e0078165006e18a4051877f0daa09a413f8032806f003c0b18165009a038c0ef803b00aa03c40d380370209015604d831d001e05940b1804d01c6077c9aa8005031205d404583e3010e40a49ab8661030a068c22780d900aa19c4339811724a6174a04dc00f02ca0c32026c00f02c6059436a86c3061a00140c48175001e058c0b2831d009a09c40cd943f0376026c078924520e5026e04583e326ae061434b92351c7901360b28310801f00140c4808b015e05d40e3809b001e056c07981350a3e0f949b88185021a03bc188823d049244543e7879f054e075c02683cc821b04d41f28005031215dc33c810d0cd64834186879f063a205c7bc409b815e003c04581390226026c09d4139811618c400281890a3e0c4411e913f078d003e00780f4821b04d41f281391eee054a007c16f02c2056405784fb0116003c0c388110f3240140a0810c830f147c95e93ed0286090c00d416f82c20546121800c82830f94899932502773ddc0a8410582fa05bc153811681b3058c07181df0076069c08280208077050409d802080671464051803b02ca363c07181df006603640d280f08277061c0cc8ce8821b3ddc09d40f182ca058c0d440dba8b20c4403dc1111109000607f89cb1392211c4e3800101e100be017907b01be00bc369808b01fe03840c480db10a2023a017c5f901be00bc00d872f00b23f6403d402f81be17e40b88185031219e436980ff00ca03b4070810d11ca0dbc28782a103f200ba086c7af0f621ecc77887df021a4bf432a856d0215076e00d80110c5507660df8e271c6206dc62241bf83b206fc0388c4883b3310c0dc8e2883af03cc773815283ab057405341d3807a057425141d18abe04041ff806a839b06fc75d41c9837a322a0e3c4fb09fa044a038c3b100e1070e1d78070837f0ecc03841b9879601c20dbc3b900e106ce1da807083630ef403841ad88c201c20d5c39900e100862788020835313cc01041a789ea00820d2c3eb004105a60b4802083470fbc01041a18a5e00820ccc5370041061e29c802082cb0594010417d892a00820b7c4970041058e286802082bb14240104141891e008209cc6870c0d0016a1d800480fb112403e40118266004207cc4fb0a3903c633c86b281bb145407c409b87ca149c04d40db8c62094a04ccb130de1024609b8a78811f0374078810b0a0a04ec047817d23be026427c815d0282024409880db02720c1c0e7831f1b620a5c6c0415d891200349d18b2a81e3026404786cd004213fc0ae902e8133023c06e817d091202648f4864b1821026606e80ed01ba023c0b180f102fa12244d38071030a141404c86df0fc21efc3a9808a82c706140c480dd02fa023c35a80f10912175c8bb836f251a1fa43d7851b0f8e249c1f1920b011503c608485050269023e0cc808b0c62058c01f801b001a061c0b79313011e03c20ccc1090a0603ca047c503011d061e00d818680c7018c038419787ae0eec03841958fd601c20c9ce0528ce37c42d989f8805f0f74017418f88b601c20c6d2a9004102060e7901a801f003c0404189801e287203dc00f00f504de00781368023003c0084125801e04920c3c00f0ad106160078a228303003c2a8417f801e25ca0bec00f166105de00783c082eb003c2d34173801e4f020b8c00f0a8905be007938882db003c20c416b801e29620b3c00f0ded058e007938082bf003c575415d801e20f20adc00f11f5054e0078b9882a3003c5c54143801e2c3a0a0c00f155904ee0078b508273003c5744135801e2dd2089c00f16c5042e00789148213003c4c940f7801e24a207ac00f142903ce0078bc281e3003c56140ef801e2b3a076c00f13e503a600789fe81c3003c4d540b1801e274204cc00f12e1023e00789348117003c513405582c6008201ec489004100be2f58070801f1344007402984da3ef2007c0ef001e03fc0148a0d0b8a19f44d0861d007e00bc485828f0632023c655402f8052003c02a8a0c8053003c01485c51ba201640774029807a023c077800f0052268c7fa87f3005e34bc486402f801e19dc086803f13d500a637080ee801f003c0178528801f022c2c3869d0052003c01e40899fe23f7c141404f907e092412f402fa85e0ad40274029805214a407a87f10f620f6c01780b1252900be0708619011200a429480f50fe21ec41ed82db0b0e1a74a179445056a0bfc10494ab043e44c480e8593000e07cc0ff802f1cfa17e434b80991d920cb407487350ef603b4316932700c103b607a87f70dc609541528e7a81d303d43f887b1203a0b6c11340e1811200a429480f50fe21ec41ed80b1252a29fa058c209285d029e27780208113029c014852901ea1fbc778858701de50bc15a8089043e0c74196832b004621ac8a286d318410226369942f05fe0d4ca55832105ea408c373406b9f920082014c77907b6161c03580290aa61ca2014c02904ca022c3bc80f50fe21ec41ed8331109a3eca014c587005200f40478113040a03d452987f10f62252a014c0890052022e01f80ee8053122428782510b0e0cc410480290d2e03d43f887b107b602c43ac91768113161c077808b16a600fc09c406b8d6e161c077803f01121de41ed80f50fe21ec4084806a811319f4077803f0d6e161c045828d0112) (ReplayFast.packedGroup 6 0x9602e9166802b009400a82d3093a50ec2fd85811e4d00568528014804b0b44852859f002b06d4001801b0c6e02d40f540138012526ca0e84a28013000c35f801d00521454287851702ba003c35886a90ce219ec34786930dba07ac004802508ae00542f480ab21fe0b245298013004e00ac2938e351c06193c71b402b800600740f587e50a4e00ac5ef80f9160500ae2938bdf0a5603e45604027938627e40138b89156e0c7c04a40278c6a38e470385d715d9004e27c9065020e0d9417880130cf2175c31a87e313850096007802507be0652012c0030d7e003c35486710d62145c004850f003a00a434782c500823a6401581f08027041c1b2863509f2419417886790c42149c00983152071004e29386dd098e2b8449f8a8d011a04c45488cca801f000c35f80250d5a19c40078013093e0b4a007c003004a057428b800f0266012416880271ed50126169802580061afc0148049004a3e14212402580924314029848d0916126c05280030a2e003c02483d50a2a4404012801d0a1e07ac09986bf21120574014804e80a7000c007804907aa145428b9101004a007428781eb02661afc844815d00520024027c2c5010a012e0018a53003a0b2c15b867900961f9448d81af1245012e001801d01fe4e1418193f108be03e2024c003004a007428b850f03d6145401480490936002416280971816018408c80ff0596131c9f840498006007428b850f004a145404b8c0b094a2eec35f8f8522cd009600186a50a2e003c0998499093e002408d400f80ea000c00786c10d7e1ab433780250d26143c00e851703d600ee54881b4801f000c35f807515490026009849f22aa003c00980291092000c35f80092112143c00e81eb093e067c03681f10e223d6c015d07900750026001801d0a1e07ac24f8029286200240cf40138006128436091771f1a1294849800f003a004c1cf802b1796011616782828057000c35f8029003a1ab435886931e5e07aca4d81b4802b000c09984768027000c250815d0d7e45dc7c684a52126004c35680030d2600a436e824f2936025c8808003003a07ac9c280be80273c347c690930026440404b4013800612843608f8d2126003c2d1801d1a1e0a6c92b8096801f000c00e8d410d82003c1c584a5008a01440258d0f05020a6c8678096801f350428780170026005406e802b094a0114007402b9a82143c00b8013002a037423b80031a82012428b850f0d7e005401481950452000c014801d0d261a94027400f80a611dc04b400980061454a5e80cf027d000e001801100110016041800e800700140b8806f0056000c0bb81890cf2023c35d876900aa03dc02d802b00ad0156002818900b20152002c02b000a00fc0148041005605b427386011a9d01d6014804080df00ac002405b805602c202cc02b02d605dc0c4816d02160c7433c80ed061608f4130405782da217a02ac0ff011e19e40158c09016100be01e81d4805700ac287806f003600fc88981db28760b8c40f82110492036c017404f827e051a026c04d036e01c463b404d839a31ea01dc1eb061d00be002802f02d205e2017c005005e0c9ca5c4037834e4fac010402f85a2001401780f5016e006c2748207049248e2017c547005700a45864005805200bc01581890116057c002817f0aee19e4002808f0eae1ffc3e68ef101321a1c074402f8056057c04581890cf20014047810902860c5c3ab87ff0f9a3bc4017814b030a056c00680fb005202dc2748153098e03ca017c02b02be001404781890cf2050c084831701de0c7c040402b84320242014c03700520022013c0271ebe07f4a2c8884805300dc01486e1005600bc0c2818918220dbc02c803f02e6037c7bb808f02ee2b42015c349007500a601d802b090e18cc01b8059007e05cc24381850022037c7bb808f0052038418c810a80531a140c4867915a20dbc250815d00ca00a481c403ba28e057424388a7229e454402c838b160a0b5c8988039a8b22214188403780561a4413986910056071402b914f006e1a44015848700b234fc56940378d2200ac099803700ae071201bc691005609ca019c93114ea00b2015c02b006604cc0064033826e00ae34c8039090e00ac0958033213650bc0c480391eee121c34c802b025600cc0bb8679090e00e434c802b001a3ddc09581230066023c01f816b0ffe3bc43e3842d030a46dc0454033a13650a2015c6990072121c08d914e8053147c07a400f810e069a001c00f00060014102818880070014014862b000500a60768005231a022c1f284fd031200a407f863119be0c540584029800a0382001c1652876001400186730cde472a001c00f02c6001400180f1034e0c341888f5d000a3c5c11e831d0ce2146c09284d7006600a401585ce8067146c09284d7000a1694015c5d502da0602001c00f0056058c3618005000600847fe856103360c4495c8f6914f60c32001c00f0056058c002817d06223d749cc83f304961e547b489190312066c00185a88057135c00280d5034203c41f18451061a459c045812527320c746bb93570309003e0028264801709c48ee4005800a05840a8800f00ea386a002c00f287600140058939006600dc08b802b00b6002201bc513004e048402d80cc8067144c31480a31b1e013c78c819d1ebe0484635400b8916002a014c08b0312)))) (q (q (ReplayFast.packedGroup 6 0xc109862b08e60202020d1e70c5500f6030800080430154020400f809200a4004800f20063f1c7fb8081018a008401e8c8b00ea013c00a8e2e804302b40048049001e400c0408fc7002200fc0148ebd029a2f747138e2f096227d44f2804713ee147c30f802102b205943728906815b01240078009200602040148cb11b0e04a4027407582520122007c029001e012403a8c310036526a03ac00f0092316403a8129006901d6008803f005201d404583df0a36175407f8b69090227e42588c8c803f007c0564003821e000a05ac01f06c902ce00f90828163007c5d140af8572000a055c01f05e102a600f82ee814f007ca0d40a5803e034a051c01f0559028600f829e8137007c4994099803e29b204ac01f1019024600f8782811f007c1ff408d803e041a045c7930005021e00f94ac810b007ca514081a96e000a03fcf63000501e600f88a480ef007c92240759f16000a037d3bd000501ae00f93c880d3007c8b34067a112000a031c6a900050186353800280bf1b3c001405d8d4a000a02dc6a300050166349800280ab1a4400140538d1e000a023c01f138500d600f81ea804b17cc001401d803e0b12007c01b003e003c02480290252526c00e890111fe241c012831f026236fa012c01f0829003e0078049003600a4a4d814f1b51003e02a804900a6000c00f8009007e00a40738059006a07d4023806905b61ba4a4d86f30e5604a400e820f0416241c835800f02621b3c02f8cc8801f007c1479385001e009202cc059029e1d6c6ca404781ce00d403c804680b3055c6f540558092015400d805b000600a400085f30d4a51cc02c405b80ce2b5202cc157029e37d43ad8d9a80af080c03f405580ce0f7a029c04900a30b3c000404f803e4e12024c0030052074c02480d10dba00546bc4049801a002425483d318260024251848d0052053c02492bf1a75009e00f8026809b007c00d85e68093055c0aa8d54800f035406280d70896001a01dc0410001002e28b8029007a05940c681a70622113c60a800a8063007c20281bd21c5007600d801d004a00ae001801f0d9e0024099803f28761b0c171862b103e08441248adb0055009600f80291386131c4e3401d800604cc00e8031004a19e44db4025804a073c01d4025800604cc01f80248077000c18b803f0076072c496403ba0361f4c3b080ff063a318442289b5132a479c1714031803a00a426389b0804b02a45558aa6803b007418b8025039e14aa012c031023a0092018c51b0052074c29389f50006002425486cf02050096001851b063e0024099803f00520094293803b0cf200c45a4861f054500c6001801f001200c201dc003003e2e0c018c6cf183602b42b540258006007c28d8133007e01ac0ac802500624df4832818326724d42018c01f0cf20a3c4f4861f270a32b2015c29f04f50096001801f00121b3c61081d10ad50076383851b0a3e01ac0e98159023a045200dc0a10005003e18f80b2800f347c017400180060284014801b000e00044fc84c7141d001e0018a4f00190006001800f0b5a08e40038001003a19640128f7122c63a9a012c003003a1964348800f01ca0094321943b06660b4c79e81c105a23d7c0288cce804b16b4320800f0472001c0008ea6803b000c2d6800f000200ac00e80250c92203422984ac804b00ac001801d001e16b411c80070002006c753864301820092015c5ad0056000c00780010036007432489f521fe20342298030805700ac001800f0b5a08e40038001003600740608ea680631fb4751402b801e16b411c80070002006c75989f51d4e000c003801d0a9e0ccc0dd8e0d0b6a385a012c0071d6612bc05c400f803e006c5d180c305a2424401d4001800600740018001025a00040018029025d000600182d105a6014418e830b03fa0c34088800d287600041bd85f519e24f74358400180060034a1d82d3063a0c3408882d1061607f4028802d0412006c5928f6b00ee093c00786bf004a17cc3508d07018e4044015831f000100ae001800d004a17cc2ea831d06160b44104823d006226e45b389b6804b000c18e82d106160824a59830d00365244357840d0cf6009497680ff1372052437d40258006524479b801b01fe1bec2eb89f9098e02ea007c003063a0c2c16982d100a201dc358800f0d85006e168801b063a003418582d3287607f402884e88037006c00fc01d0005006e001801f05a24aec00d9497114a0b4c84880ad0369006e00d801fa42e000a00dc2d300064aeca4d8bf12006007a00ac5270a3e27d2006c003004a14fc169921d0006009429f82d3003600340158015287e04041ff4015802a0122015c0250099005600180250a7e00547ab802b00364e12024c003004a14fc16980490056005400d800d00c60764027840f08361b3c651916728720444442849d014d0096001802b003600343488a910049013e20e925e8093000c00a804f29260124015801b214a03aa027c003009214fc0278052809b000c29f801500aa013475a4055800614fc00a8055009a000c29f8c7280ab000c29f81b703723ac2029c02b002a006c0068a91214a07ac9c29275037e31140db8e26809f000c00a8f568093000c00a80490a7e3d5c23b404980060054a498476805718dc0014025898212fc7948024804f062c0f540158036003454880750029) (ReplayFast.packedGroup 5 0x140318059003e1282003c00f1ee9000e014803b000a0f7c007800909420de4009800500c601642518d41000e000c06580d5012a027c03d80050026018c02c80950619000e0018013000a018c02c803f181601a2001c00f001212841bc8013000a018c02c84a31a8200fc0088007002a020c088802d181611f444280790005001e0028007005e00341ee837900fa0f7a003c00b002a00140148017000e114c00c81d9008e02d40d580651db63b640dc8c92803300141ef401780520d42005c01321ba002c132400f802601bc002c009001a0014251848d002612a41bc838b007e0044361943b168618aa002c017093a002400e8005006e003408e83cf001e0054009871106f2019c014801b008a377c8e686410142006200ec00d002e00dc094849d06f250ec6ef8123239a00e200bc0090942003401f801100260144361804d287604ac464862a802b003400480150952400c04b8009001a0054250848b091a12a401f801100260404047801d002e008c08b862b0add00760068009002a12a4080808f09420074059830c803b50ec0934013801a1afc01e801309520f740cb812b213d004e014805f007a003401f8021004e0e2c1bc80330026048c24e801d0ce900868e28ebd150100762c18d391e9202f423e8a808027006c0188033024600341c58027093a00fc01e812906f200540148013003a004402f8057004200bc02782af004900ce006838b00620054014801b002600fc00886bf007a017c0e984a30dba0b5c831886304ca008600e804b02f6011c0104031801a1afc35e809b00620e2c01987151aa500ce00683790716032401f80270d7a0144091849d006500c600686bf007a1af425483dd00a20222012c641007a0272010c1931bfd007e03c8220802b007c1c58379004a00840518035013200540dd809e802b00242518029006a026461e803f091a009409e8087002a01540e984fd001200d4012803100d605643d18212806300a403289f8802b00a40e98077039208ec01480148043007c00484a30ce2074c01f802900be01fc61280af0061007e801801e8003008400040459092000201bc05d0001009e02d8000803f00341bc849d003e00fc00480370316009c015c01b0055007e006803f06f20044022923100a60164080801e80a701fc053404580020f3c1679123005200d4018808a804b0114012800c808b0004030805300c6017c35e8035014a01d40c8804480eb006c029806300be02c40308715046601dc32385cc80c3014c031805f04ca00d200cc119023e006202ac0550c6a0e82023c047010a25a202acb710c722dba024c45d031e06b44b14003a3ce)) (q (ReplayFast.packedGroup 2 0x9740558f7f04f60244024823d011a18bc0a280a8802b00240018015002e00640d98e26803300540d880712862387a00bc015000a38c40e18e28802300a402381ab000a3b5c006c0930119002e0048003018a01ca004c00b0012003c25184a106f200fc00880130d8650ec0208dde8017000c004800f0026) (q (ReplayFast.packedGroup 1 0x2c0048003001a48ac003400d801e48b407e806d192a11e2003c00300120c4c0218029000e00140098015008e02d43458011001a06ac7248d211d2a) (ReplayFast.packedGroup 0 0x13000200a4033803a80030014001807f0002003c7ba802b0007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31575 : (runProg 6 (evenMask 217) (s31575,get4 s31575 0) p31575).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h44 h63 h64 h76 h84 h90 h93 h94 h99 h106 h108 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31575 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R (R Z5165 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1928,Z6732,Z1928,Z1928⟩,⟨(R (R Z2718 u84 84) u120 120),Z7439,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4244 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1127 u94 94),(R Z5308 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2082 u120 120),(R Z6856 u99 99),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3021 57),Z7677,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4908 u20 20) u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u90 Z1424 90),(R Z5634 u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2362 62),Z6983,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3385⟩,⟨⟨Z674,Z5037,Z674,Z674⟩,⟨(R u106 Z1746 106),Z5794,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u121 Z2547 121),(R Z7192 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4051 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R (R (R Z5184 u20 20) u84 84) u120 120),Z917,Z917⟩,⟨Z1965,Z6751,Z1965,Z1965⟩,⟨(R u62 Z2790 62),Z7465,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z292,(R Z4458 u120 120),Z292,Z292⟩,⟨(R u71 Z1165 71),Z5452,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u122 122),Z6886,(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R u106 Z2183 106) u108 108) u122 122)⟩,⟨Z3102,(R Z7736 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u106 Z473 106),Z4931,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u63 Z1563 63),(R Z5677 u120 120),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u63 Z2407 63),(R Z7020 u99 99),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3456⟩,⟨⟨Z705,(R (R Z5066 u20 20) u84 84),Z705,Z705⟩,⟨Z1790,(R Z5820 u120 120),Z1790,Z1790⟩,⟨Z2605,(R Z7238 u28 28),Z2605,Z2605⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4130 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1046,Z5245,Z1046,Z1046⟩,⟨(R u7 Z1993 7),Z6785,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7531,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4543 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1222,(R Z5491 u120 120),Z1222,Z1222⟩,⟨(R (R Z2240 u99 99) u108 108),Z6906,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R u126 Z3207 126),(R Z7768 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z544 u76 76),Z4985,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1637,(R (R Z5702 u117 117) u120 120),Z1637,Z1637⟩,⟨(R Z2451 u127 127),Z7055,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3527⟩,⟨⟨(R u71 Z745 71),(R (R Z5116 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u44 Z1832 44),(R (R Z5847 u117 117) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2646,Z7262,Z2646,Z2646⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4171 u20 20) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1100,(R Z5281 u117 117),Z1100,Z1100⟩,⟨Z2047,Z6824,Z2047,Z2047⟩,⟨(R u57 Z2936 57),(R Z7596 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4635 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1364 u28 28),Z5601,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2320 u61 61),Z6934,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3328,Z7846,Z3328,Z3328⟩⟩,⟨⟨(R u93 Z631 93),(R Z5008 u117 117),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u1 Z1672 1),(R Z5735 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2490,Z7119,Z2490,Z2490⟩,Z3615⟩,⟨⟨Z799,(R (R (R Z5135 u20 20) u84 84) u120 120),Z799,Z799⟩,⟨(R Z1870 u108 108),(R Z6493 u28 28),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2674,(R Z7300 u99 99),Z2674,Z2674⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3878,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R (R (R Z5169 u20 20) u84 84) u120 120),Z864,Z864⟩,⟨Z1948,Z6737,Z1948,Z1948⟩,⟨(R Z2743 u61 61),(R Z7444 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z247,Z4334,Z247,Z247⟩,⟨(R u7 Z1135 7),Z5434,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6861,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7697,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4913 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u93 Z1487 93),(R Z5639 u117 117),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 (R u106 Z2380 106) 126),(R Z6992 u28 28),(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,Z3424⟩,⟨⟨Z678,Z5042,Z678,Z678⟩,⟨(R u106 Z1752 106),(R Z5799 u120 120),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2576,Z7199,Z2576,Z2576⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4071,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z942 u20 20),(R (R (R Z5190 u20 20) u84 84) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1972,Z6755,Z1972,Z1972⟩,⟨(R u126 Z2818 126),(R Z7472 u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z296,Z4480,Z296,Z296⟩,⟨(R u71 Z1172 71),(R Z5460 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u122 122),Z6890,(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R (R u106 Z2188 106) u108 108) u122 122)⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z7741 u28 28) u99 99),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u106 (R u90 Z485 90) 106),Z4935,(R u106 (R u90 Z485 90) 106),(R u106 (R u90 Z485 90) 106)⟩,⟨(R u93 Z1582 93),(R Z5683 u117 117),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u63 Z2420 63),Z7035,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3472⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u44 Z1820 44),(R Z5825 u120 120),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2611 u122 122),Z7243,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4138 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1054 93),(R Z5254 u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2007 71),Z6791,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7550 u99 99),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4594,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1232 u120 120),(R Z5496 u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u44 Z2250 44),Z6912,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7798 u99 99),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u44 (R u12 Z550 12) 44),Z4989,(R u44 (R u12 Z550 12) 44),(R u44 (R u12 Z550 12) 44)⟩,⟨Z1642,Z5718,Z1642,Z1642⟩,⟨(R u44 Z2455 44),Z7069,(R u44 Z2455 44),(R u44 Z2455 44)⟩,Z3545⟩,⟨⟨(R u71 Z751 71),(R (R Z5121 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u44 Z1836 44),(R (R Z5857 u117 117) u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2660 u99 99),(R Z7273 u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3803⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4180 u20 20) u84 84) u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1105,Z5286,Z1105,Z1105⟩,⟨Z2057,Z6834,Z2057,Z2057⟩,⟨(R u57 Z2945 57),Z7603,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4663 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1375,Z5606,Z1375,Z1375⟩,⟨Z2334,(R Z6939 u99 99),Z2334,Z2334⟩,Z3352⟩,⟨⟨(R u93 Z641 93),Z5022,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u65 Z1703 65),(R Z5740 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2502 u108 108),Z7137,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3619⟩,⟨⟨(R Z806 u76 76),(R (R Z5141 u20 20) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1897,Z6714,Z1897,Z1897⟩,⟨Z2683,(R Z7343 u28 28),Z2683,Z2683⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 Z895 90),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1953,Z6742,Z1953,Z1953⟩,⟨(R u62 Z2774 62),(R Z7448 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z269,Z4362,Z269,Z269⟩,⟨(R u7 Z1143 7),Z5438,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2123 121),(R Z6867 u99 99),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3047 121),(R Z7705 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5654,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R u126 Z2388 126),(R Z6998 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3443⟩,⟨⟨Z689,(R Z5052 u117 117),Z689,Z689⟩,⟨(R u106 Z1756 106),(R Z5807 u117 117),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2585,Z7204,Z2585,Z2585⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4088,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z961,Z5235,Z961,Z961⟩,⟨Z1976,Z6759,Z1976,Z1976⟩,⟨(R u63 Z2827 63),Z7481,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z309 7),Z4523,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1182,Z5474,Z1182,Z1182⟩,⟨(R u44 Z2198 44),(R Z6894 u99 99),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R Z3123 u108 108) u122 122),(R (R Z7749 u28 28) u99 99),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u12 Z503 12),Z4959,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u93 Z1591 93),Z5691,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2431,Z7042,Z2431,Z2431⟩,Z3501⟩,⟨⟨(R u7 Z722 7),(R (R Z5093 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1824,(R (R Z5832 u117 117) u120 120),Z1824,Z1824⟩,⟨Z2620,(R Z7248 u28 28),Z2620,Z2620⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4146 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,Z5261,Z1077,Z1077⟩,⟨(R u71 Z2019 71),Z6797,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2888,Z7579,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z329 71),(R Z4610 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z5587,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6920,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R u126 Z3303 126),(R Z7821 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u12 Z557 12),Z4995,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1653 u94 94),Z5723,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2463,(R Z7075 u99 99),Z2463,Z2463⟩,Z3550⟩,⟨⟨(R u12 Z771 12),(R (R Z5125 u20 20) u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1857,(R Z5866 u120 120),Z1857,Z1857⟩,⟨(R Z2664 u99 99),Z7281,(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3809⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4218,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1112,Z5292,Z1112,Z1112⟩,⟨Z2069,(R Z6840 u28 28),Z2069,Z2069⟩,⟨(R u121 Z2956 121),Z7622,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4696 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1386,(R Z5621 u117 117),Z1386,Z1386⟩,⟨(R Z2344 u125 125),Z6957,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3372⟩,⟨⟨Z653,Z5027,Z653,Z653⟩,⟨Z1724,(R (R Z5747 u117 117) u120 120),Z1724,Z1724⟩,⟨(R Z2506 u108 108),(R Z7152 u99 99),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3642⟩,⟨⟨(R Z810 u76 76),(R (R (R Z5145 u20 20) u84 84) u120 120),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1919,Z6719,Z1919,Z1919⟩,⟨Z2695,Z7412,Z2695,Z2695⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z908 90),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1957,Z6747,Z1957,Z1957⟩,⟨(R u62 Z2783 62),Z7456,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z288,Z4439,Z288,Z288⟩,⟨(R u7 Z1149 7),Z5445,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u106 Z2167 106),Z6882,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z3060 121),Z7730,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4925,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1520 62),Z5661,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2394 126),Z7003,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3451⟩,⟨⟨(R Z701 u94 94),(R (R Z5061 u20 20) u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1773,(R Z5814 u120 120),Z1773,Z1773⟩,⟨Z2596,(R Z7220 u99 99),Z2596,Z2596⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4107 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z968 u84 84),Z5241,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1986 7),Z6764,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 Z2836 63),Z7488,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z316 7),Z4530,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1205 u20 20),Z5482,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2236 u99 99) u108 108),Z6899,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u62 Z3193 62),(R Z7754 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z538,Z4980,Z538,Z538⟩,⟨(R (R Z1628 u28 28) u64 64),Z5696,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2440,Z7047,Z2440,Z2440⟩,Z3519⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1828,(R Z5840 u120 120),Z1828,Z1828⟩,⟨Z2635,Z7257,Z2635,Z2635⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4160 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,Z5266,Z1082,Z1082⟩,⟨Z2036,Z6810,Z2036,Z2036⟩,⟨(R Z2902 u64 64),(R Z7591 u28 28),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4623,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5593,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2310,Z6926,Z2310,Z2310⟩,⟨Z3319,(R Z7826 u99 99),Z3319,Z3319⟩⟩,⟨⟨Z599,Z5003,Z599,Z599⟩,⟨(R Z1658 u94 94),(R Z5729 u120 120),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2482,Z7086,Z2482,Z2482⟩,Z3610⟩,⟨⟨Z787,(R (R Z5131 u20 20) u84 84),Z787,Z787⟩,⟨(R (R Z1866 u99 99) u108 108),Z6089,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2668,Z7294,Z2668,Z2668⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4231,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1121,(R Z5299 u117 117),Z1121,Z1121⟩,⟨Z2078,(R Z6845 u28 28),Z2078,Z2078⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7641,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4722 u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1390 u89 89),(R Z5628 u117 117),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2348,Z6969,Z2348,Z2348⟩,Z3378⟩,⟨⟨Z666,(R Z5032 u117 117),Z666,Z666⟩,⟨(R u106 Z1740 106),Z5790,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u57 Z2518 57),Z7164,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3649⟩,⟨⟨(R u1 Z823 1),(R (R Z5160 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1923 u117 117),Z6725,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7428,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R (R Z5166 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1929,Z6733,Z1929,Z1929⟩,⟨Z2735,Z7441,Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4246,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1128 u94 94),(R Z5310 u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2083,Z6857,Z2083,Z2083⟩,⟨(R u57 Z3022 57),Z7687,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4909 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1427,(R Z5635 u120 120),Z1427,Z1427⟩,⟨(R u62 Z2364 62),(R Z6985 u99 99),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3386⟩,⟨⟨Z675,(R Z5038 u117 117),Z675,Z675⟩,⟨(R u106 Z1749 106),Z5796,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u121 Z2548 121),Z7193,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4054,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z938 u20 20),(R (R Z5185 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1966,Z6752,Z1966,Z1966⟩,⟨(R u62 Z2792 62),Z7466,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z293,(R Z4459 u120 120),Z293,Z293⟩,⟨(R u71 Z1167 71),Z5455,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),Z6887,(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,⟨Z3104,(R Z7738 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),Z4932,(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨(R Z1574 u29 29),Z5678,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2408,Z7022,Z2408,Z2408⟩,Z3458⟩,⟨⟨(R u7 Z707 7),(R (R Z5067 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1791,Z5821,Z1791,Z1791⟩,⟨(R Z2607 u122 122),Z7239,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4131 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1047 u29 29),Z5247,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u7 Z1995 7),(R Z6786 u99 99),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7532 u99 99),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),Z4548,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1229 u84 84),Z5492,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2241 u99 99),(R Z6907 u28 28),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7777 u99 99),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z545,Z4986,Z545,Z545⟩,⟨Z1638,(R Z5703 u117 117),Z1638,Z1638⟩,⟨(R Z2452 u127 127),(R Z7058 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3528⟩,⟨⟨(R u71 Z746 71),(R (R Z5118 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u44 Z1833 44),(R Z5850 u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2648,Z7263,Z2648,Z2648⟩,Z3795⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4174 u20 20) u84 84) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1101,(R Z5282 u120 120),Z1101,Z1101⟩,⟨Z2052,(R Z6829 u28 28),Z2052,Z2052⟩,⟨(R u57 Z2937 57),Z7597,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4639 u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1372,Z5602,Z1372,Z1372⟩,⟨(R Z2321 u61 61),Z6935,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3335,Z7848,Z3335,Z3335⟩⟩,⟨⟨Z632,(R Z5009 u120 120),Z632,Z632⟩,⟨(R u65 Z1692 65),Z5736,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2495,(R Z7121 u99 99),Z2495,Z2495⟩,Z3616⟩,⟨⟨Z800,(R (R Z5136 u20 20) u84 84),Z800,Z800⟩,⟨Z1871,(R Z6557 u28 28),Z1871,Z1871⟩,⟨Z2677,Z7305,Z2677,Z2677⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3879,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R Z5170 u20 20) u84 84),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1949,(R Z6738 u28 28),Z1949,Z1949⟩,⟨(R Z2744 u61 61),(R Z7445 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z266,Z4339,Z266,Z266⟩,⟨(R u7 Z1137 7),Z5435,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6863 u99 99),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3032 57),(R Z7698 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4914 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z5640 u120 120),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R u126 Z2382 126),(R Z6993 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3425⟩,⟨⟨Z679,(R Z5043 u117 117),Z679,Z679⟩,⟨(R u106 Z1753 106),Z5800,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2581,Z7200,Z2581,Z2581⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4079,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z943,Z5213,Z943,Z943⟩,⟨Z1973,Z6756,Z1973,Z1973⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7473 u99 99),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z297,Z4486,Z297,Z297⟩,⟨(R u71 Z1174 71),(R Z5461 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2189,(R Z6891 u28 28),Z2189,Z2189⟩,⟨(R Z3119 u122 122),(R Z7742 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u106 (R u90 Z486 90) 106),Z4954,(R u106 (R u90 Z486 90) 106),(R u106 (R u90 Z486 90) 106)⟩,⟨Z1584,Z5685,Z1584,Z1584⟩,⟨Z2423,Z7036,Z2423,Z2423⟩,Z3489⟩,⟨⟨(R u7 Z716 7),(R (R Z5071 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1821,Z5826,Z1821,Z1821⟩,⟨(R Z2612 u122 122),Z7245,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4139 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1060 93),(R Z5255 u120 120),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2012 71),Z6792,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7566,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4595,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5499 u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6914,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7800 u99 99),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z551 12),Z4991,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1649,Z5719,Z1649,Z1649⟩,⟨Z2456,Z7071,Z2456,Z2456⟩,Z3546⟩,⟨⟨Z758,(R (R Z5122 u20 20) u84 84),Z758,Z758⟩,⟨Z1837,(R Z5858 u117 117),Z1837,Z1837⟩,⟨Z2661,(R Z7275 u99 99),Z2661,Z2661⟩,Z3805⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4182 u20 20) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1106,Z5287,Z1106,Z1106⟩,⟨Z2058,Z6836,Z2058,Z2058⟩,⟨(R u57 Z2947 57),(R Z7612 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4666,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1376,Z5617,Z1376,Z1376⟩,⟨Z2336,Z6940,Z2336,Z2336⟩,Z3353⟩,⟨⟨(R u93 Z644 93),Z5023,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1704 65),Z5741,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2503 u108 108),(R Z7138 u99 99),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3620⟩,⟨⟨(R Z807 u76 76),(R (R Z5142 u20 20) u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1899,Z6715,Z1899,Z1899⟩,⟨(R Z2689 u20 20),Z7406,(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z897,(R (R (R Z5175 u20 20) u84 84) u120 120),Z897,Z897⟩,⟨Z1954,Z6743,Z1954,Z1954⟩,⟨(R u62 Z2777 62),(R Z7450 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z270,Z4427,Z270,Z270⟩,⟨(R u7 Z1145 7),(R Z5439 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2125 121),(R Z6868 u99 99),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3048 121),(R Z7715 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4918 u20 20) u84 84) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z5655,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R u126 Z2390 126),(R Z6999 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3445⟩,⟨⟨Z691,(R Z5054 u120 120),Z691,Z691⟩,⟨Z1757,(R Z5808 u120 120),Z1757,Z1757⟩,⟨Z2586,Z7206,Z2586,Z2586⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4091,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z964 u84 84),Z5236,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1977,Z6761,Z1977,Z1977⟩,⟨Z2828,Z7482,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z312 7),Z4524,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1197,Z5475,Z1197,Z1197⟩,⟨Z2207,Z6895,Z2207,Z2207⟩,⟨(R u62 Z3190 62),(R (R Z7751 u28 28) u99 99),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z519,Z4960,Z519,Z519⟩,⟨(R Z1604 u127 127),Z5693,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2432,(R Z7043 u28 28),Z2432,Z2432⟩,Z3505⟩,⟨⟨(R u7 Z723 7),(R (R Z5094 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1825,(R Z5833 u117 117),Z1825,Z1825⟩,⟨Z2623,(R (R Z7250 u28 28) u99 99),Z2623,Z2623⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4148 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1078,Z5262,Z1078,Z1078⟩,⟨(R u71 Z2023 71),Z6798,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2897,(R Z7588 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z330 71),(R Z4611 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5589,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u44 (R u12 Z2262 12) 44),(R Z6922 u28 28),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨(R u126 Z3306 126),(R Z7822 u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u44 (R u12 Z559 12) 44),(R Z4998 u117 117),(R u44 (R u12 Z559 12) 44),(R u44 (R u12 Z559 12) 44)⟩,⟨(R Z1654 u94 94),Z5725,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2469,Z7076,Z2469,Z2469⟩,Z3551⟩,⟨⟨Z774,(R (R Z5127 u20 20) u84 84),Z774,Z774⟩,⟨Z1860,(R (R Z5869 u117 117) u120 120),Z1860,Z1860⟩,⟨(R Z2665 u99 99),Z7285,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3818⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4219,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1114,(R Z5294 u117 117),Z1114,Z1114⟩,⟨Z2071,(R (R Z6841 u28 28) u99 99),Z2071,Z2071⟩,⟨(R u121 Z2961 121),Z7625,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4711 u117 117) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1387,(R Z5622 u120 120),Z1387,Z1387⟩,⟨(R Z2345 u125 125),(R Z6961 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3373⟩,⟨⟨Z654,Z5029,Z654,Z654⟩,⟨(R Z1734 u42 42),(R Z5748 u117 117),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2507,(R Z7155 u99 99),Z2507,Z2507⟩,Z3644⟩,⟨⟨Z811,(R (R Z5146 u20 20) u84 84),Z811,Z811⟩,⟨(R Z1920 u117 117),Z6720,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2700,(R Z7413 u28 28),Z2700,Z2700⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3903 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z909,(R (R (R Z5180 u20 20) u84 84) u120 120),Z909,Z909⟩,⟨Z1961,Z6748,Z1961,Z1961⟩,⟨(R u62 Z2786 62),Z7458,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z289,Z4443,Z289,Z289⟩,⟨(R u71 Z1158 71),Z5447,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u106 Z2169 106),Z6883,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z3069 u127 127),Z7732,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z436 u89 89),Z4926,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R Z1521 u26 26) u29 29),Z5672,(R (R Z1521 u26 26) u29 29),(R (R Z1521 u26 26) u29 29)⟩,⟨Z2401,Z7004,Z2401,Z2401⟩,Z3452⟩,⟨⟨(R Z702 u94 94),(R (R Z5062 u20 20) u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1787,Z5817,Z1787,Z1787⟩,⟨Z2598,Z7222,Z2598,Z2598⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4111 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,Z5242,Z969,Z969⟩,⟨(R u7 Z1987 7),(R Z6769 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z2839 63),(R Z7491 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4539 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1207 u20 20),Z5488,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2237 u99 99) u108 108),Z6900,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7761 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),Z4982,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5698 u117 117),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2448 u127 127),Z7048,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3521⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5099 u20 20) u84 84) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u44 Z1829 44),Z5841,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2640,(R Z7258 u99 99),Z2640,Z2640⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4162 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1087,Z5277,Z1087,Z1087⟩,⟨Z2041,(R Z6811 u99 99),Z2041,Z2041⟩,⟨(R Z2904 u64 64),(R Z7592 u28 28),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z334,Z4624,Z334,Z334⟩,⟨Z1341,(R Z5594 u117 117),Z1341,Z1341⟩,⟨(R Z2316 u61 61),Z6929,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3321,(R Z7832 u99 99),Z3321,Z3321⟩⟩,⟨⟨Z621,Z5004,Z621,Z621⟩,⟨Z1659,Z5730,Z1659,Z1659⟩,⟨Z2484,(R Z7097 u28 28),Z2484,Z2484⟩,Z3611⟩,⟨⟨Z788,(R (R Z5132 u20 20) u84 84),Z788,Z788⟩,⟨(R Z1867 u99 99),(R Z6309 u28 28),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2669,Z7296,Z2669,Z2669⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4239 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5300 u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2079 u120 120),(R Z6846 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3018,(R (R Z7645 u28 28) u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z366 71),(R Z4724 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1391 u89 89),(R Z5629 u120 120),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R u62 Z2351 62),(R Z6972 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3380⟩,⟨⟨Z667,(R Z5033 u120 120),Z667,Z667⟩,⟨Z1741,Z5791,Z1741,Z1741⟩,⟨(R u121 Z2535 121),Z7171,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3651⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5161 u20 20) u84 84) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,Z6726,Z1924,Z1924⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7434 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3876,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R (R Z5167 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1931,Z6735,Z1931,Z1931⟩,⟨(R Z2740 u61 61),Z7442,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4248,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,Z5431,Z1129,Z1129⟩,⟨(R u57 Z2095 57),Z6858,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7688 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z386,(R (R Z4910 u20 20) u84 84),Z386,Z386⟩,⟨(R u90 Z1433 90),Z5636,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2368 62),Z6986,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3388⟩,⟨⟨Z676,(R Z5039 u120 120),Z676,Z676⟩,⟨Z1750,Z5797,Z1750,Z1750⟩,⟨(R Z2556 u117 117),(R Z7195 u99 99),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4056,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z940 u20 20),(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1969,Z6753,Z1969,Z1969⟩,⟨(R u126 Z2815 126),(R Z7468 u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z294,Z4462,Z294,Z294⟩,⟨(R u71 Z1169 71),Z5457,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z6888,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3106,(R Z7739 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u90 Z483 90),(R Z4933 u117 117),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u93 Z1580 93),Z5680,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u63 Z2411 63),Z7024,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3470⟩,⟨⟨(R u7 Z710 7),(R (R Z5068 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1818,Z5823,Z1818,Z1818⟩,⟨(R Z2608 u122 122),Z7240,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4132 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1049 u29 29),Z5249,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1996 7),Z6788,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2874 u117 117) u120 120),Z7534,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z322 71),Z4589,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5494,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u44 Z2248 44),Z6908,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3231 63),Z7788,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4987 u117 117),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1639,(R Z5705 u120 120),Z1639,Z1639⟩,⟨(R Z2453 u127 127),Z7059,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3530⟩,⟨⟨(R u71 Z748 71),(R (R Z5119 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1834,(R Z5854 u120 120),Z1834,Z1834⟩,⟨Z2652,Z7264,Z2652,Z2652⟩,Z3799⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4175 u20 20) u84 84) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1102,Z5283,Z1102,Z1102⟩,⟨Z2053,Z6831,Z2053,Z2053⟩,⟨(R u57 Z2939 57),(R Z7598 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4642,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1373,(R Z5604 u117 117),Z1373,Z1373⟩,⟨Z2323,(R Z6936 u28 28),Z2323,Z2323⟩,Z3341⟩,⟨⟨(R u93 Z635 93),Z5010,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1694 65),Z5738,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2500,(R Z7128 u28 28),Z2500,Z2500⟩,Z3617⟩,⟨⟨Z804,(R (R Z5139 u20 20) u84 84),Z804,Z804⟩,⟨Z1879,Z6661,Z1879,Z1879⟩,⟨Z2678,(R Z7322 u28 28),Z2678,Z2678⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3880,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z887 u20 20),(R (R Z5172 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1950,Z6740,Z1950,Z1950⟩,⟨(R Z2745 u61 61),(R (R Z7446 u28 28) u99 99),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z267,Z4343,Z267,Z267⟩,⟨(R u7 Z1139 7),Z5436,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6864 u99 99),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3033 57),Z7700,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4915 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z5643 u117 117),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R u126 Z2384 126),(R Z6995 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3427⟩,⟨⟨Z680,(R Z5044 u120 120),Z680,Z680⟩,⟨Z1754,(R Z5803 u117 117),Z1754,Z1754⟩,⟨Z2582,Z7201,Z2582,Z2582⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4080,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z956,Z5215,Z956,Z956⟩,⟨Z1974,(R Z6757 u99 99),Z1974,Z1974⟩,⟨Z2825,Z7477,Z2825,Z2825⟩⟩,⟨⟨Z298,(R Z4499 u117 117),Z298,Z298⟩,⟨(R u71 Z1175 71),Z5462,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 Z2194 44),Z6892,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7743 u28 28),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z493,Z4955,Z493,Z493⟩,⟨Z1585,Z5687,Z1585,Z1585⟩,⟨Z2428,Z7038,Z2428,Z2428⟩,Z3498⟩,⟨⟨(R u7 Z719 7),(R (R Z5090 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1822,(R Z5828 u117 117),Z1822,Z1822⟩,⟨Z2613,Z7246,Z2613,Z2613⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4142 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1072 u117 117),Z5256,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2013 71),Z6794,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2884,(R Z7568 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z327 71),(R Z4607 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5504 u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6915,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7801 u99 99),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u44 (R u12 Z553 12) 44),Z4993,(R u44 (R u12 Z553 12) 44),(R u44 (R u12 Z553 12) 44)⟩,⟨Z1650,(R Z5721 u117 117),Z1650,Z1650⟩,⟨(R u44 Z2459 44),(R Z7072 u28 28),(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3547⟩,⟨⟨(R u12 Z759 12),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R u44 Z1838 44),(R Z5860 u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2662 u99 99),(R Z7276 u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3806⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4183 u20 20) u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1108,(R Z5288 u117 117),Z1108,Z1108⟩,⟨Z2061,Z6837,Z2061,Z2061⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7613 u99 99),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4679 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1377,Z5618,Z1377,Z1377⟩,⟨Z2339,Z6944,Z2339,Z2339⟩,Z3357⟩,⟨⟨Z647,(R Z5025 u117 117),Z647,Z647⟩,⟨(R Z1706 u99 99),(R Z5743 u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2504,Z7140,Z2504,Z2504⟩,Z3633⟩,⟨⟨Z808,(R (R Z5143 u20 20) u84 84),Z808,Z808⟩,⟨Z1902,Z6716,Z1902,Z1902⟩,⟨(R Z2691 u20 20),Z7408,(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z899 90),(R (R Z5176 u20 20) u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1955,Z6745,Z1955,Z1955⟩,⟨(R u62 Z2780 62),(R Z7451 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z271,Z4434,Z271,Z271⟩,⟨(R u7 Z1146 7),(R Z5440 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),Z6875,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3058 121),(R Z7716 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4919 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1515 62),Z5656,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 (R u106 Z2391 106) 126),Z7001,(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,Z3446⟩,⟨⟨Z696,(R (R Z5058 u20 20) u84 84),Z696,Z696⟩,⟨(R u106 Z1758 106),(R (R Z5811 u117 117) u120 120),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2589,Z7210,Z2589,Z2589⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4095,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z966 u84 84),Z5238,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1981 7),Z6762,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2830 63),Z7486,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z314 7),Z4527,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1198,(R Z5477 u117 117),Z1198,Z1198⟩,⟨Z2228,Z6896,Z2228,Z2228⟩,⟨(R u62 Z3191 62),(R (R Z7752 u28 28) u99 99),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z532,Z4964,Z532,Z532⟩,⟨Z1606,(R Z5694 u117 117),Z1606,Z1606⟩,⟨Z2434,Z7044,Z2434,Z2434⟩,Z3506⟩,⟨⟨(R u7 Z725 7),(R (R Z5095 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u44 Z1826 44),Z5838,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2632,(R Z7255 u28 28),Z2632,Z2632⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4154 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,(R Z5264 u117 117),Z1079,Z1079⟩,⟨(R Z2024 u99 99),(R Z6799 u99 99),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R Z2899 u64 64),(R Z7589 u28 28),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4614,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),Z5591,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨Z2295,Z6923,Z2295,Z2295⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7824 u99 99),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u44 (R u12 Z561 12) 44),(R Z4999 u120 120),(R u44 (R u12 Z561 12) 44),(R u44 (R u12 Z561 12) 44)⟩,⟨(R Z1655 u94 94),Z5726,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u44 Z2472 44),Z7077,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3575⟩,⟨⟨(R u12 Z777 12),(R (R Z5129 u20 20) u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1863,(R Z6001 u99 99),Z1863,Z1863⟩,⟨Z2666,Z7291,Z2666,Z2666⟩,Z3821⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4223,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1115,Z5296,Z1115,Z1115⟩,⟨Z2074,(R Z6842 u28 28),Z2074,Z2074⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z7626,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4712 u117 117) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1388 u89 89),Z5625,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R Z2346 u125 125),Z6962,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3375⟩,⟨⟨Z657,Z5030,Z657,Z657⟩,⟨(R Z1736 u42 42),(R Z5750 u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u57 Z2509 57),(R Z7157 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3645⟩,⟨⟨(R u1 Z814 1),(R (R Z5158 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1921 u117 117),Z6723,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2706,Z7418,Z2706,Z2706⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3923,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z910 90),(R (R Z5181 u20 20) u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1962,Z6749,Z1962,Z1962⟩,⟨(R u62 Z2787 62),Z7459,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z290,Z4447,Z290,Z290⟩,⟨(R u71 Z1161 71),Z5448,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u106 Z2171 106),Z6884,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3071,(R Z7733 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z440,Z4928,Z440,Z440⟩,⟨Z1553,Z5673,Z1553,Z1553⟩,⟨Z2402,Z7007,Z2402,Z2402⟩,Z3454⟩,⟨⟨(R Z703 u94 94),(R (R Z5064 u20 20) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1788,Z5818,Z1788,Z1788⟩,⟨Z2599,Z7225,Z2599,Z2599⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4116,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,(R Z5243 u117 117),Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z6782,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z2840 63),Z7510,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4540 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1208 u20 20),Z5489,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2238 u108 108),Z6903,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 Z3201 126),(R Z7762 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z541 u76 76),Z4983,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1630 u64 64),(R Z5699 u120 120),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2449,Z7051,Z2449,Z2449⟩,Z3522⟩,⟨⟨(R u71 Z740 71),(R (R Z5100 u20 20) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1830,(R Z5843 u117 117),Z1830,Z1830⟩,⟨Z2643,Z7259,Z2643,Z2643⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4166 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,Z5278,Z1088,Z1088⟩,⟨Z2042,Z6817,Z2042,Z2042⟩,⟨(R u57 Z2933 57),(R Z7594 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4625,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1355,Z5596,Z1355,Z1355⟩,⟨(R Z2318 u61 61),Z6931,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3322,Z7841,Z3322,Z3322⟩⟩,⟨⟨(R Z625 u29 29),Z5005,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u1 Z1663 1),Z5732,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2488,Z7098,Z2488,Z2488⟩,Z3613⟩,⟨⟨Z794,(R (R Z5133 u20 20) u84 84),Z794,Z794⟩,⟨(R (R Z1868 u99 99) u108 108),Z6329,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2671,(R Z7297 u28 28),Z2671,Z2671⟩,Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4240 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1124 u94 94),Z5301,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2080 u120 120),(R Z6847 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7650 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4904 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1393 u89 89),Z5632,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u62 Z2356 62),Z6976,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3382⟩,⟨⟨Z669,Z5034,Z669,Z669⟩,⟨(R u106 Z1743 106),(R Z5792 u117 117),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u121 Z2541 121),Z7172,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3661⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5162 u20 20) u84 84) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1925,Z6729,Z1925,Z1925⟩,⟨(R Z2716 u84 84),Z7436,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3877,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z859 u89 89),(R (R (R Z5168 u20 20) u84 84) u117 117),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1937,Z6736,Z1937,Z1937⟩,⟨(R Z2741 u61 61),Z7443,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4327,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),Z5432,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6860,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7695 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z387,(R (R Z4912 u20 20) u84 84),Z387,Z387⟩,⟨(R (R Z1445 u76 76) u84 84),Z5638,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2377 126),Z6990,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3390⟩,⟨⟨Z677,Z5040,Z677,Z677⟩,⟨Z1751,(R Z5798 u117 117),Z1751,Z1751⟩,⟨Z2560,Z7197,Z2560,Z2560⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4063,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z941 u20 20),(R (R (R Z5188 u20 20) u84 84) u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1971,(R Z6754 u28 28),Z1971,Z1971⟩,⟨(R u126 Z2816 126),(R Z7469 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z295,Z4478,Z295,Z295⟩,⟨(R u71 Z1171 71),Z5458,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u106 Z2187 106) u122 122),Z6889,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3115,(R Z7740 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u106 Z484 106),(R Z4934 u120 120),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u93 Z1581 93),Z5682,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u63 Z2413 63),Z7026,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3471⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1819,(R Z5824 u117 117),Z1819,Z1819⟩,⟨(R Z2610 u122 122),(R Z7241 u99 99),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4137 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1051 93),Z5251,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1997 7),Z6790,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7537,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),Z4591,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5495 u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6911,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7789,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4988 u120 120),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1640,Z5717,Z1640,Z1640⟩,⟨Z2454,(R Z7061 u99 99),Z2454,Z2454⟩,Z3531⟩,⟨⟨(R u71 Z749 71),(R (R Z5120 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u44 Z1835 44),Z5855,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2657,(R Z7265 u99 99),Z2657,Z2657⟩,Z3801⟩⟩,⟨⟨⟨Z141,(R (R (R Z4178 u20 20) u84 84) u120 120),Z141,Z141⟩,⟨Z1103,Z5285,Z1103,Z1103⟩,⟨Z2055,(R Z6832 u99 99),Z2055,Z2055⟩,⟨(R u57 Z2940 57),Z7600,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4659 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1374,(R Z5605 u120 120),Z1374,Z1374⟩,⟨Z2332,Z6937,Z2332,Z2332⟩,Z3351⟩,⟨⟨(R u93 Z637 93),Z5021,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u65 Z1695 65),(R Z5739 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2501 u108 108),(R Z7132 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3618⟩,⟨⟨(R Z805 u76 76),(R (R Z5140 u20 20) u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1893,Z6713,Z1893,Z1893⟩,⟨Z2680,Z7337,Z2680,Z2680⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z5173 u20 20) u84 84),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1951,(R Z6741 u99 99),Z1951,Z1951⟩,⟨Z2772,(R Z7447 u28 28),Z2772,Z2772⟩⟩,⟨⟨Z268,(R Z4359 u120 120),Z268,Z268⟩,⟨(R u7 Z1141 7),Z5437,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2121 121),(R Z6866 u99 99),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3046 121),Z7703,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4916 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5650 u120 120),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u126 (R u106 Z2386 106) 126),(R Z6996 u28 28),(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,Z3430⟩,⟨⟨Z683,(R Z5047 u117 117),Z683,Z683⟩,⟨(R u106 Z1755 106),(R Z5804 u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2584,Z7203,Z2584,Z2584⟩,Z3690⟩⟩,⟨⟨⟨Z35,Z4087,Z35,Z35⟩,⟨Z958,(R Z5218 u117 117),Z958,Z958⟩,⟨Z1975,Z6758,Z1975,Z1975⟩,⟨Z2826,Z7480,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z304 7),Z4506,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1177,Z5473,Z1177,Z1177⟩,⟨(R u44 Z2196 44),Z6893,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7746 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u12 Z500 12),Z4957,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u93 Z1590 93),(R Z5690 u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2429,Z7041,Z2429,Z2429⟩,Z3500⟩,⟨⟨(R u7 Z720 7),(R (R Z5091 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u44 Z1823 44),(R Z5829 u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2619,Z7247,Z2619,Z2619⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4144 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,Z5259,Z1076,Z1076⟩,⟨(R u71 Z2018 71),Z6795,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2885,(R Z7578 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z328 71),(R Z4608 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u90 Z1328 90),(R Z5506 u120 120),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6919,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R u126 Z3302 126),Z7810,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u44 (R u12 Z555 12) 44),Z4994,(R u44 (R u12 Z555 12) 44),(R u44 (R u12 Z555 12) 44)⟩,⟨Z1652,(R Z5722 u120 120),Z1652,Z1652⟩,⟨(R u44 Z2461 44),Z7073,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3548⟩,⟨⟨(R u12 Z770 12),(R (R (R Z5124 u20 20) u84 84) u120 120),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1856,(R Z5864 u117 117),Z1856,Z1856⟩,⟨(R Z2663 u99 99),(R Z7277 u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3808⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4195,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1109,(R Z5289 u120 120),Z1109,Z1109⟩,⟨Z2067,(R Z6839 u28 28),Z2067,Z2067⟩,⟨(R u121 Z2955 121),Z7621,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4683 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1384,Z5619,Z1384,Z1384⟩,⟨(R Z2342 u125 125),Z6950,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3359⟩,⟨⟨Z652,(R Z5026 u120 120),Z652,Z652⟩,⟨Z1712,(R Z5744 u120 120),Z1712,Z1712⟩,⟨(R Z2505 u108 108),Z7143,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3635⟩,⟨⟨(R Z809 u76 76),(R (R (R Z5144 u20 20) u84 84) u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1908,Z6717,Z1908,Z1908⟩,⟨Z2694,Z7409,Z2694,Z2694⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z907 90),(R (R Z5178 u20 20) u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1956,Z6746,Z1956,Z1956⟩,⟨(R u62 Z2781 62),(R Z7452 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z287,Z4435,Z287,Z287⟩,⟨(R u7 Z1148 7),Z5443,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),Z6876,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),Z7724,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4924,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 Z1516 62),(R Z5659 u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 (R u106 Z2393 106) 126),(R Z7002 u99 99),(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,Z3449⟩,⟨⟨(R Z699 u94 94),(R (R Z5060 u20 20) u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1761,(R Z5812 u117 117),Z1761,Z1761⟩,⟨Z2590,(R Z7217 u28 28),Z2590,Z2590⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4099,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z967 u84 84),Z5240,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1984 7),Z6763,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 Z2834 63),Z7487,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u7 Z315 7),Z4528,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1203 u20 20),(R Z5478 u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2234,Z6898,Z2234,Z2234⟩,⟨(R u62 Z3192 62),(R (R Z7753 u28 28) u99 99),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z535,Z4979,Z535,Z535⟩,⟨Z1614,(R Z5695 u120 120),Z1614,Z1614⟩,⟨Z2438,(R Z7046 u99 99),Z2438,Z2438⟩,Z3517⟩,⟨⟨(R u71 Z733 71),(R (R Z5096 u20 20) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u44 Z1827 44),(R Z5839 u117 117),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2634,(R Z7256 u28 28),Z2634,Z2634⟩,Z3782⟩⟩,⟨⟨⟨Z88,(R (R Z4159 u20 20) u84 84),Z88,Z88⟩,⟨Z1081,(R Z5265 u120 120),Z1081,Z1081⟩,⟨Z2030,(R Z6808 u28 28),Z2030,Z2030⟩,⟨(R Z2900 u64 64),(R (R Z7590 u28 28) u99 99),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4621,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z5592,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨Z2297,(R Z6925 u99 99),Z2297,Z2297⟩,⟨Z3318,(R Z7825 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u44 (R u12 Z564 12) 44),Z5000,(R u44 (R u12 Z564 12) 44),(R u44 (R u12 Z564 12) 44)⟩,⟨(R Z1656 u94 94),(R Z5728 u117 117),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2478 u64 64),Z7080,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3602⟩,⟨⟨Z782,(R (R Z5130 u20 20) u84 84),Z782,Z782⟩,⟨(R (R Z1865 u99 99) u108 108),Z6029,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2667,Z7292,Z2667,Z2667⟩,Z3823⟩⟩,⟨⟨⟨Z194,Z4227,Z194,Z194⟩,⟨Z1118,Z5298,Z1118,Z1118⟩,⟨(R Z2077 u120 120),(R Z6843 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7632,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4714 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1389 u89 89),Z5626,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R Z2347 u125 125),Z6965,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3376⟩,⟨⟨Z663,Z5031,Z663,Z663⟩,⟨Z1739,Z5789,Z1739,Z1739⟩,⟨(R u57 Z2512 57),Z7158,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3647⟩,⟨⟨(R u1 Z817 1),(R (R Z5159 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1922 u117 117),(R Z6724 u99 99),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2713 u120 120),Z7421,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4050 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z913 u84 84),(R (R (R Z5183 u20 20) u84 84) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1963,Z6750,Z1963,Z1963⟩,⟨(R u62 Z2789 62),(R Z7461 u99 99),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z291,(R Z4455 u117 117),Z291,Z291⟩,⟨(R u71 Z1163 71),(R Z5450 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u106 Z2180 106),Z6885,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7734 u28 28) u99 99),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u90 Z472 90),Z4930,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u63 Z1560 63),Z5674,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u63 Z2404 63),(R Z7016 u99 99),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3455⟩,⟨⟨(R Z704 u94 94),(R (R Z5065 u20 20) u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1789,(R Z5819 u117 117),Z1789,Z1789⟩,⟨Z2602,Z7227,Z2602,Z2602⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4122 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1044 u29 29),(R Z5244 u120 120),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1992 7),(R Z6783 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2848,Z7520,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z319 71),(R Z4542 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1210,(R Z5490 u117 117),Z1210,Z1210⟩,⟨(R (R Z2239 u99 99) u108 108),Z6905,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R u126 Z3202 126),(R Z7767 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z543 u76 76),Z4984,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5700,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2450 u127 127),Z7052,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3524⟩,⟨⟨(R u71 Z742 71),(R (R Z5115 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1831,(R Z5844 u120 120),Z1831,Z1831⟩,⟨Z2644,Z7260,Z2644,Z2644⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4170 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1098,Z5279,Z1098,Z1098⟩,⟨Z2044,Z6818,Z2044,Z2044⟩,⟨(R u57 Z2935 57),(R Z7595 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4627,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1358,Z5599,Z1358,Z1358⟩,⟨(R Z2319 u61 61),Z6933,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3326,Z7842,Z3326,Z3326⟩⟩,⟨⟨(R u93 Z628 93),Z5006,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u1 Z1666 1),(R Z5734 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2489,Z7112,Z2489,Z2489⟩,Z3614⟩,⟨⟨Z798,(R (R (R Z5134 u20 20) u84 84) u117 117),Z798,Z798⟩,⟨(R (R Z1869 u99 99) u108 108),Z6337,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2672,Z7298,Z2672,Z2672⟩,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4243 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1126 u94 94),(R (R Z5307 u117 117) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2081 u120 120),Z6854,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3020 57),Z7675,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4906 u20 20) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u90 Z1421 90),Z5633,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 Z2358 62),Z6980,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3384⟩,⟨⟨Z673,Z5036,Z673,Z673⟩,⟨Z1744,(R Z5793 u120 120),Z1744,Z1744⟩,⟨(R u121 Z2542 121),Z7191,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3663⟩,⟨⟨(R u65 Z847 65),(R (R Z5163 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1926,Z6731,Z1926,Z1926⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7437 u99 99),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31575 ok31575)
