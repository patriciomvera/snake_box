import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s27426 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211615) (lf 90117) (lf 90117)) (node (lf 100066766635142) (lf 9150485866255372320796) (lf 100066766635142) (lf 100066766635142)) (node (lf 130305886871749) (lf 8265096218100487585864) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835916005) (lf 7305604284502109274124) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 81000833945388945089052676) (lf 1008892087766876188) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105564995944592) (lf 954875276826345512) (lf 105564995944592) (lf 105564995944592)) (node (lf 990910679573217476) (lf 136353669906516) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1085498367919587504) (lf 8781541973183208931348) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1220755) (lf 1116998269764829248) (lf 1220755) (lf 1220755)) (node (lf 35738356162593) (lf 8855392013067104190508) (lf 35738356162593) (lf 35738356162593)) (node (lf 52232909840411) (lf 7231754255613330292744) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018097) (lf 101166881308704) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127663780156267462668) (lf 1080990363735162982) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12027664488512367419458) (lf 1117002666804314170) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 57731139264581) (lf 7010510420318724866056) (lf 57731139264581) (lf 57731139264581)) (node (lf 3309861) (lf 7305793449980110340134) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 1008892084881145884) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 8855464086054305038408) (lf 6375989323) (lf 6375989323)) (node (lf 16040681643) (lf 7453232280287582666764) (lf 16040681643) (lf 16040681643))) (node (node (lf 647215) (lf 123154362794024) (lf 647215) (lf 647215)) (node (lf 1507476) (lf 1117010363385823272) (lf 1507476) (lf 1507476)) (node (lf 119311441748167) (lf 16107044954) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859795) (lf 855785094336987158) (lf 1859795) (lf 1859795))) (node (node (lf 1252030385236402194) (lf 112156226453515) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 5033746499) (lf 954863182198292534) (lf 5033746499) (lf 5033746499)) (node (lf 15101305037) (lf 8191020976244990836744) (lf 15101305037) (lf 15101305037)) (node (lf 3326211) (lf 999907975236206624) (lf 3326211) (lf 3326211))) (node (node (lf 4228112411) (lf 864776894657396764) (lf 4228112411) (lf 4228112411)) (node (lf 48933166964805) (lf 15435874362) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 7969786148149640167432) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 7453340386469849055280) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483200005) (lf 3539321) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292621) (lf 918828887084204072) (lf 97318390292621) (lf 97318390292621)) (node (lf 7583932489) (lf 117661435084876) (lf 7583932489) (lf 7583932489)) (node (lf 1941709) (lf 8191327223218675843084) (lf 1941709) (lf 1941709))) (node (node (lf 139277) (lf 1035922481355735084) (lf 139277) (lf 139277)) (node (lf 12953526455) (lf 1117024657037197352) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348821) (lf 9150666050922397696102) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130743) (lf 101165404782618) (lf 16712130743) (lf 16712130743))) (node (node (lf 14564139157) (lf 14228185172) (lf 14564139157) (lf 14564139157)) (node (lf 55531042086981) (lf 8855355989767643299894) (lf 55531042086981) (lf 55531042086981)) (node (lf 1008928926440472734) (lf 693629111553441800) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3326221) (lf 108863999754276) (lf 3326221) (lf 3326221))) (node (node (lf 53330676293649) (lf 94568469331996) (lf 53330676293649) (lf 53330676293649)) (node (lf 99135754527523827993837576) (lf 112163071557696) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 131407143526599) (lf 8560145008904202862600) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162439) (lf 999906881764573252) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740205152083120300036) (lf 116557292929035) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 7449600047) (lf 918839882200645672) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 8855401042256591503444) (lf 14295916739) (lf 14295916739)) (node (lf 131957436235982) (lf 855765297221894164) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1812127763) (lf 12214255627) (lf 1812127763) (lf 1812127763)) (node (lf 4094124061) (lf 7896071249239915102252) (lf 4094124061) (lf 4094124061)) (node (lf 123709622509769) (lf 101166210785318) (lf 123709622509769) (lf 123709622509769)) (node (lf 1153058410315186360) (lf 8191210137324945391642) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 85772310036618) (lf 1026943869671735392) (lf 85772310036618) (lf 85772310036618)) (node (lf 125908377247941) (lf 9150593966940080570422) (lf 125908377247941) (lf 125908377247941)) (node (lf 140752589668568) (lf 909801896485847048) (lf 140752589668568) (lf 140752589668568)) (node (lf 3162395) (lf 828759099599880230) (lf 3162395) (lf 3162395))) (node (node (lf 1017911383730471075) (lf 10469457948) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 99739700883462732043010058) (lf 8855464081656258527296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454243881) (lf 8560289124092278980616) (lf 62129454243881) (lf 62129454243881)) (node (lf 3375445) (lf 8191327250706466537534) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 155659) (lf 3408225) (lf 155659) (lf 155659)) (node (lf 1035927981061849222) (lf 918820091930968092) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062970472097464516) (lf 116561655005256) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 136904835915977) (lf 8781343810401557757964) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 95118293049477) (lf 10470088732) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466419) (lf 1080976068271767592) (lf 1466419) (lf 1466419)) (node (lf 990910679573102740) (lf 8855446079352376918102) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1007735) (lf 8191048005539336503318) (lf 1007735) (lf 1007735))) (node (node (lf 14295408787) (lf 918844284206678088) (lf 14295408787) (lf 14295408787)) (node (lf 1441187618913386528) (lf 8486511174787770613804) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1810525) (lf 8559919828922833928200) (lf 1810525) (lf 1810525)) (node (lf 17248952513) (lf 108863999754272) (lf 17248952513) (lf 17248952513))) (node (node (lf 121506572181645) (lf 15436177510) (lf 121506572181645) (lf 121506572181645)) (node (lf 118210990497987) (lf 1035940071326974010) (lf 118210990497987) (lf 118210990497987)) (node (lf 107598678076773038304280644) (lf 7969741112153366380552) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309863) (lf 8560181054193896308774) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3482023) (lf 1597579) (lf 1597579)) (node (lf 11611234467) (lf 8486511165991677591580) (lf 11611234467) (lf 11611234467)) (node (lf 7449862223) (lf 126457259802696) (lf 7449862223) (lf 7449862223)) (node (lf 130857723052202) (lf 7010555458514021908492) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1302673) (lf 126453166161960) (lf 1302673) (lf 1302673)) (node (lf 34638307581975) (lf 1026943867054456872) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415303) (lf 125359358771296) (lf 135804250415303) (lf 135804250415303)) (node (lf 991349) (lf 1071957876451164182) (lf 991349) (lf 991349))) (node (node (lf 14429708439) (lf 1035940073541779532) (lf 14429708439) (lf 14429708439)) (node (lf 15235326147) (lf 8486367065097252634678) (lf 15235326147) (lf 15235326147)) (node (lf 14832738461) (lf 675614713312362504) (lf 14832738461) (lf 14832738461)) (node (lf 3514795) (lf 792724797103849508) (lf 3514795) (lf 3514795))) (node (node (lf 6375858207) (lf 1116978477548240924) (lf 6375858207) (lf 6375858207)) (node (lf 7047028807) (lf 7896107289032050409536) (lf 7047028807) (lf 7047028807)) (node (lf 57731273252903) (lf 855785093397463048) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440955) (lf 8560181059691454447664) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (node (lf 1062946280693907596) (lf 1116987273641295912) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7583899665) (lf 8486511192379956658252) (lf 7583899665) (lf 7583899665)) (node (lf 16175177901) (lf 8191029990041315360788) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288604689) (lf 11543863340) (lf 3288604689) (lf 3288604689)) (node (lf 136902151184567) (lf 7084369473998944649260) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769431) (lf 891787500862357512) (lf 66526963769431) (lf 66526963769431)) (node (lf 1117028512710705334) (lf 101165404815386) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 118759605059732) (lf 1026938371845161046) (lf 118759605059732) (lf 118759605059732)) (node (lf 112713432342723) (lf 8265096208204882935862) (lf 112713432342723) (lf 112713432342723)) (node (lf 122609909481630) (lf 7010456377123196321800) (lf 122609909481630) (lf 122609909481630)) (node (lf 3260687) (lf 882809985133166628) (lf 3260687) (lf 3260687))) (node (node (lf 10625756967207516209168) (lf 7822239228152575868956) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 128107668906183) (lf 8855392024062220468288) (lf 128107668906183) (lf 128107668906183)) (node (lf 9076870068535266394310) (lf 7969876220142187741192) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457353) (lf 1044943977549987910) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1138699) (lf 136348502523915) (lf 1138699) (lf 1138699)) (node (lf 62125695672361) (lf 1026926274868150312) (lf 62125695672361) (lf 62125695672361)) (node (lf 1744981) (lf 14227816532) (lf 1744981) (lf 1744981)) (node (lf 7584194609) (lf 7305676346494193844244) (lf 7584194609) (lf 7584194609))) (node (node (lf 12013707411) (lf 126452897726522) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 105564659515436) (lf 1564735) (lf 1564735)) (node (lf 14564384969) (lf 999895882554654768) (lf 14564384969) (lf 14564384969)) (node (lf 1007707) (lf 7453376403172240179226) (lf 1007707) (lf 1007707))) (node (node (lf 18143888236557) (lf 15033491552) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412670172896167502018) (lf 8855473083357955145782) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6913024035) (lf 747672307484622856) (lf 6913024035) (lf 6913024035)) (node (lf 3326235) (lf 8560081975002093977638) (lf 3326235) (lf 3326235))) (node (node (lf 88255274378863047984037892) (lf 7896071240443822080028) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 927853687049044106) (lf 9150666030031676768320) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 66528037642341) (lf 828743704692031500) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490133) (lf 7969885260326791331908) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 9518817198302440800260) (lf 3375461) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 26940786663433) (lf 112160655638556) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854107422429315212) (lf 117661166649416) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905372803273) (lf 855760899175350284) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 6346382602072256233604) (lf 100064886702120) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466531) (lf 1008922871206674472) (lf 1466531) (lf 1466531)) (node (lf 48934106488855) (lf 125358687682646) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007715) (lf 891795194289324054) (lf 1007715) (lf 1007715))) (node (node (lf 1220741) (lf 1008916276754251848) (lf 1220741) (lf 1220741)) (node (lf 140750441922744) (lf 8855464070661142249516) (lf 140750441922744) (lf 140750441922744)) (node (lf 6241869853) (lf 666607513789169672) (lf 6241869853) (lf 6241869853)) (node (lf 3187075) (lf 130854232637472) (lf 3187075) (lf 3187075))) (node (node (lf 990878240020267148) (lf 16107044875) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127008023044291) (lf 14362001466) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076773038304034852) (lf 7305676339897124077576) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3391789) (lf 7010555475006696325162) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7158066364012550996100) (lf 3506547) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 8855464061865049227292) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 7896161338824648720460) (lf 14966972615) (lf 14966972615)) (node (lf 7584194661) (lf 972878683977744396) (lf 7584194661) (lf 7584194661))) (node (node (lf 1302663) (lf 136348770959400) (lf 1302663) (lf 1302663)) (node (lf 11437512780695877238806) (lf 15033172008) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122609976533143) (lf 131956428636256) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147495) (lf 8560145016600784257046) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659209) (lf 13691347020) (lf 10134659209) (lf 10134659209)) (node (lf 14161633475) (lf 8412616117599299239990) (lf 14161633475) (lf 14161633475)) (node (lf 53332690034767) (lf 828744803935240200) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227913) (lf 1044926379994693668) (lf 3227913) (lf 3227913))) (node (node (lf 12819095703) (lf 7084324429206577840156) (lf 12819095703) (lf 12819095703)) (node (lf 5973286981) (lf 9150485886046581620800) (lf 5973286981) (lf 5973286981)) (node (lf 108203214755541699262988326) (lf 972878683709308936) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375425) (lf 909831590682116158) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221666949) (lf 3506557) (lf 13221666949) (lf 13221666949)) (node (lf 3288719399) (lf 12214255656) (lf 3288719399) (lf 3288719399)) (node (lf 12396716473472877395984) (lf 9150611993433217990732) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 1957999) (lf 7010456383720266088468) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 954863185889493046) (lf 11879456909) (lf 11879456909)) (node (lf 2039993) (lf 918828887084318764) (lf 2039993) (lf 2039993)) (node (lf 66526426865737) (lf 76974068629516) (lf 66526426865737) (lf 66526426865737)) (node (lf 1693419988264583256) (lf 828755800259641370) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1269787) (lf 14362402902) (lf 1269787) (lf 1269787)) (node (lf 125907840311491) (lf 116560447045686) (lf 125907840311491) (lf 125907840311491)) (node (lf 6510338081) (lf 8191047997842755108872) (lf 6510338081) (lf 6510338081)) (node (lf 3227925) (lf 891820483057057828) (lf 3227925) (lf 3227925))) (node (node (lf 2886000675) (lf 8486322014807327686684) (lf 2886000675) (lf 2886000675)) (node (lf 119310502109321) (lf 117660629778496) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870068535266164902) (lf 7453376393276635529224) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342667) (lf 1071975470918910040) (lf 3342667) (lf 3342667)))) (node (node (node (lf 614411) (lf 85770967138332) (lf 614411) (lf 614411)) (node (lf 91880723694654925561987088) (lf 918844280247222312) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 102762974708232082422267924) (lf 123159530176596) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192107185) (lf 972878684514615316) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14161207443) (lf 1138746) (lf 14161207443) (lf 14161207443)) (node (lf 35738356211759) (lf 9150485875051465343020) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101272277) (lf 5534653800828964536328) (lf 15101272277) (lf 15101272277)) (node (lf 893021) (lf 91262015537184) (lf 893021) (lf 893021))) (node (node (lf 33537051025429) (lf 1035953267949748324) (lf 33537051025429) (lf 33537051025429)) (node (lf 8412670172895966150788) (lf 900825483422728250) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789603) (lf 891787497707962376) (lf 15369789603) (lf 15369789603)) (node (lf 3522845) (lf 909828290939273254) (lf 3522845) (lf 3522845))) (node (node (lf 30239724216359) (lf 8486367050803601473564) (lf 30239724216359) (lf 30239724216359)) (node (lf 42336231399437) (lf 918844281186779208) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500738601) (lf 8191029985643268849676) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490135) (lf 8191327255104513048646) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335429) (lf 3506533) (lf 1335429) (lf 1335429)) (node (lf 57727649128485) (lf 116558702215196) (lf 57727649128485) (lf 57727649128485)) (node (lf 647239) (lf 13422510152) (lf 647239) (lf 647239)) (node (lf 1117024664621465800) (lf 882782497342259212) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 7527046286980775231620) (lf 109960491499560) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416606357) (lf 1117009263874179112) (lf 12416606357) (lf 12416606357)) (node (lf 65426780905495) (lf 15033172058) (lf 65426780905495) (lf 65426780905495)) (node (lf 111830139851395718072385586) (lf 7305658333195195957270) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 117108525670533) (lf 13422878792) (lf 117108525670533) (lf 117108525670533)) (node (lf 4765294659) (lf 9150666019036560490540) (lf 4765294659) (lf 4765294659)) (node (lf 6241820749) (lf 7010429355525432049672) (lf 6241820749) (lf 6241820749)) (node (lf 3252619) (lf 1044939574134423584) (lf 3252619) (lf 3252619))) (node (node (lf 2214846487) (lf 16644137080) (lf 2214846487) (lf 2214846487)) (node (lf 8486466157489772093574) (lf 1035953265466703930) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 129757943210210) (lf 7010555456314998652936) (lf 129757943210210) (lf 129757943210210)) (node (lf 3244337) (lf 891813893100847152) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 131951865233436) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510207049) (lf 8855392030659290234956) (lf 6510207049) (lf 6510207049)) (node (lf 7315693613) (lf 7453376395475658784780) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187857) (lf 819749699509993516) (lf 1187857) (lf 1187857)) (node (lf 135802505322647) (lf 15301640232) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076770979996205891734) (lf 126459138850916) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798647) (lf 8560181045397803286550) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563860617) (lf 1026937272333533268) (lf 14563860617) (lf 14563860617)) (node (lf 46734143692867) (lf 7822338321638029361206) (lf 46734143692867) (lf 46734143692867)) (node (lf 12913148743045081579550) (lf 7453160220494521352200) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3178765) (lf 891809487940616228) (lf 3178765) (lf 3178765))) (node (node (lf 35736342749213) (lf 7895981168451274506268) (lf 35736342749213) (lf 35736342749213)) (node (lf 57729259970569) (lf 8265060184905422045248) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407277777095) (lf 7305766411889671651336) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522881) (lf 1071961177267748926) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1630343) (lf 9060024331) (lf 1630343) (lf 1630343)) (node (lf 4228243499) (lf 117653516009512) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 131955086458956) (lf 6107603027) (lf 6107603027)) (node (lf 13503521126143398363182) (lf 747678904554356756) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1543675923) (lf 1008906381418037302) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558541550665754) (lf 11543199788) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709622509781) (lf 855760903269236748) (lf 123709622509781) (lf 123709622509781)) (node (lf 141303956185305) (lf 882806692369694746) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 85232590957989897410068490) (lf 1106010) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 112713432342661) (lf 117659958689846) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345490649) (lf 101164196823048) (lf 141302345490649) (lf 141302345490649)) (node (lf 3227927) (lf 999907975236206628) (lf 3227927) (lf 3227927))) (node (node (lf 12013854883) (lf 900805692213379100) (lf 12013854883) (lf 12013854883)) (node (lf 8560262138234951729288) (lf 8855446067257749012544) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66527500755045) (lf 8191264170624869285896) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211601) (lf 7969885257028256448574) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1663115) (lf 963856091224653852) (lf 1663115) (lf 1663115)) (node (lf 106114751766673) (lf 1035937872303685672) (lf 106114751766673) (lf 106114751766673)) (node (lf 117112149942421) (lf 8855473099850629562452) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507057856689) (lf 7453376399873705295892) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 46731190509573) (lf 963875882702389312) (lf 46731190509573) (lf 46731190509573)) (node (lf 12886466718) (lf 8412634126500250615852) (lf 12886466718) (lf 12886466718)) (node (lf 15101272265) (lf 6124949611188743929864) (lf 15101272265) (lf 15101272265)) (node (lf 2105581) (lf 792724797103849504) (lf 2105581) (lf 2105581))) (node (node (lf 33537319477261) (lf 1117018061242564708) (lf 33537319477261) (lf 33537319477261)) (node (lf 47834058006599) (lf 1116998268757737530) (lf 47834058006599) (lf 47834058006599)) (node (lf 1859779) (lf 1044909887320260616) (lf 1859779) (lf 1859779)) (node (lf 3277089) (lf 1071957877524906022) (lf 3277089) (lf 3277089))) (node (node (lf 56628540137507) (lf 7896107269240841109532) (lf 56628540137507) (lf 56628540137507)) (node (lf 7315496973) (lf 9150503904843137646664) (lf 7315496973) (lf 7315496973)) (node (lf 62129453998121) (lf 6272586616372495335436) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359067) (lf 8191327257303536304202) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155653) (lf 3277151) (lf 155653) (lf 155653)) (node (lf 126455045701766) (lf 109961632350236) (lf 126455045701766) (lf 126455045701766)) (node (lf 112713566560397) (lf 8412670170690432434248) (lf 112713566560397) (lf 112713566560397)) (node (lf 128108608659657) (lf 7453178237092054122508) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 81000834017446539126980612) (lf 1026906486007955484) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131954281685164) (lf 963882476215304232) (lf 131954281685164) (lf 131954281685164)) (node (lf 990910679573217428) (lf 14362034262) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1153054011731837104) (lf 828747003898052630) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14295408787) (lf 12886007872) (lf 14295408787) (lf 14295408787)) (node (lf 35738221944865) (lf 116559775957036) (lf 35738221944865) (lf 35738221944865)) (node (lf 104576584825608357357961290) (lf 7305541231908302716936) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249018081) (lf 891809487940616224) (lf 17249018081) (lf 17249018081))) (node (node (lf 86322065875085) (lf 1117019160754192486) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736546106405347394) (lf 13422362682) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 59930162520133) (lf 7231871349203642138632) (lf 59930162520133) (lf 59930162520133)) (node (lf 3162407) (lf 8560172046994641551398) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597575) (lf 3309935) (lf 1597575) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 1026906483659063324) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 9150611991234194735176) (lf 7449731147) (lf 7449731147)) (node (lf 15235375275) (lf 8191102043237306908684) (lf 15235375275) (lf 15235375275))) (node (node (lf 9961593105864873607178) (lf 125353386082344) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 1499191) (lf 14362001448) (lf 1499191) (lf 1499191)) (node (lf 122610110881991) (lf 16643981402) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859763) (lf 891813891356016662) (lf 1859763) (lf 1859763))) (node (node (lf 1252047977422446610) (lf 1008918475777507404) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 13356277955) (lf 12214288438) (lf 13356277955) (lf 13356277955)) (node (lf 15101304989) (lf 8559955857719852957704) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 1044943972181000224) (lf 3350935) (lf 3350935))) (node (node (lf 6375596059) (lf 85767947091996) (lf 6375596059) (lf 6375596059)) (node (lf 57729259987013) (lf 16107044922) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273482311) (lf 8191147077034557440008) (lf 57731273482311) (lf 57731273482311)) (node (lf 3522871) (lf 7969849220534656024624) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577741) (lf 1026915279751708712) (lf 130304007577741) (lf 130304007577741)) (node (lf 7584096333) (lf 1026932871938129996) (lf 7584096333) (lf 7584096333)) (node (lf 1941677) (lf 8781650055176219508748) (lf 1941677) (lf 1941677))) (node (node (lf 2214731785) (lf 1080958477629521964) (lf 2214731785) (lf 2214731785)) (node (lf 1515703) (lf 16107044904) (lf 1515703) (lf 1515703)) (node (lf 48934106603593) (lf 136354877866086) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577781975) (lf 855768595756744730) (lf 16577781975) (lf 16577781975))) (node (node (lf 14564139145) (lf 14227767307) (lf 14564139145) (lf 14564139145)) (node (lf 97926090784102505085681668) (lf 112162400469046) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123160269340830) (lf 6125012661583527231496) (lf 123160269340830) (lf 123160269340830)) (node (lf 3162383) (lf 122058139484196) (lf 3162383) (lf 3162383))) (node (node (lf 10625612834976808796176) (lf 819740897981153308) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 119310502125765) (lf 7896161332227578953792) (lf 119310502125765) (lf 119310502125765)) (node (lf 127008828350631) (lf 8781505937789120135176) (lf 127008828350631) (lf 127008828350631)) (node (lf 3211591) (lf 1044942878038360132) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1188989886728896521) (lf 117656804573195) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1450033) (lf 954868679756480552) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 9150548947436481200212) (lf 14295916691) (lf 14295916691)) (node (lf 1974385) (lf 891794094777729044) (lf 1974385) (lf 1974385))) (node (node (lf 5570224147) (lf 12214951990) (lf 5570224147) (lf 5570224147)) (node (lf 4362575917) (lf 864785692495446060) (lf 4362575917) (lf 4362575917)) (node (lf 136904298930391) (lf 101166210834470) (lf 136904298930391) (lf 136904298930391)) (node (lf 1153058410315055288) (lf 8560145018799807512602) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 86871821664394) (lf 1035951068658057312) (lf 86871821664394) (lf 86871821664394)) (node (lf 117111747289221) (lf 123157516910646) (lf 117111747289221) (lf 117111747289221)) (node (lf 140752589652184) (lf 972852292208558088) (lf 140752589652184) (lf 140752589652184)) (node (lf 3195163) (lf 7305703377987562766374) (lf 3195163) (lf 3195163))) (node (node (lf 55528088969251) (lf 7379562406379015110684) (lf 55528088969251) (lf 55528088969251)) (node (lf 12175202411205714526218) (lf 125357211287616) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 66527500755017) (lf 8781650052977196253192) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391829) (lf 8560262132181328658494) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548875) (lf 3440993) (lf 548875) (lf 548875)) (node (lf 26940786663461) (lf 8265060165114212745244) (lf 26940786663461) (lf 26940786663461)) (node (lf 990904631520952460) (lf 8265105225299742343240) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 136905372803301) (lf 76968230125580) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 112710479093893) (lf 10469212171) (lf 112710479093893) (lf 112710479093893)) (node (lf 3959873587) (lf 1117004865827602472) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 9150593984532266614870) (lf 1761367) (lf 1761367)) (node (lf 974947) (lf 747680004065984534) (lf 974947) (lf 974947))) (node (node (lf 10537312389) (lf 918844284475113544) (lf 10537312389) (lf 10537312389)) (node (lf 106115691389105) (lf 8855446056262632734764) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510321755) (lf 8781280757807751200776) (lf 6510321755) (lf 6510321755)) (node (lf 17248821441) (lf 118759604551712) (lf 17248821441) (lf 17248821441))) (node (node (lf 86321998758028) (lf 1117024658043895920) (lf 86321998758028) (lf 86321998758028)) (node (lf 127007083520195) (lf 13690830906) (lf 127007083520195) (lf 127007083520195)) (node (lf 107598678076773038304280612) (lf 8191102041038283653128) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522857) (lf 8560262118987189125158) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1335443) (lf 3359091) (lf 1335443) (lf 1335443)) (node (lf 94569476931722) (lf 9150593952646429409308) (lf 94569476931722) (lf 94569476931722)) (node (lf 13893198023) (lf 9150666034429723279432) (lf 13893198023) (lf 13893198023)) (node (lf 129757540335786) (lf 855785093665898508) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1695889) (lf 131950455947304) (lf 1695889) (lf 1695889)) (node (lf 65424633159703) (lf 1035951066443415592) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441649815) (lf 8855473106447699329120) (lf 119311441649815) (lf 119311441649815)) (node (lf 958565) (lf 7305766419586253045782) (lf 958565) (lf 958565))) (node (node (lf 14429905047) (lf 1080976069815566412) (lf 14429905047) (lf 14429905047)) (node (lf 13624729795) (lf 105565330604086) (lf 13624729795) (lf 13624729795)) (node (lf 1008927826794610844) (lf 6124994647185017716744) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3547567) (lf 101166210138148) (lf 3547567) (lf 3547567))) (node (node (lf 10671579287) (lf 10469310492) (lf 10671579287) (lf 10671579287)) (node (lf 4899528713) (lf 8265042170506912530496) (lf 4899528713) (lf 4899528713)) (node (lf 61029808136231) (lf 882806691161735176) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506491) (lf 8560262124484747264048) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (node (lf 129753983303820) (lf 11543085096) (lf 129753983303820) (lf 129753983303820)) (node (lf 12396644405983100600336) (lf 9150593979034708475980) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 15906676941) (lf 693635708891643924) (lf 15906676941) (lf 15906676941))) (node (node (lf 270353) (lf 100064886734902) (lf 270353) (lf 270353)) (node (lf 16711622839) (lf 9150404810258172526636) (lf 16711622839) (lf 16711622839)) (node (lf 66526426882121) (lf 891787501265010696) (lf 66526426882121) (lf 66526426882121)) (node (lf 2039929) (lf 828753601236353050) (lf 2039929) (lf 2039929))) (node (node (lf 972878684649324680) (lf 1035945571099918422) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 117111478853827) (lf 8412670160794827784246) (lf 117111478853827) (lf 117111478853827)) (node (lf 1843297) (lf 7231817306008113594376) (lf 1843297) (lf 1843297)) (node (lf 3293455) (lf 891817184522125348) (lf 3293455) (lf 3293455))) (node (node (lf 1335331) (lf 819740900128636956) (lf 1335331) (lf 1335331)) (node (lf 119310502125705) (lf 9150539929242110165056) (lf 119310502125705) (lf 119310502125705)) (node (lf 9076870068535266394278) (lf 8191237149027105013768) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162443) (lf 999910180299456586) (lf 3162443) (lf 3162443)))) (node (node (node (lf 106507) (lf 1105931) (lf 106507) (lf 106507)) (node (lf 62126769446957) (lf 1035933474257109032) (lf 62126769446957) (lf 62126769446957)) (node (lf 48933972254741) (lf 8412724220483030745172) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584161841) (lf 7305703368091958116372) (lf 7584161841) (lf 7584161841))) (node (node (lf 14161191059) (lf 131950455947322) (lf 14161191059) (lf 14161191059)) (node (lf 35738356244535) (lf 8265042159511796252716) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711885015) (lf 104465953628222) (lf 16711885015) (lf 16711885015)) (node (lf 1007675) (lf 8191246166121964421146) (lf 1007675) (lf 1007675))) (node (node (lf 33537319477275) (lf 15033171979) (lf 33537319477275) (lf 33537319477275)) (node (lf 7822338331541218279556) (lf 126456051843126) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504023779) (lf 792708304429416456) (lf 15504023779) (lf 15504023779)) (node (lf 3375389) (lf 855785095410728998) (lf 3375389) (lf 3375389))) (node (node (lf 10773348921001831055364) (lf 864776896402423836) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1679437) (lf 131954281152576) (lf 1679437) (lf 1679437)) (node (lf 62129454227529) (lf 7010429357724455305228) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359063) (lf 8191246189211708604484) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1106053) (lf 3391845) (lf 1106053) (lf 1106053)) (node (lf 57727649128487) (lf 954848888949997596) (lf 57727649128487) (lf 57727649128487)) (node (lf 1062970472097415308) (lf 1026930672914874440) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1117024664621465828) (lf 891789696731185164) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 7526974222789667537028) (lf 9060171816) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466515) (lf 1026937269984591912) (lf 1466515) (lf 1466515)) (node (lf 47834326425623) (lf 126458199326806) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007699) (lf 891795194289356822) (lf 1007699) (lf 1007699))) (node (node (lf 14295408773) (lf 1026930675263766600) (lf 14295408773) (lf 14295408773)) (node (lf 140750441922736) (lf 9150611975841031946284) (lf 140750441922736) (lf 140750441922736)) (node (lf 6510321749) (lf 6124985639985762959368) (lf 6510321749) (lf 6510321749)) (node (lf 3195139) (lf 891817184522125344) (lf 3195139) (lf 3195139))) (node (node (lf 120956816359564) (lf 16107266160) (lf 120956816359564) (lf 120956816359564)) (node (lf 7896134315035445444742) (lf 737338) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108474425541) (lf 7453250292487068925960) (lf 128108474425541) (lf 128108474425541)) (node (lf 3457325) (lf 972878685991010346) (lf 3457325) (lf 3457325)))) (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 59926672416811) (lf 125354795368476) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040714439) (lf 8265096220299510841420) (lf 16040714439) (lf 16040714439)) (node (lf 7584194637) (lf 8560145011103226118156) (lf 7584194637) (lf 7584194637))) (node (node (lf 1695879) (lf 1105960) (lf 1695879) (lf 1695879)) (node (lf 105015777091763) (lf 1035953265466703912) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076798002144061571270) (lf 136354475212896) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147479) (lf 7305793441184017317910) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416376981) (lf 963886877550231636) (lf 12416376981) (lf 12416376981)) (node (lf 15235375299) (lf 8855337975369133785142) (lf 15235375299) (lf 15235375299)) (node (lf 53332690034719) (lf 7010438362724686807048) (lf 53332690034719) (lf 53332690034719)) (node (lf 3260681) (lf 855777391849848868) (lf 3260681) (lf 3260681))) (node (node (lf 14966579351) (lf 7379472334386467536924) (lf 14966579351) (lf 14966579351)) (node (lf 7047028805) (lf 109964048269376) (lf 7047028805) (lf 7047028805)) (node (lf 131407277777123) (lf 999900281473581064) (lf 131407277777123) (lf 131407277777123)) (node (lf 3408193) (lf 972881985465417790) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122439) (lf 3539325) (lf 1122439) (lf 1122439)) (node (lf 4228259887) (lf 109955995090984) (lf 4228259887) (lf 4228259887)) (node (lf 12396716473472743178256) (lf 125358016593996) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 62129856897071) (lf 7305604288900155785236) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11879456905) (lf 963870384875814966) (lf 11879456905) (lf 11879456905)) (node (lf 16711688377) (lf 954857684640153644) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769417) (lf 747674512212148236) (lf 66526963769417) (lf 66526963769417)) (node (lf 1693419988130267224) (lf 7010555466210603302938) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 50031738724379) (lf 14362001419) (lf 50031738724379) (lf 50031738724379)) (node (lf 125908377182403) (lf 8265105215404137693238) (lf 125908377182403) (lf 125908377182403)) (node (lf 6510288929) (lf 74769206870024) (lf 6510288929) (lf 6510288929)) (node (lf 3277077) (lf 1044942872669356068) (lf 3277077) (lf 3277077))) (node (node (lf 3422871587) (lf 8855256896282189807644) (lf 3422871587) (lf 3422871587)) (node (lf 128106595131529) (lf 1008911876090445888) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870067985174806694) (lf 7969885227341442498568) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391821) (lf 1044957171689521246) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1155211) (lf 864776899690758172) (lf 1155211) (lf 1155211)) (node (lf 91882494582086001678942224) (lf 954873077803057192) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 102762974726246480931749908) (lf 8486529211176512684116) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303419363561) (lf 7305766418486741418004) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12013756563) (lf 954868683179196480) (lf 12013756563) (lf 12013756563)) (node (lf 35738356211743) (lf 109962706092076) (lf 35738356211743) (lf 35738356211743)) (node (lf 14564368585) (lf 5682227753418909384712) (lf 14564368585) (lf 14564368585)) (node (lf 892989) (lf 96760244764704) (lf 892989) (lf 892989))) (node (node (lf 18143888187405) (lf 1080989263955099748) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412670172896167501956) (lf 918839882200645690) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1892579) (lf 909801896485879816) (lf 1892579) (lf 1892579)) (node (lf 3178785) (lf 972878685722574886) (lf 3178785) (lf 3178785))) (node (node (lf 56628003282983) (lf 9150449837458353291292) (lf 56628003282983) (lf 56628003282983)) (node (lf 6241755205) (lf 8265060189303468556360) (lf 6241755205) (lf 6241755205)) (node (lf 57731139051561) (lf 693631310576697356) (lf 57731139051561) (lf 57731139051561)) (node (lf 3178841) (lf 8560262136579375169606) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1597573) (lf 3539301) (lf 1597573) (lf 1597573)) (node (lf 57727112224777) (lf 8265105201110486532124) (lf 57727112224777) (lf 57727112224777)) (node (lf 778319) (lf 9150593976835685220424) (lf 778319) (lf 778319)) (node (lf 1117024664621449416) (lf 891789696731217932) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 385035) (lf 112159246352424) (lf 385035) (lf 385035)) (node (lf 1507506) (lf 14227767336) (lf 1507506) (lf 1507506)) (node (lf 103367511432038939215151174) (lf 15301640282) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023651) (lf 828759098526138390) (lf 2023651) (lf 2023651))) (node (node (lf 14295474325) (lf 13422362635) (lf 14295474325) (lf 14295474325)) (node (lf 5033730115) (lf 131952938975276) (lf 5033730115) (lf 5033730115)) (node (lf 6241820701) (lf 7231790284410349322248) (lf 6241820701) (lf 6241820701)) (node (lf 3260675) (lf 891820483057057824) (lf 3260675) (lf 3260675))) (node (node (lf 4228128799) (lf 774704900767809564) (lf 4228128799) (lf 4228128799)) (node (lf 8486466157489704943750) (lf 1080989262411497530) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 127558718603460) (lf 7231916385199915925512) (lf 127558718603460) (lf 127558718603460)) (node (lf 3309873) (lf 972878686393663536) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1409392645) (lf 1409392645)) (node (lf 90673421238059478307651620) (lf 136349911810076) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7583948873) (lf 116561923440716) (lf 7583948873) (lf 7583948873)) (node (lf 7315497005) (lf 8191246158425383026700) (lf 7315497005) (lf 7315497005))) (node (node (lf 1140957193) (lf 900814492534374444) (lf 1140957193) (lf 1140957193)) (node (lf 7010591510958326464662) (lf 1080990361923141672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 9150666049822886068324) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986667575) (lf 8560262110191096102934) (lf 7986667575) (lf 7986667575))) (node (node (lf 14564139159) (lf 1035944471588290644) (lf 14564139159) (lf 14564139159)) (node (lf 46734412161093) (lf 7896125297933001785398) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025162959) (lf 7969669054559328321544) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195149) (lf 972874282441244708) (lf 3195149) (lf 3195149))) (node (node (lf 53330676293663) (lf 8412490002516081475612) (lf 53330676293663) (lf 53330676293663)) (node (lf 7047159881) (lf 8486421113790339317824) (lf 7047159881) (lf 7047159881)) (node (lf 131407277777063) (lf 7453340364479616499720) (lf 131407277777063) (lf 131407277777063)) (node (lf 3547567) (lf 891820490707484740) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 100064618266635) (lf 1122313) (lf 1122313)) (node (lf 7449468971) (lf 125351036928040) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 136353133035596) (lf 6107619411) (lf 6107619411)) (node (lf 16175194343) (lf 101165002129428) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812111379) (lf 1026920779927552054) (lf 1812111379) (lf 1812111379)) (node (lf 94905178115550791936065562) (lf 7379562415175108132908) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 119311441764553) (lf 999876090942701580) (lf 119311441764553) (lf 119311441764553)) (node (lf 141303956185273) (lf 891813891624452122) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 711654513434574986) (lf 737291) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125908377215173) (lf 12214550582) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709958095064) (lf 855758700152094728) (lf 123709958095064) (lf 123709958095064)) (node (lf 3277079) (lf 1044943972181000228) (lf 3277079) (lf 3277079))) (node (node (lf 15235080355) (lf 954848888547131420) (lf 15235080355) (lf 15235080355)) (node (lf 1044953874296258696) (lf 9150593972437638709312) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 57731273498697) (lf 8560199052099731406856) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244369) (lf 8191246185913173721150) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1155085) (lf 85770967400476) (lf 1155085) (lf 1155085)) (node (lf 132504104607917) (lf 1080973869248479272) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510599237829) (lf 126458065109076) (lf 121510599237829) (lf 121510599237829)) (node (lf 141303419314353) (lf 7969885233938512265236) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1243008891726479364) (lf 105562445135936) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 105565935550622) (lf 8855355984270085161004) (lf 105565935550622) (lf 105565935550622)) (node (lf 16711950553) (lf 6493884492663606050824) (lf 16711950553) (lf 16711950553)) (node (lf 2105565) (lf 101166210138144) (lf 2105565) (lf 2105565))) (node (node (lf 51129505521677) (lf 15301640203) (lf 51129505521677) (lf 51129505521677)) (node (lf 56630151028807) (lf 12885426234) (lf 56630151028807) (lf 56630151028807)) (node (lf 1859747) (lf 6272640657369000624136) (lf 1859747) (lf 1859747)) (node (lf 3326241) (lf 7305766428382346068006) (lf 3326241) (lf 3326241))) (node (node (lf 10846928735012546469922) (lf 900805693421453340) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 59928551661581) (lf 112163608428616) (lf 59928551661581) (lf 59928551661581)) (node (lf 66527500509225) (lf 828747003226963980) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391835) (lf 8560289168072744091736) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 286725) (lf 286725)) (node (lf 1035927981061849222) (lf 7822338307344378200092) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793800333) (lf 8855392028460266979400) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905372803303) (lf 7969687071156861091852) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 86321394720901) (lf 1116978478555529244) (lf 86321394720901) (lf 86321394720901)) (node (lf 131953275011216) (lf 1008918473160097832) (lf 131953275011216) (lf 131953275011216)) (node (lf 972894631594852500) (lf 8412724221582542372950) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1153054011731804336) (lf 7010456384819777716246) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10537312403) (lf 12885426187) (lf 10537312403) (lf 10537312403)) (node (lf 1441187619047702576) (lf 117659287601196) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 104576584825608357357961242) (lf 7453115184498247565320) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018049) (lf 999895880608120864) (lf 17249018049) (lf 17249018049))) (node (node (lf 121506572230805) (lf 15436144742) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027736550504854519879) (lf 954875276826345530) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 59930430971973) (lf 7305658325498614562824) (lf 59930430971973) (lf 59930430971973)) (node (lf 3211559) (lf 7969885243834116915238) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204363) (lf 3408241) (lf 1204363) (lf 1204363)) (node (lf 10994466657705893576714) (lf 10469720092) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989319) (lf 125357748158536) (lf 6375989319) (lf 6375989319)) (node (lf 130857723248842) (lf 8560036924712169029644) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1187979) (lf 125353654517800) (lf 1187979) (lf 1187979)) (node (lf 34638307680279) (lf 123151745499176) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804653084887) (lf 8486529217773582450784) (lf 135804653084887) (lf 135804653084887)) (node (lf 1728691) (lf 909828289865531414) (lf 1728691) (lf 1728691))) (node (node (lf 1252047979033116695) (lf 1008918476045942860) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 13624713411) (lf 7379562420672666271798) (lf 13624713411) (lf 13624713411)) (node (lf 14832804045) (lf 8781316786604770230280) (lf 14832804045) (lf 14832804045)) (node (lf 3449251) (lf 999917870841004064) (lf 3449251) (lf 3449251))) (node (node (lf 4228112407) (lf 1008892084880736284) (lf 4228112407) (lf 4228112407)) (node (lf 40136939708425) (lf 16643981370) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029942616135) (lf 8560081958509419560968) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359035) (lf 8191210149419573297200) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (node (lf 96768634470540) (lf 1035922479140667432) (lf 96768634470540) (lf 96768634470540)) (node (lf 7584096329) (lf 13690945612) (lf 7584096329) (lf 7584096329)) (node (lf 16175177957) (lf 7305586274501646270484) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473609) (lf 1116987274648551468) (lf 3288473609) (lf 3288473609)) (node (lf 16711622839) (lf 16643981352) (lf 16711622839) (lf 16711622839)) (node (lf 66526426882133) (lf 136355548954736) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781943) (lf 891797393312579610) (lf 16577781943) (lf 16577781943))) (node (node (lf 101165137297544) (lf 14228217940) (lf 101165137297544) (lf 101165137297544)) (node (lf 97926681079912863791333380) (lf 7896161326730020814902) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123160269275294) (lf 6272586614173472079880) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211535) (lf 127555697704996) (lf 3211535) (lf 3211535))) (node (node (lf 10625756950164884652048) (lf 7084369465202851627036) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 128106595147973) (lf 8265096213702441074752) (lf 128106595147973) (lf 128106595147973)) (node (lf 135805726941383) (lf 7305793433487435923464) (lf 135805726941383) (lf 135805726941383)) (node (lf 3227975) (lf 972886383511928902) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9731907717) (lf 123154362793995) (lf 9731907717) (lf 9731907717)) (node (lf 62126769446959) (lf 963875879145439272) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430134419) (lf 117661971955796) (lf 14430134419) (lf 14430134419)) (node (lf 7584211049) (lf 828753600833699860) (lf 7584211049) (lf 7584211049))) (node (node (lf 10134659219) (lf 117656804573242) (lf 10134659219) (lf 10134659219)) (node (lf 4362575901) (lf 8486367059599694495788) (lf 4362575901) (lf 4362575901)) (node (lf 15101272279) (lf 1044926381270302758) (lf 15101272279) (lf 15101272279)) (node (lf 1121531562716496056) (lf 7305793443383040573466) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1286173) (lf 1080987064931844192) (lf 1286173) (lf 1286173)) (node (lf 125907840311429) (lf 8855464076158700388406) (lf 125907840311429) (lf 125907840311429)) (node (lf 1859683) (lf 999873890375434248) (lf 1859683) (lf 1859683)) (node (lf 3244315) (lf 7969786164642314584102) (lf 3244315) (lf 3244315))) (node (node (lf 55528357437477) (lf 7527136358968959959068) (lf 55528357437477) (lf 55528357437477)) (node (lf 13893214411) (lf 8855473088855513284672) (lf 13893214411) (lf 13893214411)) (node (lf 66527500754985) (lf 666609713080860684) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424597) (lf 8560289153779092930622) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286739) (lf 3490145) (lf 286739) (lf 286739)) (node (lf 22542605918217) (lf 8412634117704157593628) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062962225558880396) (lf 8412679177889687191624) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132506789388489) (lf 747674506507845644) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112711552835717) (lf 10470121500) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691405347) (lf 13690830888) (lf 3691405347) (lf 3691405347)) (node (lf 52232775721031) (lf 123159664394326) (lf 52232775721031) (lf 52232775721031)) (node (lf 974931) (lf 792716001010778134) (lf 974931) (lf 974931))) (node (node (lf 1286293) (lf 954873081225707592) (lf 1286293) (lf 1286293)) (node (lf 141300197695665) (lf 9150593961442522431532) (lf 141300197695665) (lf 141300197695665)) (node (lf 6241869909) (lf 5534689829625983565832) (lf 6241869909) (lf 6241869909)) (node (lf 1157561459784024256) (lf 122058139484192) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 120956816408724) (lf 1117024658312331376) (lf 120956816408724) (lf 120956816408724)) (node (lf 118211393167559) (lf 1080980466318344250) (lf 118211393167559) (lf 118211393167559)) (node (lf 107598678058756990325784612) (lf 8560036922513145774088) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3162411) (lf 8560289140584953397286) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3391859) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 123155772080156) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 131954818023496) (lf 14966972619) (lf 14966972619)) (node (lf 130857051963562) (lf 882806691430170636) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1302667) (lf 131950724382760) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503578662) (lf 1080987063388209192) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122609976631495) (lf 126458870415456) (lf 122609976631495) (lf 122609976631495)) (node (lf 958549) (lf 7969849206241004863510) (lf 958549) (lf 958549))) (node (node (lf 118209782210711) (lf 1117004866834595916) (lf 118209782210711) (lf 118209782210711)) (node (lf 14161600707) (lf 7896107283534492270646) (lf 14161600707) (lf 14161600707)) (node (lf 1826911) (lf 6272568599774962565128) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 891803990382395428) (lf 3178761) (lf 3178761))) (node (node (lf 12819095707) (lf 6715389547731715719196) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964745) (lf 8412616123096857378880) (lf 48933166964745) (lf 48933166964745)) (node (lf 108203214782563847118798918) (lf 891813890416492552) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522875) (lf 882809992917844030) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000375941) (lf 3441021) (lf 10000375941) (lf 10000375941)) (node (lf 129754184654988) (lf 864791188308672552) (lf 129754184654988) (lf 129754184654988)) (node (lf 12396716463577138528272) (lf 123158993305676) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 15906676909) (lf 6125012668180596998164) (lf 15906676909) (lf 15906676909))) (node (node (lf 401425) (lf 864791193341919286) (lf 401425) (lf 401425)) (node (lf 1581241) (lf 100067101294636) (lf 1581241) (lf 1581241)) (node (lf 53332287332425) (lf 909801899371872264) (lf 53332287332425) (lf 53332287332425)) (node (lf 13872496543863466164312) (lf 7305658335394219212826) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 118759605059720) (lf 1080981567373705302) (lf 118759605059720) (lf 118759605059720)) (node (lf 125907571876035) (lf 8486457137089800208438) (lf 125907571876035) (lf 125907571876035)) (node (lf 6510338137) (lf 7305604282303086018568) (lf 6510338137) (lf 6510338137)) (node (lf 3326223) (lf 972881979022753828) (lf 3326223) (lf 3326223))) (node (node (lf 2617548835) (lf 8264961085922410414108) (lf 2617548835) (lf 2617548835)) (node (lf 128106595147913) (lf 116561118134336) (lf 128106595147913) (lf 128106595147913)) (node (lf 8781695141208057757862) (lf 8560172030501967134728) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3195211) (lf 999917876880851032) (lf 3195211) (lf 3195211)))) (node (node (node (lf 221195) (lf 774704907143184412) (lf 221195) (lf 221195)) (node (lf 35737416572945) (lf 1116998268757737512) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762974726248130400632900) (lf 8855446078252865290324) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510992432) (lf 855785094202769428) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10403111059) (lf 1105978) (lf 10403111059) (lf 10403111059)) (node (lf 35738356244527) (lf 8412616112101741101100) (lf 35738356244527) (lf 35738356244527)) (node (lf 123709622493385) (lf 104465953677374) (lf 123709622493385) (lf 123709622493385)) (node (lf 1007725) (lf 8560181047596826542106) (lf 1007725) (lf 1007725))) (node (node (lf 51129505521691) (lf 15033524320) (lf 51129505521691) (lf 51129505521691)) (node (lf 8412634141899923931268) (lf 131953610063926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876195) (lf 101164196855816) (lf 1876195) (lf 1876195)) (node (lf 3391773) (lf 882806693175001126) (lf 3391773) (lf 3391773))) (node (node (lf 1368103) (lf 8265006121918684200988) (lf 1368103) (lf 1368103)) (node (lf 5167996997) (lf 136352327729216) (lf 5167996997) (lf 5167996997)) (node (lf 62129454227497) (lf 7305577262904345001996) (lf 62129454227497) (lf 62129454227497)) (node (lf 3408215) (lf 8560181070686570725444) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138821) (lf 3424613) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 8265096193911231774748) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 1080973869248626760) (lf 1695823) (lf 1695823)) (node (lf 1080992019110461640) (lf 909804095509102604) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7527046280383705464964) (lf 105562176487464) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388643) (lf 1035944469373550632) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 9150666042126304673878) (lf 52232641372183) (lf 52232641372183)) (node (lf 811091) (lf 6494001593950499291158) (lf 811091) (lf 811091))) (node (node (lf 1745045) (lf 1035937874518523976) (lf 1745045) (lf 1745045)) (node (lf 140750441873584) (lf 125355869110316) (lf 140750441873584) (lf 140750441873584)) (node (lf 6510321741) (lf 6493920521460625080328) (lf 6510321741) (lf 6510321741)) (node (lf 3219847) (lf 972881979022753824) (lf 3219847) (lf 3219847))) (node (node (lf 1302559) (lf 16644104312) (lf 1302559) (lf 1302559)) (node (lf 8486430125394151096454) (lf 1026943867054456890) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307766132933) (lf 8191120055436793167880) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522861) (lf 7969885246033140170794) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1409359877) (lf 3375481) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 8855473069064303984668) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 8412670172889455689804) (lf 16040845519) (lf 16040845519)) (node (lf 7584194605) (lf 8191237151226128269324) (lf 7584194605) (lf 7584194605))) (node (node (lf 1695903) (lf 327691) (lf 1695903) (lf 1695903)) (node (lf 105015642841255) (lf 1080989262411497512) (lf 105015642841255) (lf 105015642841255)) (node (lf 8191327264458147414166) (lf 8855473108646722584676) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147447) (lf 7969885235038023893014) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563860629) (lf 1008922873824018516) (lf 14563860629) (lf 14563860629)) (node (lf 8338874188302428700867) (lf 9150485880549023481910) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 105784551419033653416149022) (lf 7231799291609604079624) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293449) (lf 101166881308708) (lf 3293449) (lf 3293449))) (node (node (lf 14966841503) (lf 7527046286976412385308) (lf 14966841503) (lf 14966841503)) (node (lf 4899512329) (lf 7822338327135587500096) (lf 4899512329) (lf 4899512329)) (node (lf 128108608643271) (lf 1044936277747367944) (lf 128108608643271) (lf 128108608643271)) (node (lf 3440961) (lf 999903583229689918) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 7449485359) (lf 112155286781992) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 126457528238156) (lf 1728595) (lf 1728595)) (node (lf 13503521126143398363182) (lf 7969687075554907602964) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 96766755176584) (lf 963870385144250422) (lf 96766755176584) (lf 96766755176584)) (node (lf 34638576050203) (lf 1026915279751823404) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691792317210438565960) (lf 765688910721662988) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 141303956300009) (lf 7305703371390492999706) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 85231410240267290920763402) (lf 14362435670) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 117111747322053) (lf 8412679167994082541622) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600517664) (lf 747672307484590088) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162391) (lf 909835981346619428) (lf 3162391) (lf 3162391))) (node (node (lf 6644097059) (lf 100066027552796) (lf 6644097059) (lf 6644097059)) (node (lf 972888033719779464) (lf 12885639232) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1908841) (lf 8191246156226359771144) (lf 1908841) (lf 1908841)) (node (lf 3490125) (lf 1071978769453793374) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1269899) (lf 954848891969896476) (lf 1269899) (lf 1269899)) (node (lf 91882494649641645491191824) (lf 1008916274136809512) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 102762974726248130400518164) (lf 9150611997831264501844) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507192074417) (lf 8560145015501272629268) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161240211) (lf 954868683447631936) (lf 14161240211) (lf 14161240211)) (node (lf 105565935550622) (lf 7822338316140471222316) (lf 105565935550622) (lf 105565935550622)) (node (lf 16711885013) (lf 630578716770140168) (lf 16711885013) (lf 16711885013)) (node (lf 761917) (lf 104457765683232) (lf 761917) (lf 761917))) (node (node (lf 33537319477269) (lf 1080989264223535204) (lf 33537319477269) (lf 33537319477269)) (node (lf 1630279) (lf 954868679756480570) (lf 1630279) (lf 1630279)) (node (lf 15504007363) (lf 972852292208590856) (lf 15504007363) (lf 15504007363)) (node (lf 3211553) (lf 999900283486847014) (lf 3211553) (lf 3211553))) (node (node (lf 56628540153895) (lf 105563585773596) (lf 56628540153895) (lf 56628540153895)) (node (lf 7315497029) (lf 8412634141893413404744) (lf 7315497029) (lf 7315497029)) (node (lf 66528037642313) (lf 693631310845132812) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277145) (lf 8560289158177139441734) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1138823) (lf 3457383) (lf 1138823) (lf 1138823)) (node (lf 57727649128457) (lf 9150548916650155622428) (lf 57727649128457) (lf 57727649128457)) (node (lf 909391) (lf 123158724870216) (lf 909391) (lf 909391)) (node (lf 16040878283) (lf 828753600296828940) (lf 16040878283) (lf 16040878283))) (node (node (lf 385055) (lf 116557292929064) (lf 385055) (lf 385055)) (node (lf 12349489300) (lf 1008923970718318632) (lf 12349489300) (lf 12349489300)) (node (lf 103367511432038939215151126) (lf 1080990361923141722) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023635) (lf 7305703369191469744150) (lf 2023635) (lf 2023635))) (node (node (lf 14295408773) (lf 954875280248963148) (lf 14295408773) (lf 14295408773)) (node (lf 5570601027) (lf 136350985551916) (lf 5570601027) (lf 5570601027)) (node (lf 6241755165) (lf 7305577260705321746440) (lf 6241755165) (lf 6241755165)) (node (lf 3285391) (lf 1044942872669356064) (lf 3285391) (lf 3285391))) (node (node (lf 6375612447) (lf 819740897712603164) (lf 6375612447) (lf 6375612447)) (node (lf 1646665) (lf 15301640250) (lf 1646665) (lf 1646665)) (node (lf 129757741859012) (lf 7305703361494888349704) (lf 129757741859012) (lf 129757741859012)) (node (lf 3359031) (lf 999900284157935664) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483134469) (lf 3473785) (lf 2483134469) (lf 2483134469)) (node (lf 90673421238059478307651596) (lf 94561892663336) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7584096335) (lf 963882476483821644) (lf 7584096335) (lf 7584096335)) (node (lf 1974509) (lf 8191264172823892541452) (lf 1974509) (lf 1974509))) (node (node (lf 2214731789) (lf 954857688062918700) (lf 2214731789) (lf 2214731789)) (node (lf 9076626847213796245654) (lf 1117019159478976552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 131956697071716) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 84664811520026) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416360585) (lf 1080980467862077524) (lf 12416360585) (lf 12416360585)) (node (lf 55530505183301) (lf 8265060179407863906358) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025162911) (lf 8191029983444245594120) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244301) (lf 1044931877552914468) (lf 3244301) (lf 3244301))) (node (node (lf 35736342732817) (lf 8486276978811053899804) (lf 35736342732817) (lf 35736342732817)) (node (lf 5973286921) (lf 8855355995265201438784) (lf 5973286921) (lf 5973286921)) (node (lf 135805324288199) (lf 7969849198544423469064) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195205) (lf 909834889216999492) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1188972292932182020) (lf 105562176487435) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 4228243495) (lf 131948912001064) (lf 4228243495) (lf 4228243495)) (node (lf 5839151123) (lf 8265105231896812109908) (lf 5839151123) (lf 5839151123)) (node (lf 16175194319) (lf 855765297221861396) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422724115) (lf 1035927979182309430) (lf 3422724115) (lf 3422724115)) (node (lf 4362575931) (lf 7527136367765052981292) (lf 4362575931) (lf 4362575931)) (node (lf 136903762043093) (lf 765696606900404250) (lf 136903762043093) (lf 136903762043093)) (node (lf 136904835801273) (lf 972878684917268506) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 711654513434574986) (lf 1138778) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 117111478853765) (lf 8412724203990356328502) (lf 117111478853765) (lf 117111478853765)) (node (lf 1153045214564942040) (lf 882780298318970888) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293463) (lf 828755801064947750) (lf 3293463) (lf 3293463))) (node (node (lf 12013887651) (lf 1026906483658801180) (lf 12013887651) (lf 12013887651)) (node (lf 1044953874296242312) (lf 123158187999296) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 57731273498665) (lf 8191327221019652587528) (lf 57731273498665) (lf 57731273498665)) (node (lf 3260753) (lf 8560181067388035842110) (lf 3260753) (lf 3260753)))) (node (node (node (lf 42334217805837) (lf 85771235835932) (lf 42334217805837) (lf 42334217805837)) (node (lf 132503030833297) (lf 1117002666804314152) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311307415701) (lf 9150666041026793046100) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153054011731837160) (lf 8191246162823429537812) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10182981046450943836164) (lf 1008911878707740736) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12819284126) (lf 9150503889449974857772) (lf 12819284126) (lf 12819284126)) (node (lf 16711885001) (lf 828739306377019400) (lf 16711885001) (lf 16711885001)) (node (lf 1941725) (lf 891803990382395424) (lf 1941725) (lf 1941725))) (node (node (lf 85837127663781805736280084) (lf 15301959780) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 56630687899719) (lf 1026930672914726970) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876069) (lf 6494001586253917896712) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 8560145025396877279270) (lf 3178789) (lf 3178789))) (node (node (lf 10847144907794660253730) (lf 8412616103305648078876) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 100344827939107644646129676) (lf 7896161336625625464904) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 108807456308923179341512744) (lf 7010456379322219577356) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3490139) (lf 8781695136252470034526) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 548869) (lf 3342687) (lf 548869) (lf 548869)) (node (lf 126456052375686) (lf 7896125283639350624284) (lf 126456052375686) (lf 126456052375686)) (node (lf 130305886822541) (lf 9150539933640156676168) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789404873) (lf 8191048000041778364428) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 95118293082253) (lf 1116978478823964700) (lf 95118293082253) (lf 95118293082253)) (node (lf 131954281685136) (lf 1026932871938015272) (lf 131954281685136) (lf 131954281685136)) (node (lf 990909030104334484) (lf 8486511197877514797142) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153054011597586608) (lf 7305604289999667413014) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 117108525670547) (lf 12886040640) (lf 117108525670547) (lf 117108525670547)) (node (lf 1441187619047702560) (lf 11543461932) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 104576584816600607743361050) (lf 8190984947447971807240) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17248952545) (lf 104465953177632) (lf 17248952545) (lf 17248952545))) (node (node (lf 121506572230797) (lf 15435874315) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027736550504854511682) (lf 963882476215304250) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 57731139018789) (lf 7453232278088559411208) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227943) (lf 8191246172719034187814) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335435) (lf 3457393) (lf 1335435) (lf 1335435)) (node (lf 10994520702000933650442) (lf 8412724189696705167388) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449731143) (lf 9150620998433449492552) (lf 7449731143) (lf 7449731143)) (node (lf 130857723248810) (lf 8191120057635816423436) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1187975) (lf 126452897726504) (lf 1187975) (lf 1187975)) (node (lf 30239992635415) (lf 737320) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610110881943) (lf 9150612004428334268512) (lf 122610110881943) (lf 122610110881943)) (node (lf 135255098540210) (lf 999900282413105174) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14429642899) (lf 1026932874287022156) (lf 14429642899) (lf 14429642899)) (node (lf 14161584323) (lf 7527136373262611120182) (lf 14161584323) (lf 14161584323)) (node (lf 14832803997) (lf 675614713043927048) (lf 14832803997) (lf 14832803997)) (node (lf 3482023) (lf 1044953867785797664) (lf 3482023) (lf 3482023))) (node (node (lf 6375596055) (lf 1035913683047612444) (lf 6375596055) (lf 6375596055)) (node (lf 5973286983) (lf 7822320312737077985344) (lf 5973286983) (lf 5973286983)) (node (lf 61029942616103) (lf 8781442887394336833544) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391803) (lf 7969885249331675054128) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9463472261) (lf 3375485) (lf 9463472261) (lf 9463472261)) (node (lf 129754184655018) (lf 1080958476085461032) (lf 129754184655018) (lf 129754184655018)) (node (lf 6510157841) (lf 8412724216084984234060) (lf 6510157841) (lf 6510157841)) (node (lf 16175177933) (lf 7969669061156398088212) (lf 16175177933) (lf 16175177933))) (node (node (lf 139273) (lf 11543085067) (lf 139273) (lf 139273)) (node (lf 12953526455) (lf 819749694074175532) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348809) (lf 630578722877046792) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577650871) (lf 972862187813208090) (lf 16577650871) (lf 16577650871))) (node (node (lf 118757323341960) (lf 1008923973335646294) (lf 118757323341960) (lf 118757323341960)) (node (lf 97926681115941660810297348) (lf 954863182601158710) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1008928926440472734) (lf 828747002958528520) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244303) (lf 130854232637476) (lf 3244303) (lf 3244303))) (node (node (lf 10625756967207516225552) (lf 7379517370382741323804) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 110514274869385) (lf 8486457142587358347328) (lf 110514274869385) (lf 110514274869385)) (node (lf 135805189808295) (lf 7453367386077380771848) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260743) (lf 999907981276201030) (lf 3260743) (lf 3260743)))) (node (node (node (lf 900799099506311300) (lf 131950455947275) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 35737416605737) (lf 1008911876090232872) (lf 35737416605737) (lf 35737416605737)) (node (lf 963886882651390098) (lf 1008922871206723668) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 7584210993) (lf 7305658332095684329492) (lf 7584210993) (lf 7584210993))) (node (node (lf 10403094675) (lf 125353386082362) (lf 10403094675) (lf 10403094675)) (node (lf 4094009373) (lf 9150449846254446313516) (lf 4094009373) (lf 4094009373)) (node (lf 136903762043081) (lf 855780694075883568) (lf 136903762043081) (lf 136903762043081)) (node (lf 1153058409375531192) (lf 8560172040397571784730) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 18143888236565) (lf 1117015861950873696) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377182341) (lf 125356540198966) (lf 125908377182341) (lf 125908377182341)) (node (lf 6913040483) (lf 1044909887320227848) (lf 6913040483) (lf 6913040483)) (node (lf 3277083) (lf 8191147093527231856678) (lf 3277083) (lf 3277083))) (node (node (lf 10773096719422698307588) (lf 7822284264148849655836) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13758980291) (lf 126456722931776) (lf 13758980291) (lf 13758980291)) (node (lf 57731273269289) (lf 6124985642184786214924) (lf 57731273269289) (lf 57731273269289)) (node (lf 3473749) (lf 8781695118660283990078) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (node (lf 57727112241189) (lf 9150503880653881835548) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062970472097464460) (lf 9150548940839411433544) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 136904835899593) (lf 101164465258508) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112711552966797) (lf 94567060045864) (lf 112711552966797) (lf 112711552966797)) (node (lf 1499315) (lf 963886874261880872) (lf 1499315) (lf 1499315)) (node (lf 52232775720983) (lf 9150611998930776129622) (lf 52232775720983) (lf 52232775720983)) (node (lf 974899) (lf 101165136347158) (lf 974899) (lf 974899))) (node (node (lf 14295474325) (lf 963880280480464968) (lf 14295474325) (lf 14295474325)) (node (lf 106115624272048) (lf 123156845821996) (lf 106115624272048) (lf 106115624272048)) (node (lf 6241869901) (lf 5682263782215928414216) (lf 6241869901) (lf 6241869901)) (node (lf 3162371) (lf 127555697704992) (lf 3162371) (lf 3162371))) (node (node (lf 120956816408716) (lf 16107233392) (lf 120956816408716) (lf 120956816408716)) (node (lf 127008023060679) (lf 14227767354) (lf 127008023060679) (lf 127008023060679)) (node (lf 107598678076771388835266596) (lf 7231889363602151653384) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195179) (lf 8781650069469870669862) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597603) (lf 3473779) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 8486529180390187106332) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 136352864600136) (lf 16040714443) (lf 16040714443)) (node (lf 1941613) (lf 909828289194442764) (lf 1941613) (lf 1941613))) (node (node (lf 1695883) (lf 136348502523944) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503578646) (lf 1117015860944044072) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804653068487) (lf 9150666047623862812768) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023543) (lf 8191210135125922136086) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551422750854) (lf 13690830859) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 15235342531) (lf 900819987072614454) (lf 15235342531) (lf 15235342531)) (node (lf 53332690034775) (lf 6493929528659879837704) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211529) (lf 972868784883023908) (lf 3211529) (lf 3211529))) (node (node (lf 14966579355) (lf 774704901707366428) (lf 14966579355) (lf 14966579355)) (node (lf 57729259986953) (lf 8486403099391829803072) (lf 57729259986953) (lf 57729259986953)) (node (lf 108203214782563847118798886) (lf 909828288926007304) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3350935) (lf 891817192172601406) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3473789) (lf 13221601413) (lf 13221601413)) (node (lf 3288719403) (lf 1116992771199516712) (lf 3288719403) (lf 3288719403)) (node (lf 12396716473472877428752) (lf 8855464088253328293964) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 15906480301) (lf 828747003763834900) (lf 15906480301) (lf 15906480301))) (node (node (lf 9731940489) (lf 900819990360948790) (lf 9731940489) (lf 9731940489)) (node (lf 16711688377) (lf 864785690750566444) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769429) (lf 909801899774525448) (lf 66526963769429) (lf 66526963769429)) (node (lf 1693419988264583272) (lf 8560036932408750424090) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 118759605043336) (lf 1117010364392734806) (lf 118759605043336) (lf 118759605043336)) (node (lf 117111747289283) (lf 9150539923744552026166) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690018337) (lf 7453178234893030866952) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195157) (lf 1044939574134423588) (lf 3195157) (lf 3195157))) (node (node (lf 2885984291) (lf 8412535038512355262492) (lf 2885984291) (lf 2885984291)) (node (lf 128107668906181) (lf 8265105220901695832128) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076843046387410583718) (lf 8781532959386884407304) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244363) (lf 1044953873154637912) (lf 3244363) (lf 3244363)))) (node (node (node (lf 352267) (lf 819740903416971292) (lf 352267) (lf 352267)) (node (lf 62126769446953) (lf 12885426216) (lf 62126769446953) (lf 62126769446953)) (node (lf 102762974726248130400632852) (lf 9150593983432754987092) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 891813891221798932) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013723795) (lf 475147) (lf 12013723795) (lf 12013723795)) (node (lf 35738356244511) (lf 8855337969871575646252) (lf 35738356244511) (lf 35738356244511)) (node (lf 136904298930389) (lf 5460866824533992112136) (lf 136904298930389) (lf 136904298930389)) (node (lf 1007709) (lf 8191327230915257237530) (lf 1007709) (lf 1007709))) (node (node (lf 15944730714125) (lf 1035953267681312868) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412670170696942895236) (lf 136351656640566) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789635) (lf 855758700152127496) (lf 15369789635) (lf 15369789635)) (node (lf 3490077) (lf 891813892429758502) (lf 3490077) (lf 3490077))) (node (node (lf 56627600613411) (lf 8412580074508629049372) (lf 56627600613411) (lf 56627600613411)) (node (lf 5167996941) (lf 7822338331533634011208) (lf 5167996941) (lf 5167996941)) (node (lf 66527500738633) (lf 5682272791614206427148) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424599) (lf 8560262135479863541828) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 8412670146501176623132) (lf 26940786647049) (lf 26940786647049)) (node (lf 647243) (lf 1117002666804461640) (lf 647243) (lf 647243)) (node (lf 1117020816129425608) (lf 855760899175383052) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7527046286980976582794) (lf 109960223064104) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282388627) (lf 1080980466318344232) (lf 12282388627) (lf 12282388627)) (node (lf 65427317907479) (lf 136353804124246) (lf 65427317907479) (lf 65427317907479)) (node (lf 679987) (lf 828753600967917590) (lf 679987) (lf 679987))) (node (node (lf 10537312389) (lf 1080973870792310856) (lf 10537312389) (lf 10537312389)) (node (lf 1597507) (lf 126455380754476) (lf 1597507) (lf 1597507)) (node (lf 6510321693) (lf 828743704423596040) (lf 6510321693) (lf 6510321693)) (node (lf 3227907) (lf 999903577189629984) (lf 3227907) (lf 3227907))) (node (node (lf 2214846491) (lf 16643981323) (lf 2214846491) (lf 2214846491)) (node (lf 8486466154191170060422) (lf 15033172026) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1062977070778040516) (lf 828759097586614280) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3211569) (lf 855785096081817648) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483101701) (lf 3408249) (lf 2483101701) (lf 2483101701)) (node (lf 59926403964941) (lf 126454307012636) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302231113) (lf 8486457149184428113996) (lf 5302231113) (lf 5302231113)) (node (lf 7315693645) (lf 8560172032700990390284) (lf 7315693645) (lf 7315693645))) (node (node (lf 927828394321723526) (lf 1138728) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 105015642841239) (lf 1117018059967332392) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061571222) (lf 9150621013826612281444) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798679) (lf 8191246163922941165590) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416376969) (lf 1008922874092453972) (lf 12416376969) (lf 12416376969)) (node (lf 1613893) (lf 109963377180726) (lf 1613893) (lf 1613893)) (node (lf 12913153249393488019486) (lf 7305586267904576503816) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3326217) (lf 855780690384781348) (lf 3326217) (lf 3326217))) (node (node (lf 999903581552459926) (lf 7822194192156302082076) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 48933166948361) (lf 7896125303430559924288) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805726957799) (lf 7231979435594699227144) (lf 135805726957799) (lf 135805726957799)) (node (lf 3473729) (lf 1044939579503476798) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1368199) (lf 85770966892555) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 116553870164008) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 9150666036628746534988) (lf 5839167571) (lf 5839167571)) (node (lf 1648379043718479918) (lf 81366276636692) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 1204243) (lf 100064886997046) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550665770) (lf 1116987273641410604) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12691900407449987498056) (lf 792710508485935116) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 136905775456473) (lf 855785094605422618) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85232590831888008332066826) (lf 123154631229530) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907840344261) (lf 9150548930943806783542) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025212121) (lf 792708304429383688) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211543) (lf 972886377069330468) (lf 3211543) (lf 3211543))) (node (node (lf 11476983971) (lf 864776894657544220) (lf 11476983971) (lf 11476983971)) (node (lf 1044945627757707400) (lf 8486511185782886891584) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129454243941) (lf 8560181037701221892104) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178833) (lf 8560172060188781084734) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1400971) (lf 954848892238331932) (lf 1400971) (lf 1400971)) (node (lf 91882494649641645491159056) (lf 1026930672914726952) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 119311307530437) (lf 125358553464916) (lf 119311307530437) (lf 119311307530437)) (node (lf 141303419363505) (lf 7305793440084505690132) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1220629) (lf 963875882433953856) (lf 1220629) (lf 1220629)) (node (lf 12886466742) (lf 8265060173910305767468) (lf 12886466742) (lf 12886466742)) (node (lf 136904298930377) (lf 630578717038575624) (lf 136904298930377) (lf 136904298930377)) (node (lf 14020074998952721350716) (lf 108856349065248) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 51129505521685) (lf 1117018060974129252) (lf 51129505521685) (lf 51129505521685)) (node (lf 47833655337027) (lf 1026926274868150330) (lf 47833655337027) (lf 47833655337027)) (node (lf 15504007331) (lf 999873890375467016) (lf 15504007331) (lf 15504007331)) (node (lf 3244321) (lf 1044936279760633894) (lf 3244321) (lf 3244321))) (node (node (lf 30239724199971) (lf 7822320292945868685340) (lf 30239724199971) (lf 30239724199971)) (node (lf 5167947789) (lf 8855355999663247949896) (lf 5167947789) (lf 5167947789)) (node (lf 66528037642281) (lf 6125012663782550487052) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342681) (lf 8781650087062056714310) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 10920940892388331929636) (lf 117658213859356) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5302214727) (lf 8486529204579442917448) (lf 5302214727) (lf 5302214727)) (node (lf 16040878251) (lf 7010510422517748121612) (lf 16040878251) (lf 16040878251))) (node (node (lf 647199) (lf 117656804573224) (lf 647199) (lf 647199)) (node (lf 1458324) (lf 1080981565829988392) (lf 1458324) (lf 1458324)) (node (lf 122610110882003) (lf 15435874394) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023603) (lf 7969786155846221561878) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 963882479503720524) (lf 1237015) (lf 1237015)) (node (lf 6644342851) (lf 900819985864540214) (lf 6644342851) (lf 6644342851)) (node (lf 15101305045) (lf 7453151213295266594824) (lf 15101305045) (lf 15101305045)) (node (lf 3318163) (lf 972886377069330464) (lf 3318163) (lf 3318163))) (node (node (lf 2080595991) (lf 85765799608348) (lf 2080595991) (lf 2080595991)) (node (lf 4899528773) (lf 1080990361923141690) (lf 4899528773) (lf 4899528773)) (node (lf 129757943210180) (lf 7453277314084833198088) (lf 129757943210180) (lf 129757943210180)) (node (lf 3408183) (lf 1044936280431722544) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630618117) (lf 3506553) (lf 4630618117) (lf 4630618117)) (node (lf 90673421238059478307602444) (lf 864785690750451752) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6510190665) (lf 8265105227498765598796) (lf 6510190665) (lf 6510190665)) (node (lf 1941733) (lf 8781559983183671934988) (lf 1941733) (lf 1941733))) (node (node (lf 3288473613) (lf 963864887317676076) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651826838) (lf 15435874344) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 136354743648356) (lf 1777753) (lf 1777753)) (node (lf 16712130775) (lf 747682203089240090) (lf 16712130775) (lf 16712130775))) (node (node (lf 14563844233) (lf 1117009264881107028) (lf 14563844233) (lf 14563844233)) (node (lf 55531042054213) (lf 8486421108292781178934) (lf 55531042054213) (lf 55531042054213)) (node (lf 123160269340878) (lf 8559964864919107715080) (lf 123160269340878) (lf 123160269340878)) (node (lf 3260685) (lf 104465953177636) (lf 3260685) (lf 3260685))) (node (node (lf 53330676293661) (lf 9150359765465805717532) (lf 53330676293661) (lf 53330676293661)) (node (lf 7047028745) (lf 9150503900445091135552) (lf 7047028745) (lf 7047028745)) (node (lf 128108608413863) (lf 8191210127429340741640) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227973) (lf 972885284000301124) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1188989885118226436) (lf 112159246352395) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 7449468967) (lf 475176) (lf 7449468967) (lf 7449468967)) (node (lf 14430150867) (lf 8412679184486756958292) (lf 14430150867) (lf 14430150867)) (node (lf 16040911055) (lf 891794094777696276) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570207763) (lf 12214919222) (lf 5570207763) (lf 5570207763)) (node (lf 4094124077) (lf 7822284272944942678060) (lf 4094124077) (lf 4094124077)) (node (lf 14564384981) (lf 104461859536932) (lf 14564384981) (lf 14564384981)) (node (lf 1153058410315186392) (lf 999900282681540634) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 86871888846986) (lf 1026943869403299936) (lf 86871888846986) (lf 86871888846986)) (node (lf 125907571875973) (lf 8486511180285328752694) (lf 125907571875973) (lf 125907571875973)) (node (lf 140752589668572) (lf 891787497707929608) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326231) (lf 7010528451209908797478) (lf 3326231) (lf 3326231))) (node (node (lf 15235113123) (lf 1116978477548388380) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 8486529200181396406336) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 8560262102494514708488) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342673) (lf 8781541996272953114686) (lf 3342673) (lf 3342673)))) (node (node (node (lf 80999653353768227677749252) (lf 1008892087498440732) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132504104607889) (lf 13422362664) (lf 132504104607889) (lf 132504104607889)) (node (lf 121510330671253) (lf 131955623329876) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445818464107210014896) (lf 8560181044298291658772) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1243039678521843730) (lf 1008911878976176192) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 1581121) (lf 112161729380396) (lf 1581121) (lf 1581121)) (node (lf 9150593986187843240136) (lf 7010393326728413020168) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 17181802716) (lf 999890383049900064) (lf 17181802716) (lf 17181802716))) (node (node (lf 85837127663781805736280076) (lf 1080990363466727526) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 56630687948871) (lf 1080973869248479290) (lf 56630687948871) (lf 56630687948871)) (node (lf 59930430972003) (lf 828753600028393480) (lf 59930430972003) (lf 59930430972003)) (node (lf 3195173) (lf 8781505954281794551846) (lf 3195173) (lf 3195173))) (node (node (lf 127005875298467) (lf 8855337961075482624028) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793849541) (lf 954873078205808712) (lf 121509793849541) (lf 121509793849541)) (node (lf 132506789404901) (lf 7231817308207136849932) (lf 132506789404901) (lf 132506789404901)) (lf 3539291))))))
set_option maxRecDepth 524288 in
private def p27426 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfa204cc0730131025603980948403015c100420580ae0812101c0570405081e02b8206845701dc115501580ee40521cac059072904be02a812e812701cc049409180e6024204bc073012d019e029806682bb01d40ae415b80ea056a0b0c07502c10e5e02c8396873301641cc439380b20e4a834c6bd20d140e619590388413015c10451378c961bfa872d0e500b9444e2a983bd222542762bc80308e9f00d4062874f213944d6062909ca2671afc36f51318e164042878c64f08111d0e878841b0aa21d0c42187730fae071c135844e873701641cd512f8c860922752cf7105523a923e8c7af0fa144b639c876190861d82882c0d90241028e05191050e8544ae1c784b8a17b0ea485e51298862174a878c0cd21e11d263a480a2a24f13e42b14c3d892a30f2892d0c10105448e16a88f08ea720843a951218cce113288fc2a90241447602f838122371f043965119892a048a3e6c8450f991f1613e80b68f37028c3cd81228e8f028c3a18747108620cc39687c5222f017c0038380a22b0ed4225511380c6444686381c6a21f02ac143510d85460bf2885c0330105442620b8321220f0eac1c1510590861f5c22651038e6201823a6c74d0145440601b805e8a73140429c50ff81c2048a2a1c5510a8543f639887daa1f700dc10b805ca1f30d442ce50f78e86028a87ad09b03f943ce08d8486905b212c4168698a16b083401b805c800b030c1088251000942ae01c805e84ef0c0413b47898aa21142002d0b5100a1e240fd800d000a42aa85ac7350eba42d238cc0a30e32071a878c41b01451efe41987bea1df0c2c876c675050d430686080a28a87028c22885430e8543ae01a80c302ce017c3a7c74f01f543a686b8308a1cf034414050e5a18e070a871c0bb00fe017c870c7310e79437e285845b0a5e141286ec52f1951088e0378222a1b70b8c13383088f4f212c3d350d98fbe1ebc3a050d790721ed2391c7230fbd435636790d38dee20dc4258848a1a304cc18847298e521fa282fd05f0aa9433e166829a8ff7212c3fd47b184de0c123d2c7a510aa1ec241cc83b10711d2e3a580a28fc7212c3f150cd821a0a72865c1ad05f943262ec901282c706ac0b1474f8e9e2114397478f886a15123a2c22501461d143c7478d90861e323c3c8330f0d431e3bb873190661cc284ec2112139431642a87a4a17302d417e47978f1e1e5c139509d806a017239dc8450e75405e34c86f7202e20aa408c58b0d324274408478580de074485c82250f0a430e422878ea1831d0c42187388e47028c391874ca17f1d1c05150bd81460e0c3a390bb90661f1285cc1d103f942de1908495070d42d602e800302411e5e4228796a14f1e6c051471d8e3a028a3acc8330eb11e6e3ac88330e8d1c7638e87488e3f1c7c3cd475590861d5284cc037018601743b3c0a321321cb23adc8210ecd1c7638e875b02411e0e8538782a167067c09050b190861e0a3b1c8450ec51f0642187c08e8b21143a250af8e8a028a856c77303891c6684c877282bf01d40af471581520a02388c0e101461d0c3a287470e221c5438c87730ec61d640e281570a5e048a855c12100ba42a63aa90a790861cb2852c2cd05ed428e07d90a18eea427e422874ea13b2154415509b8f12028c38f874a82c701d40768162a133210c3a1509781520bf284ac2c50dc1209e33687278e4e209a849c07502c51e8e1aa852509011cae39587a283b707640ed86a6a123182436f47298e5220fa3d8c7b1060d423e0a9817ca0d741ac3d2472590721c943da8304a11b1adc1be849aa1170a3c14e5089858a1b8a834c70120d1421e09584b8a10b1554356845710161f94237507188be1374838508388be41ca840c307055e41fe3d8879d90aa1e7283ec1b505f541ee168829ca0f306fc1835077821e063283ac45f09be41ce2939071821e120a368c6a90da141be35f84eb0e0a1fe616786e28fcb20ec3f2476b8ff221543b547ab8ffa203c3d5506d90aa1fe2835c855106941a630286dea0cf184436f50658e4a1e8415750638fc21fae42a87eaa0c309fc05b466f8cde1bfa277c4ef0e061b7a82fc8391076202a82ec6ad0986115c236505b802e00b41b544bb865612ea82cd04f0752374a82bc7030dcd4156054905381561512828c4b10a81413e1dd83a71bad413602c83950d860e4a825c007000610641d384910702412609190478f8e4116410875aa0870e54820c5b50b7a1a9a81fc0af016600c281ec6ab0b2240ee37b88151076213281cc05908560e4a81bc6bf0a7d40d621a80b6a0671a6c35084b6a0631c14373502f8d7a1b92816c521082540ae32786fea053014c0698066a04f014c1e98066a04b112c811c7c10a87210c3eb44bb80f210ac1f444b589761a7425a453f8a8602d429f50218d4a0a6a80fc6f7060a212442587b2a03b14a437f501b8a06406637b87f9202f2154423501583ae08aa809c6a90d9e162c41b88139096204a11dc23b0f271bdc3c98829109d4046327900f8a421bfa806c50b0a09322638182cb18db13ec371415d81ea0572630cc6118da13146444c618992133c630500b8d5217ec26986d2a0131aa435a86d0a00f2f241718b00a00b11842318030a0071bac14582eb05ba0b5a104c1d70411400628586e90a5e116c281421f83ea087a366c6a90d993ffe22084451895) (q (ReplayFast.packedGroup 6 0x1d476b8e7185d623c2718ce711dba05bc718522183ae080a90fc04f012948765498a81067a29ca90dc68b0d2a126a90cc12b08be120425b84b9086245b20eec1dd03be1a9a90bc32708be0dc4301836a8e1f0734387516d864645b290ac07108421f2a0f3c20d039a079a909c1110541484606882410129483e0d6815aa40f10cc1cc492780aa481a484d20f12120cfc493520f86820cec489520d8d52402417190d2a4170b8c135901ea413135c3fb8736a40f016425a520580660fbc04052038a020f82900c05f21fa11328ffc6ad203d47f63dc87fea3f72034426513b808644ea8fcc6410c4d47de079909284471c4c39741cf839e08d411151f58aea1b1435351f3849e073c1178224835702ac101801900cd03b60d580ed025d47c625191d188620e62724c42b23a1391e7238e4909463912853c199214e04928f7c1ad05e947b6294808f032547ae27d9056a3d3147c2b150858dea130484251e7900e47962b3858aa3c7115c260846e9023159c40850cd85a243328f0c7050dfd477e28f86fea3bb147c8c651db8a3e12028ecc7010dc1475e073815aa3ab0ba418851d38c7a1bfa8e8c32b07290dce38086fe86d30da400d8372a39f013c201832506d547363059196a3971a8c2ce51c98fd221328e3c7030dfd1fe635f87f8a38b142c2aa51c38fc6204c2c4869508d947063068596a37f0b3415051bd8d8e12f28ddc35b2373117c24251b786b612228dac7070ac546ce22f8482a3630d842ce51af8e0e1bfa8d6c56d0c4946ae3b7884ca3531fa441f86d0a34f1f9423751a58e121bfa405c80910161f8c8d1c83908de1a3436851a18232121a8cfc5710ade00c28c9c51723253b862868ee0a1af435c183519d82360a7a8cdc2cd062946660a0818ca32f15b42cc5195a1a61b328c9c06d00d6464617281bf02fd463e41c86d0a31b1c2c37f4ee188b2141a744c07108461f2a742c32307860e4a415c5af102e20aa6e1c04f012506860d0819f1b8506860d08e85034e3b820d0c1a5034206a47444dc3834606847574da79b8636641308da6877300e4062821d077201828c5c5730c49462605f83f1007e21526e1c25504a6370a71fc52303250e9601c83a50706446c02f4e399c7e16ac71c5187808e024a8c2c1ab01da056a8c1c64f0821158627c855b8ac21bec2ad518181e6056a813c0d30096409a88fc1a5223d451619184b1228945fe060803f07ee020a8a5c63f229545f60da8546a13b15ec84e517b805a03a4075839b22f317042e286a6a2ef01cc0c8432f8a4e1bfa196c32f065a1a9a752cea51f610c3618686fe8f07073485a878303f545d6147829aa2e70a148b8c709062145be218839aa2db0f141ca516b88361f2a8b4c055036202da8b3c033076a0fdc02f9165a1c202028b1c67b0dfd4586320862aa0ff41fc18250ad86160bd23b0c7552159096e12d90be844f191c37f415585aa09643b0878d02aa0034113415585aa06840aa515f836a40d28aec66122b715cc31547a389b6117c3d151598aa6112a8abc31907014556321824aa2a703940975151838a020439d8774a29f410c1b750e5806605a4872514d886a19828a5c56d0c5545262b985cea28f18f4315514588620e4a8a1c3f701011c6e822871aa2834314423513f805e0db289ec7cb215944ee23580fca147428c0e251398e96195e4028656a24b0c8c1cd5115845a0252885c43306460e52883c31907054416318904e8f2f093c3cb8224a1ef18c440750eb8c821bfa871d03b0b1d42de24d87f10d314266191836ea0b3154c0e2504f8dee1ee4183504386520c9c353500d83461f2a15fc7010dcd0aee15d869f057d1d0e06687428e23068c388485580d64492429c059208521460cc9098909f031c88a478988361e2213bc25304ed212e21090b69093036c875484580d6438a421c5d520b120ee0cc910490670664091400583320012414c419220d208e035910a8f0b095c3c24821877a413a281c6e90a051636355858c8b1f1aac2c7415580da0552041c06b01050896037822482af01b40ab415980da056203fc06b00fd0f8e03883e287c301c41f0408180d60202238c6ad08e111d6356847488e71ab4239446f8d5a11ba113c06f044d1b3e35486ce85af1bac16b45078dd2141a282c6e90a092076374900c85b71bac16d42d98dd60b62369c6a90da511b6356846c8b231aac2c845898d5616222c5c6ab0b151fbe41d87ee8f4320ec3d0481590762052407c84b10911f4e42587d28f23212c3c8476d90961db238bc8330e2d1d4641987508f97210c87b470f90861c3a3ddc8430f951ee63dd87b88f5b1eec3d647958f761e523c5c7bb0f151dc63dd8770901b203c40647fd901e1ff23f8c80f0fe11fa640787e88fab203c3ea476f901e1dba40bc82910391f2641487c8900f20a440b472190aa1c823d7c7af100d1fde3d787f68fbf1ebc3ef4805900a208a40fc805103d1e0640287809007208440147f590421fd23bcc8210ef11c4e42287128f7b21143de477f908a1dfa37bc8530ded213642886f69093212437b4847908e1bda418c84f0ded20be42686f68d3320c434c482b905e1a62390c82b0d31004639080108e371c6c00847178e2e0042389c71300211c3e3878010a1cb030c87250b381c242ca86fc6e921bd41c62939070a0cf1c0483343e980f2) (ReplayFast.packedGroup 6 0x13404a48e38ad6238a084c29302120a7a124c64f011e0922868c34d06be00c2840c04f01313cde03c807722b53b4611a807300ee4552764c7050dc13a6e74d8f6105523e5a478c6a909a6145c66e4235846a23c2467c0af00f201dc34d86bd119d37ae290870b21d5238e3018596846b238c11a899892c338c42cc495783ca1642492c19721c9238e16687052101232635e86e09063009c100476fa3f6155238dc4e3245908d611a88e2846f1c6c41d423582fa0b34464876f246224944468235046e47744ab42378d5201cc03b802700ea14440a9828b05be1bac7688dfb1d0608dc37b87ad05b20aa41008eca846b23241669231111a0a2c16f807300ea18bc4b0851102a620c46fd82351d9125863b7892512ae1bf437c893789e2158a492c8c90ede0b349188f37111a02bc03c807721a224dc49286410c5218ac37f85730e12198249bc93700f201dc8a5896100e600a400a83eb00fa37aa868c70b059a4206056906585fa0c42819c07900e619042074f938d2a0a8407b84729e6f1bf4166807900ee18ac718c6a3053537ae1b883411c591a6634c89458fd211b246ac6450dfd1dbe3b79231111921f6294840e8edf1dbc4a28deb12ba232428b82df0d521bac43e8639108e41b486f89550a9605f405780ad00f201dc22f854509be12dc81986c3119f18ac316863d0cc121f603c8077229625f23b7c51711920b7c35486eb059a133c767876f0d6a1b4441b880f0c7225f23b7c4cf0a2e1aa403980750ede236c407887d106e03dc36886d31c621acc2f788d509d2233a76ec65b0cfd3b3e03c807722953b1e2b585989cb71eb40a982d89bd3396c72781691bd1202e40585549d8701cc03b864d0495209e039807704f6209a738c6fd0491397603980750a4e046c0c84e518d8644aa714c51f09b246ca32cc659100a1d2a6f2ce5702d23792708ce11114a17644544e118bca17c44b84e059bde37dc1548dfc99bb463c417422f846a08bc71442319c2e08c479b48fb80f201cc20748b98d52434c443c5f70d9d21f628986a9099e213441787e923450c4e22c846e82fb0c4c43e817d24620094056812f05ea23ec45c82d1110d16ce2d986a691f72664057807900ee13ac91688dd8df21c0491b48b9826623ea43ec8f110ee0c4e0be8025015a04bc43e831309d6266243ec70513310c4e0568025025e05f418948318dd601dc03a82db19ba4502413c64904911fe6413883086271fe44cc417d82fa0c4c702486d9062201c2c4431390fa23c4918817d10da223417485090dfa01e403b8e11062637ac3148675004e08041708075117222dc728865b131122e635486eb00f201dc45c88910ede20c4403914b0c5615cc46d88dd0bb207948f243138df60c4a728c5e503ea3b3a708c8f110ee21b243ec86d02fa23c4708887d10ef21dc4714e1182fa381637e8077015e01e491b4deb82a625724b6c249120f0294143486da46221b444648ff855e1cac367487d8dfa01cc03b827b049121b6436817d015a0bf443e48f58d460a7a43ec8fb0df64342437c5f10bd222b2436d231015a0bd4436886f00e601d447d813310e7489476b486d82fa142437e86a9246223c4375811f00e601dc14586b510fa21cc16e82af0f3e1e843d3880f0f6a400c182826304660924436487d815a0bd447888f510f923ee03980751103220447f487d92da21f247ac2e10d6a0a2c08f88f482fb48c444688f102fa04d409d8e0512b905f60be895c91af1ad476348819bd639740b78e1090fb23c4918887d05c2235c35a828b023e02b403982f511f60bac7c982af1bd60b642b2c7a70f3d05f60568025025e05f48d9923111e2220417a88e30aca21de17589068acb047c2b2815300e601d47288dfd02e63e4c48345658d6a0a2c35486eb00f201dc43b887308b2143416e82eb055e1e7c416880f0aca18bc315488191023956385856291ff488c76148d98c662132440c0ad004a04bc0be91b3246223c446c88810df248e246cc86f11fe054c46c4881815a009409791b3023e0b3444048d980e601d446c8e54910347544404e0582a601cc03a8ec11bf605cc72748818d6a0a2c7388e05110139c61458e710d6a21dc2678ec7855e1b44395c72b108139c635a828b1c0b0b8447ac15305b241943d448d99d8e05cc702417d815a0bf40be48d18fd220fc80448cd82a6450416c476f80f201dc31c908082fb05f437c88f482fb04cc37f83110c5e04544b6813301ee1aa491888f10dd639c443788d1119a0b84288815308b221343b787fd02fa14140df852d0aba2362738c6a90dd6047c14586b51ce221dc439850d05ba0bac832882e9ce339c4483496d826648c446b8edd10f923d647a896c9dbb39c447d496d826648c4471888d1ce2241c385896c91eb04cc91888f100ea045447a886f11a2235c0a984cf1d8e06fc91c88cc91eb152c91a923911ea3b7291cc0af00f201dc3849237a2ba18a291ace7110ee133c76e52338066438602f90e1104542068a588da9f270b7484048ff91a2133c46c48f591ea133c47f4edd80ee01d476e8f9305aa3eca840c6b505160bac840523180e601d4086818aa45f1ca4237522d8d7e1b8a915c7271061469e8d3882ea453472423652279026203c348858aa44739440b98dfc9bd7059c0b48dea9ce301cc9118e71244b38ac0b48f06a447))) (q (q (ReplayFast.packedGroup 6 0x1ccc85a8f5a8043122c02c805700aa25fc0108e991dfa399c01a80d910661d5c84f805500b2015c74c80d90162007c07d816502ce056c76640218b2615f402c80550042391c7498035058f073410690b503d71cbc3bf81ea804315f424580591a1e008411682c7216a3d6477b8e63094a127c06c91350d4e20cc79c87570e76208c42d8e1b1e96473c4af80711ea9216e05882b321590b1e02c872d0e5e1d543bf8123024a0024001800d01b21f2c73181f103d10086053805900421cb485a8ef71cc644d479c8281058e0c2c42d8f4a8043016401087550246002406c87cb04ae08ac7344d0f80b202740d281991e263bdc1068783054642924bfc05500a6051a4abc94b076a0efc1de88bf0872111c1ce889712ad257e154825d214d255e24580590046004c0a08ff31fd23c7c4af836f12ae0db24afc05500b23ad402b8f85004215f47ab820d006e42d40e6872d0e5e1d543bf883303d20024116885104ae08ac7ca4957a4ae0d843618616929722fc02980591fee375245fc445131e02cc05888bf0a8a378249ec0230026191c322836c917f0e7c1d583a70872111c22288bf0df619cc05980b100ae015402985451bba36cc6c58dcb1a7a378c12f85ab127a3544036819f0cb124f60298057016602c42a28d8b1bc6097c02a8d3d003e056c0a081931a42359491c80d903323764038871d0546432c7c748bf873e0eac02988bf1fee372a48bc52721e522fe1d5843f088e0e7448b88bf12792526058801f203a056a45fc89709fe122c011801306d622fc02a80531fee36cc6bb8d3d0282359469081990082036409187570e761bfc0588053003e14a4202815b1a0e23f4040493d874e24f248bc3a7122e24f67fb926890b70aa412e885b214d245e1ce88bf1279243647e8d1119de05a468748fd91fa33d40b78d4091fb05cc0b38cf2917f008c00986470b2a0db244bd263112e243436e88bf11fa13d448b493d88f61bfa48bc39d014e016402b80530046004c48b8dad1ede49b41b7860b24ce0a1c9224917873a029c02b80530046004c1d5839f1afe36ac1b7860b24ce0a1c92748fd873a1b7402c80530046004c27a84eb128e23f4302860b122d23f645088fd014e01640298965050e09bc6cb83ab1f31245e4b1836f06fa49b46d6491580b2014c69183a91a39244e2a38d649223016402a80531a7e0ea469b490f80b2014c6b383a91abd243645f8de124c602cc05884eb0a8d22fe48c84fd24c5225e167926309ea1c1493188970dc21af47fe8de1117e494c02b8ff51ee922fe27e8914917b00e402f83450f7a1cba44bd26309fa246444b860b0c0249cc07b926309d622f445f8935088a24f245fd263097e25fc2229062917b0ed49374897a4c613f493b802300260dbc05980b100b2014c27588970c0a245c49e8973067e15046e583ab1fd522ee31c8956912f498c275927301ee13f493b8911097e225c489896f129249d449c4897a4e6498c27580f70e0a13f493b89110baa12fc45e890d122e243c48a85132436115c237889711761f9c31c81e523cd22f6939926309d603dc38284fd24ee2444011801306de175402c8053117e24ec499893d06fa486c44e88bd03ca3d441da8d70917f1c1493184bf12fe144c19f84750fce1f8440387eb2436252c2b385890c7222fc22b908c9297252c460863912bd486e13d831492bf498c25f833f016602c4029858924360eac2a08dca9223498c25f8911126a257c4b284eb067e1814831c94712c6115c846906308e149de011801324c649cc27e836f01ee175425f805324ee244449a895f09d60cfc318894708ae11c43f387e1100e1fac2c4921b075636aa93bc4fd088a24624bfc96512fe253493ac51308ae423483191e2a4e7014c02a8144a4e302cc0588546a4df0164029839f1b59346e02c8d1b07560ed473b4d1b80b2014c68e839f1a3549b61d583b51f7549ae01180130b2a0dba7fac5a91fa50b2636082c91d91378602c80531bc23fd41df8dd49bc30eac1d48de0a4d301640298ddd07563fc2933c60f0c16225c22288aaa4cb115c236526380aa014c168814ca4c31b041629248a4bf09bc18443a586320e9247bc8f704de253292ec05900ae014c6c28f2d9e5a085c7b1525b80b2015c02983a7077a361292cc20b041a368292bc05900aa117c25c4ffd816602c435f85469fef02cc05885449f1f01540298d3d055236fa7c6cff71f1a3e1c2d28f8e9fef3ff47fa85a71fed3ff62d485ab1ff949567e385ab1fa9494e02c8fc69b4b082c6d252518a4e14a41b5524f9ada082c6cb4f358422083479a524d8c9a492e8e5829aa493015c02a828f0579491e02c80531b5a08347a0524580b2014c6d682111f31445e39987c70756445a921c6210c46172287ac25121e948d607980e9031944b606081a302de14048a1912d2469490618c83a1070148fe2259103a2061f6a3e7c7bf0f9d48f681f8394a47710cc1ca5239880648de19283e8a46b036c0b78156a463076c10041598a0205623a5c1a70e950cce19986a68d0b029c052832500a200c2340c6810df21a12912c18323ad488e0678066a3f7435c36951dd831e38fc07390928c3b187435351d5906e204c2c4476b8ed605fa8aac63722a9468e230836ca31f148c2af515b8586422a8aac33d0bde16228a0c33f2385439637e818f031a) (ReplayFast.packedGroup 6 0x7bc1ce80a70026157c37f852d1316359c2ea8dc5046e05940b98d030126193c048423783d6010c02980590196015469b81991a1a152c06c80571b0a332c66481c50eee1d443ac80fd1076115c19c82a70556126c3f687f1105a20fc0ea86d310d21c5a0f7c05300b2357c38381ef0a42089a0f9c17322a107be02980590196015469b819901b2015c6c2839d0046004c1b58dc512ae010c3c385ff03e6217c494891d113607bc19c81f5046d07ce21b833b10c224ec44e81f303ea1c724c5c05900a6375c4c585fb0bea22aa4c5c05900a6375c4c585f9115d343e35084869a1b014c02c8d5f1a1a15444b44d0d80b2014c24580b30162151c6ea4cef80b2014c6ae839f1abd255e02c805312ae37141d98dd692af0ea4224c39f1b990b1e1cf8d9a83d70b1c0f5805900a611246d6839f1b55242602c80570d86173a435c05500a60e7c69a4787873a2422224c1eb0f0e050468d430b873e360a163c3b5058d020e11c8082858f0eac0f5878700b23eec0a08e7683d71e1c1ce8023002607ac1b5847d06160b1c02a805309e2137c1d58d0d10d634420f5c1eb0f0e0504224485180ae014c0658d548e9b17443a1c30d22c63452224c2c7061610940f5805500a60eac1d48d0d1a4612543a1805310a2343c02a8d0d034e0fac224872301963442391c723089d1126224874c90a301ac0388cef0806347a3a6c0531a1e015468681a71a421d323a1c5511a210c2e0f582c700b2378c18585511cbd0c2e02c80531a3a0efc73f830b0836015472280571cce397c3a1895710ca398c10688508e87016402a8e4500a6347418581a7018e015c73383eb0e8637b42018e79242a1cb485a8e628e87016402a8e4500a6347418581a70836031c03580330e9a1d2442a87df0ef21d0c22781c71cd6198c17f8d148617015c02c8e6704a2097412f8e6b1ce63a0418586751a29378e0f581410f0d345e39486d292a314bc4a841eb8f0e016402981eb08fa345c1d58e6e83d70b1c0f580530f0e01541d58d31092a35642a8896909ca2542690c7af0a6d07ae02980591b5a07ac7844d138d4a1a7c25e49018d661b423c3c2c70a5a01642ad89010f0e34841de8f1f0aa2344a480c52d0ab624026b1c0b10e160bea49cc0c5042209443e5879b0e5a000c02e4927892a084444f48f791ee227a480c3ab074e14b4493805500a6358c69d886b8aa212544a347878a5a249c02c805500a6357c6e985531a6e123c4a342c78f0e0eac163890112721e1c43583bd00b20e741da8de31fd137863639218912b22ac13588949b43098c108925c90d71c2c383886b0756016468a83bd1f4d21ae1d58d21042222ca3c1c2fb05461e0a3c3c93912020b1c1ce805900a61e1c6e98d21076237146b88de30e161c1c68a8e1b1b391e1e029839d074e0e7c20c8dc91bc235d42b1805700a636240e680551a7602c438587071a2a358c6d08199019609441058e471b7a0bec15181fb0f0e21ac85f4e4784a20664154830103f6217484d4e1b841622ca6f1c5631bc3008c009847f1b4b14841b54d3f8c921bfa692c199038d24e669f82c700a624e40a08db29a2b029c1434939858e240469f8d15073a014c2ab8559073e05042788d251b552426484891d067a24e268acd3f1a2a0b1a189c50d062534fe48082c7073a016469f85570ab205042788d2524d907ae0118013073a0dbc2be80c300b2015c1d581eb1edd359e011801306de192c1b54d6587563c2269fc059075605047e34d258046004c1b7913706d5240648089689a2b016402981411b59344e6898d149a43016402b925b1f0934561de8f56922b0ef41df8ff2858f240448a82c700b2014c68e80571cce344c73142c7922a01640298d1d077a39ec0638d1b00ae399c1ce8023002613c41b782c71cc5255e02c80531a3a0ef473d8d1b073a255a689c20d114124561d58914858f15f416349578046004c278836a922b2454480805312ae3454432848b00ae344c02a8d0d1a2e02c468784191a22032c4af90a7221a346268ac05500a613940a34d0f80a6015c68980a704be09741288d251a3243bc68a41d383aa074c390495780a6348402a839d028e255c2ab855909e2346c48a926b0dfd255e02992711a4124062a5802080131f1c85d9045217e002409148bf8d421a6c25c48979b4a363242dc885037e24023a9c61b0c3215ac2ce45d1814e19e430d864d050917362e8869b0b99127e29291b2858f00dc1634021873a016402b80530046004c22388bf004236b47b783bd24da3f1424f8e6f08fa0dbc2be81eba48e3d0401b90b5039a07aa24fc02101f7015402980f70289008645f805900aa008442d8eb68043008445f849f016602c402c80fb0a8e39f207dc021073a225c22388bf129603ec27f84690162016400f80d910b63c843a9816502ce056c775475380ae01647c3803501fa1d4c39990b51eb1216e01092709047208c762816f1c25208e0b981671c0103ee1de80b3016203ea252c72920b9127e01080b30162252c1de814101f7151c93440218916252c1da88bf087210fc223839d00b2015c02a80230026255c24f802106de03ea24fc05500a6137c0a340218042122c1da805900ae015407dcd1b1d663e0406c8f1b1066411439990b51ea1008624583bf077a0e7402c805700aa00847c48eb91cfe03647918833208a)) (q (ReplayFast.packedGroup 6 0xb1c0f983a9083212fc06c80210916137c27584470332032c21b812310ca259c3bfc75912be1e6c3bb8251038e0714172874f8e4a1b4a223c39d0046004c1b583eb083203640298d6100e20c846a98041039a00443e883e2804300340f5843903de052c16381f308320e7406c80530802358467a890f00e203f438b8021088a111c0d38495129a1e6c49e82510e86355a38bc14b001a014c05980b1128e12544894497873a008c00983eb087e11041b6894712ca17fc1be8962880310dc4b4430d807601ac06c8199017a1dfc155427189e209c20f9c2c703de0e74011801303e60dac1b684f109be00341868923123e1254010430d80b2015c21f8441128e25941be89630bfe196c2e641f3858e052c21c800d07d60ffc2008403092e0c3438b81f30e9d1dfe39e873b0eb20c2c09180a106ee04820f9c1eb0076052c21c80c10e86243c0cc81f28e9f052c006805700a633d467c84190752032c21b81991a12345433186750e46097c685471780a601ac1d487431a11125e16384030296015c029849700d633e467d8cf70416216224bc2c708060ffc1f5814b001a07ac07b80b100a6007c24b8d5719ea10640668239033e35040c9815a847300ec02980571aaa094442a82391aa5125e163840307d6052c0f580d9001a02c402b8053003e06641bc8cf919f6032c21b82510ba207140b2815b11f90de60cc81eb007602f40f9c43703e50c2e3ab8379215d0b1e006814b0616014c24b82c704a210e467780c9033207ac06c8717086e071c2e882cd10b91c5e029814b092e00341638cef06020bfc1858251019206640f580b1003e0e7c21b8db70e2e07140b2816702b6352a38bc19901b2014c3bb85d10eb201b441d8d4b054647ba2e8c7770ee61d643e5837986f2048a24bc14b03de10e41ce89570dba17443a9800d00a6052c0f5843903de255c33a8497084e0c2c36e8cef033203641ce80130e2e032c21b874d0e9e01bc03588651b1e340429092108e9f097c05880530e3a0a8c15490ad1b6d1c5e1cf800c892f0e7c6e7430b80ae014c1854339873a1d32138cd670487156437f41fb88ce1a9a0f7c1eb01ee25fa090c03b00d603640cc82ab017a1cf439c87590e2e1f2c0fb812082970eac00640fd8046004c202833881bb01540a5409d834e446203fc23900fd01761da83bf1fd900360f781eb00b2015c0068f091dfa0174781809d01ba090c07e83bf1e463bdc10680a70026024c3a1889b0a4610fc45040fd81ba090c02c83bf1e461d0c20280fc81bb016405380130122025429483bf1e461d0c33c8284813b016401a8e130176037404e873d00fe08b40538786813b016470980bb00ae027477e40fd876a3c6a06ec05902ca208c00f80b102b5027639890b51ded01760f58059001a07bc058801f00ba059404e815b104502760f581ef001a016402e816500aa3a4406c80571dfa44d43968755223e3c4c39a871f04a2084406280a700260244116827105fe015c02c8efd1dee02c43c1405d80b2015474880d900ae1d3c77e400d83d607bc01a839d00b2015c02a80c3092e217c02e809d013e06640cd8ea31d323a741da83bd077e10dc89a82111d663ad475c872d0e5e1ccc39b86dd2162427c3bf87790fbe0724433846901fa003406e81fb11ae13c44b3486780aa016402b8e990046004c1b5836f1d260fac2be81cd089e09ac0f4405d83de07ac0618035086e07143bb873100b9217e21c843703de0efc1de83b510be125c0f580c3006a0e7443380d90332428a21bc54b086d219e02c80550046004c7598eb51d721b74928874c90c3149c1b5485f892e07ac07b805500a6051c25f81ef076a0efc21d84f109ca13ec43a8879110a115c35986cd106e1f8c236850d10f51fc636e874c8f0f0b341404497803e059405881eb03de0ed41df815b092d0ce623d836a80bb0ce402e449782ce05940618059014e015c02a801310463b3476d8e871dca3bb40498199080a100c2038ee90e8601c420b8ed5226a09443b3443b886e21fa21cc0fb03d50ce66d0805924ba09ce1068f3883df016402981eb03de357c139854b00a6016402a8d370332036409187590eee02c400f80cb038a059419c427380a6016402a8d3703d607bc6af819901b2048c3ac8777019610dc0e2816502e609cc68144378aa20082139c0cb00a6016402a8d3703320364091875d0e3e411402b8d85014e004c04884371b2209cc12084450876367443282510e9110de065805300b2015469b819901b2048c3ac877700ae3614058801f00de095c3cd8439038a0ce60ad81671a9909ce0538013012208b402b805900a636141208d711b3a082c12880c904e50aae0b980bd010107be029805900aa34dc24581ef1ba6123c6ea80b30162152211bc0230026147c6d241ef897e014c02c8d0d03d60e7405980b1014e008c00f801309e213ec0f782370aae14842918dd502b60dac1f480931a9a37146e88d03008644b20f7c1eb00a6016468684f103de357c06580551a6e066427d84bf0a96036402b8d850ab2375424b841b055607143bb87591076447c151833885573434385805300b2015469b81990a96015c6c28ccb199207ac053801302ca05dc0b981751a06024c1f582ab050e367219ccd631b710aae0658251055619a466e89948557219c391423783d6014c02c8d0d1abe) (ReplayFast.packedGroup 6 0x18443734d1b84c6194434045e38c2213f437345ad86fa178c26586d1107a205c2d64d118ace1ac48644d0d837e0c22685c4eb2265342635692289a0713448044d018d860e3c2594cfb8c0e19f2665c6b119950cce1988332990b13142678c8487fb01f41fe47d580fa21343ea83fc99f316742cc860d06d5282e5058cf9140a145450a4cf98a2e14746194a0b8a32144c28d8a0a99ef06fc8274cf584c6091a677c6070b99333e2b585ff0b3133362178682999717643674ca78c6e0102647cca70982323a2e4c6c30b9133265ad90091945303e81d858a927701ac0368e091c0224ec036806b130e48842d58df697fb0c044824b998bf6178c5594a098d86174a4c5c15313f925fe05a82fa92cf14941b191a09233003448c487b8d6621ea4b2c151031d258e87486d092bf1b0c25949578d7e12ca4a6d0191dc1252e01d885492931a8434d84b291c70d5c4714947898a337249ec80f106e1b4a49dc6010ad6248a49ac6bf09ce12ca491c6bd0b91248678085511f390c3626484d317f90c2e185830c923f328c6618c2f192e0df42978ff0923b470c41b40a3819a028a2afc7070abd24562678474888f111c0a64913867e4172488c6b30d9a1e1e1378786921f0d5c2ce435986b2104a47ec1bf11e7435c80448c586ca1672450c60d06ae0f5a44ec6310ded221641b86cc90ff133426784c1181d21ee2648cdc90d7031c91f48698a464772433c0c7222509c6063827080831764020407f819201fa118c0c7222d08be117823090cb030c0e2486389be378242fc43322f509ce0398272846f0b8411b4083807a020a0acc1a302b1079e01b81e690bb03048a148598e0e1a1a428c6470d0d211606091668f13032c3c44277819209da421c033108920ee0d7815a855700ec15548258e12486a410c52120651fc628991e28f2319148e647838c7e46b23bfc1af01e91c6e381871a8efb04348ad474d808e488a0aec1af02b91d1e285851512411c7621884a31d091c5e374895a8e1f20e436746dd89d212d22fcc5dd03ca18e48f245f58e8e0004005911c8bd71a8c2e745d18ada18fc2cc44978e5a017a23dc0d9006a20cc854805e888f454c0a742758fb6199c12a90bf08a211340dd83eb222a09d221dc435036a151221cca1f05c22e42200c50d080110de2f485df1731100628d851914110de628f8482858f17ac163437787560172185c30b10850ce60698286861b0c2c4108dde86170eac48a42bd8d8e12c415e4303858e308c2fb8a76858f17e42fa8ab6854f0d0419f8a7084e7014c067903484e30ef42a984508487033c8c34239835e475a11bc511211d07f62bb803083ef16e491d40f581ea424a0f9cf2d042209ca022c0450766161c1a241ef885a15120f5c70105a21b820eac6410af20f9c31241c98a461c1c69f417783620bea0a5c04f012103f631b858880831ac42b391d50d9d00460088935099224ca008c4cf098a251a006c00d002201041d5805500a60e9c69d404180aa014c008800d00820eac693409b8a52064a020c041080101fe0b9807e808307ac00684390022026c0a589110dba0e7411b854b00aa014c011801309e21394693836f06d615f41f58d2900820ce4697404180a6015402b8d2b039a1064128820b01fa014c02a80571a56082c0e680410196029c00987390ee61df43eb82ab03d2113c678822d04d602440b281c881fb42c40fe837d113d026e1d5886a80431494243401f8a1a1164236401183de07ac06c800d073a015c02980230026052c16381f3002201ac03d803b0182007c37e86fb046e11ec1b5894907d614a447e843b010235546b08d530e720c84387401f83d600340f78439029607cc1638011003e030403d8419073a014c3f8809b09e2137c24b83791aae00840d382388137008c009836b1ace103a010c1ef029613c426f894b0e2d007e1d4805700a6243c6c68ddb07de0c32008c00d03d610e40f7814b058e07cc1d48419073a015c029801110a235546c38cf91b1a10dc03880fd0dba007c3a68d7c803f014c02b8d550332036400f802102461e6c3ac82530eee36040e2816502ce483c6a14021873a03f40298057016602c424584951b1609c42a3401183d600340f7814b058e07cc01084f1088e0e741638023002607bc01084f106d60fac0f5800d029607cc6b3823709f613942a583a9083212fc06c80530efe0df41bb84950932124c008809b02ee01c41218dd882ef032c0cc841901b2014c18585d10e3a1c8c3e681c7038a0a9c334830304de05dc87a81d507c633346679016813707ac0068439029607cc06581990752106406c809b00e20c2c2e8871d0f9a071c0e282a907c20b940b38177060a47f4282409b80a6367c3a18dda802300340f580d903de12fc0a582c703e610641d4802109ca13ec1ce8023002613c41b5877f092612641bb80cb0332359c1b782370a960cdc04d825d04a2097c12b87830ebe1dec41d81c503e207dc00880f911391e0e006837701960fac207854b075210640f587d10fbe113c3c1893f0f22014c31a88c507c6452c1208d9e8f2303dc33688250f221f8c82e86f502ee08f444291ed11891e1e41b883d0fc61c9c82e86f10cd91e0e3668837107a21043f187270f7219b437986f1060a11b48c688f28eff032c0cc854b10c6253c3bf8122804300340f581ef0296)))) (q (q (q (ReplayFast.packedGroup 6 0x154c7834bcb86a6043c4acc109053e0a440184023809e023c01186450ada1e0c31391cf064a08a491c8109207d254610b820b1afd247e17582dd11e5218608d82a081e3218437f40238c8603c42b68023122318342cc48d792d225444ac46db9b6a1b567cf82111eed008e07887910c8603c42b680230a4e1bfc33985988047190c2b680230b310c9e29191ae804703c432e865b1eae15b432186730cea1bfc46b80230499041e36d86d518b9008e29185d500ee088404380890e9a06242ce8cf9066e45b401180b7053e0a3c0a381b302520c340838327106e3d6448f8cb291af190c07886730dfe148c25f85d50ada167419b8911106e1f8c46b801f181230ec21f8c7091af326473f8c4490ff043415047878f0e2ec45e584cd17b51e1e43f84d1099e2eaa36dcc2f1902133465946d589a2133c60e43278f4e1f8c193801f16a2400c5c7432796b6400c5c941079f0e2f72078cf570c4208a42b686430b3a16643f280f10c02183c33080ab086a10cc143824d01120c9c82d852708c6041c37f86d909050c9e307874d016a40fc193835311ae062437f86db0daa1b64259878722a6053246bc2d10541061e7b08f351b2d03c666486431eae18842b685990fca16740c38d030c060f141e78661086a03c407280e9096a1b22078cf570c8615b42cc859d0c421f940c38d031992190c2b685990c06167446b812701de03c436486a69a07186482d85b70a4e118c91a86a68f0f01443c3836a9993061c0828297053d235e1e783d3028d1f96047887c830f04340c341b796a22e3c8018bcc830f3d5c03b82290c8615b42ce85991f3a06dc0c385b70112180c48c80310f0f0a3c821412d825a46f2252c2dd05b506de321824d050e02a47c741878c8615b42cc8f5700ee08a42ce8f9d0c06197c2ea82210ca2023c04380890e9a0cdc14f82a105121f9438686ff0a12149c0c3836b004602dc0db81b3028e12fc252878711ae400c3d4883912231b4c7c28cb291af2e0c5cb844517451e1e59b8b43087e2d8a252cbb317ba11145f541b785ee06dc08f81290276129418689110f0e0bac6cf88d719651f9629186ff031a1f942ac81af028e015405b47e58ab612fc27884e51f4e24443f287a920061e1e3c38a5e8fcb20e43f286d31992007c640478797062e945c88b8f17461e1c681491196de2cdc5288b5116b224445b64fa798ce12965958bed17662f445e686b5094a1b3a7cec6610c3202cc86840eb8a46471a074c0e901d61a9a7ccc52703253d567aa8f61042a365a7cac52923053e3e849818a9f0f2ecc21f8bc09eaf15b432185990c86091c33a8f569f0b316c21f8c2e9f0303bc25c4869816e021c4344f5b8c66352a7acc6cf0d661ac46494f578496091c04382869eab084c10e8d7e9ea318cc45c4f4b811e092a79cc3250b39319e6938c669e5b004c011805300b20dc41ea4f23974e132c5e14e4588b214347224f218d86172a78fc0ed028d3c6e05482fa9e2f0c8c1cb4f158bde17c42f48a7a9e031b142e54ef789f246d2227d0d9089d3bb60f28ac49c8b39144234e779cee08fa27bc6bd0e0613dc8484eeb81561522774c33d0be622ea772c52709053b6e2678c769dab2f8c1718b149d9b132462f487b8d5221ea762c70920c20c5275cc6c30d4e07f62ba81fc9d6f13146464eb5869e121a532c5f114c93ace26d91b29d2318e47484e99a1b2112a392c5e904d61c92749d06d10392fce2ec85f115551e2e1a0833f17e5087e40d878b043d1d263a488030a69347e68f8c709d231aac905409b822e022c04d4e878a26142c6344e798a5239e2740c33f187539fe21f8c189cfb1afc27390669cf7139c3724e798c8e0dca73bc79510351ede3db83048b5f07d42d74e7382660632737c42d0a8139ae01784669cd30cb41cd47b78e4e1eda733c26f15b5398e086829e9c8f09a43364e45a0da141270dc117053d0b4e27e82d320613016221843f1809384e16586e49c130d7c2cd4de38676417268bc1510319333e32291c0991715ac2cd45c9871e17224a3c6b3128d31be3228cce903b116440e4c63803200bc1b54b4d8d6a1ac45a64c5d98e2134c60444719a2e11c243fc87f1789302e133830490ff134c5d3430d981621fc1868c62922b144c48a4c0b98ba302c6454c5d98ba31bc2658c00981713142688c0a9bc30e4c2e64c8b9836130c6454c6398c6131c6034ddb8d6a1ac45b54dd58d5233726e8c11b1ba1374e06882849ba3149c6e7c4870d4a0a7a6d5c6a10b39369605585409b4315342a98f169b3f3c542a88fe09b3701d48bb4d918326033c0a34d8f81560a126c6c6b30d6a2d4a6c5c527021e13cc24448e38c96238a6c3c1510a0d360e27e902e9acf203c3d9830889bb117c26e4d63809a02426b0c6390081357e22d850292af14bc5ac44dd89ba255a6aec6c50aee1a9a6a6c04d01a202424d1c50b134527b64f5850b13d9352e35491949a83417c3684d3b8d861a9a623c4f30905289e51385150a2e2832513cc470a3a289a69acd35189a14745164d358a2a145c5084d2b84ce407a633cc690a1e30ea50acc670a16144450a4c6798ce145c50947258e4a1b3a4a2c639101d20664a288189443146c5104d298ae216722c0c581202d288628685131441349e28685191889348e40a87b49a430d048e14d1f8a1a144c64c4d1d8e02) (ReplayFast.packedGroup 6 0x2bc05685449133067c07084952092212a448c6bd015e01e403b85d5058a1b8437c870122ba38c449142d385a626642ea86bd05a21b8437c8f3685a717544c491c511ba22b446d85dd0bb602b40128027040622646c28e7d059604bc4488d37055236e416982fa91b7237401388a5040636140fa82c511b522b68e385dd0bae22b28e3c9750bc222928e2c9790bba22c246ec07700f202bc2ea88cf11ba1b828e1c69f0535470632483729a1f14941b08d0f04e52f4e5128517193127b64f685170a222f4a8dec24b235f03440494827904e08d288dd11b1e0944fe2b3886ca147031c8514fbb8d6a3eea235c04308d528267908a09071e186a2d7c6b90b5d33d616e82eb20060c141108cf4a1630bac843c6eb05ba407a0ecc20103b20a6a7b4c4a320710ad68e1888483b71a9c2e981db05693cf600c913e856b0ad41004099809a0262798c291053535e63268ec6999319342cc4a2f83ea42c244bca2f112e35e2517ca2f0422083479e4a2f9e62085c7b447cf8bd228ba363c45f0d8e421a1a2c31b07c61f3c1a24047808e3322827c0510901221e35a8886998315cc8274cb5a35e32d4660459f8c96167a8d8c65b231546be0b98cc09bef05cc0b38df69cbf1ae40fa90a49ca714942444e4d867a03f2707c6ad0a36203a6f6ce4d1bd9379e7078de69c9b397c0b48e529c1f39340b48e589983383c0b38dfa996b05bc7604abb9576330455b8ac10bae2af255dccb515762ad42ef8ab2957717642f48aba996b17942f885f7196933066608cbb0bc232da660c5dd0bda33028d6c5f3197520c641880b6a3430874031519780520db28cac0e102ad461e2169236a30706640e1517b86520db20eec1dd045545de190841f0705459e019805ea2c718d43188aec965b1ad43598b2c926f147c49b5153802e454a8acc28b05b137e6037806d1bf1454e016836ca0b33dbc1548fae9b431c0c2b14d9f81964162514cda11b3d27364e689a503ea28a28a1c56b0c0216620ebc1d7040131ce6528c73099e32da89bc42b06560e6a89ad10f0cc144ce1d39158a19b18fc866512d8bb216c2095c12b0299448608a82a0a23f14bc8e2511d8e52240288cc8351201445e20b844c89c71c0c271476f8a2e1dba73dc6bf1cf5445673f803102020a72889c2c523b1443608a84f309090ac615682b1034a048a87ac42d07d12006352869f096d14d629a81570ec62002879c525082543be2b985ca999b333432e86248f570b8440742c1858245d2282c7ab0a091b5602d8f550da943a60669120a1b3076c10250d7883212449204f05883e0c841c041df8456077c3124f038a9e0674432446b86320e8423583429d1b3c1478184951d1943362b68626893b1454407445d81b2117424e50cb9f7216ac7d750c982a6437a623c527021e311a858c28b055942b622b849a8387030c0e190aba18e017a6a0c513099e3502854c22300c1429e22b922f0d99429614582eb055919fe324870904f619fa03fc03b00fd138e35f84e2a09f18f48274f95811e3e5250aca211429322632788c484e7192c8d840bf836a09ca041c0bf01051e66326908e8e231b0464442758f3209d2206c06d0e21102e20686fd0815405e0cc9016a1470ed4855423184620eac8228833001e000c88e49458d56251284fce7f2199426e3559226a12309e405b507782a241da833c50f105d15d62ba839289c7138c36f4ffb84de407a6f1c5191bc53fc6028836a86f313c41bc4fbba1ae1b3a7adc5df1eb53e3e0df85170aa93ce631390150ba51046039807908213b767fd8ff1075e3772664c0cf0129164e22c84728047008c76e85930c8a09342948cc88b27008c3228edd049a33240118edd20ce191412685271f7619d42c987831e7248dc05a8f8ea11f15c42cc4ff39fe62fb2846cf6b041a36a280cc5712031419e3228fec9e470a3c8fa4ba99e4613142688ba8a0c7019c0a3506186fa325a82ec6e90dd62e4a5e5c3671795416e1a98461090d413e32d86269f773eec82750198c8a406276ecedd004604340c9503580f240d279cc6451e7233e2827c5990b3e1a8c70d836aa063173479090389bc33c846f04cc98ada19146644edd8a4e008c81845ff8c8a17fc76e503b85ba2b627c7c01702163e3a42ec03f10b940d61928030a0670b3443f50318a5219142b690310b3a0c9482d8cf907d2045c05a8f8ea06319142b68f59203300640178cf8a02f03640914ffd84f60932011c0231ffa06248df4ffd8c8a46927fac33107d1340e2b68d0298170b8c6054fab830e29f2775c0a91dd53c9e2188394800b3c9c6ef8fab1d7600147c54ff3974a0bac5b7493d8d5224f27f6c56d0b393fae2b7859c9fd314a41f384089acb35946ac402380461a8c73140238c8a008c2ce4fc78c762a327ddc56f0b312abe53e8aaf087e2a2a7d3c2df05c62dea7cfc6c5052e1a9a011c0230c8a465a7cec3231cfd3e1e1488e629e6b294452f82eb14dd3a1e3228f58830f061c6b68f351e55347e7438d1e9f0b0ea41df8dac9eb308ac3154f578b321a8c2b78571053e03c608280308047008c027807301e2473c201921f014e2f2a73fc291052600c266ec6a91bb6337214bc295052d25460d9814c81e3164c01186450f0618ac339901d045600bc02780f0830f25440c34d039eae189a14bc297006133268b1859898bb)) (q (ReplayFast.packedGroup 6 0x275a7cec2e705c22b5a543c0591f390a9e15390fb150d440e1968392a1f74874153833b14ed0a9e153921c8f571bac3d550ef8c1a1742872c2eb176543861db90c79e06431c6b950a19b3e428489d50bd8842480a853c82f0d22162229dc53b0ab542568cf8e0a846f0b848d58236a09301340495013865a0e5a718c6fd1c623be68e5829e9de71c1c8e94ef189d244aa73bc62b049610bc91c4d57805e08aa6a9cd531cee355c1068ef89cef085c1058d549aa73bcc6a982111de134163248d048b1739dc2c5500f8dd60b846ea4f8b8c8e1c1c8074f558c7a46c466084bb24853d16384864904f61a1a794c60f23861b9277bc6bb0be213148534edd9cfe0a7a75ec34101f900861b180209d771a448094e098ad6180c7044e6f8c82196c01386fb08251ede16191748cdb1edc33649fb8a3627ea72bc1af1cdd394e0d790929c9718f43c1917b0c49391626f91b29c630d4c1b3847f12b104161498105053d1f56173863b0fa938461aa8e529c1719342ce4ded9f160aa475d4de98c0e19fa6f2c4c51bb3115c1a0851908d936561718944823b047414f47e58df210223e8c6e90d5a39123b4c64f0fc91d6e14291a505010f860648d9482af106c06083ef0a02055c3b4875b0fa21cfc1f08007010130f62808c3c9b971bec0c94dc7819645aa6dfc04f206936de1f28d9b8c82462a29bc5510a6d260e191839283d300e41da898280c30eac03041cd841a073401b806103d21e063c087349b2b095485f4d81883206641d384911b02002c46d4d81874e36026c9c42f1a7536060cc84911ad535f620c839f220d07de19181f69af7190c12645c785fe41f22e1c5c30b8e1a9a2a1c19d0a8535de20e8261217d35ce061805e9ad700241c04d698fbe112a6b3c39f22ad354606290fa9a9f198c330439b88660e6a6a4c1b1025d351620b8d4386360f8a69ec6670145150e20d854283570f342df81ab072934ee02980d3016d34e60cd82530f9534de055866080c3031c0304d2d819a19ac2284d07878e22b22d9c5b70b6507de1e281f6810f021c0c94d058c8e439267fc6390c6e2bfa65accb51bd12dae5f38ba105d62daa67dcb6717c60bac5ce4cf18952128435349d995d22b341758ad8932740245b3498d8ace44b24c4cb1d161e133c5814983818e440c4ba498183321244092497d8832154c1d3845092f302ec919497587da445a4b8c0c7077a114487e805e92ab1af446ec65b21dd236e3cd8009042b003c1c0420f841e3d147bb820d1b69083e46d8215041e35b246dcf2b043635fa44bc20703ae330236dcf550db50e8e44b88dd0746236c44b88dd074635aa491cb51171e0bac5e6490b97222d641758bd091bb225c10c821b041e35f246dc2131ad1233e22d849a91972ecc17282dd13b122de3758b8291631b0484a444987520eac22448ad8096019a454c4fb09d614fa452c3ff230d22660df82369123117c69d48778a463bda437c6a9203d1d8e0868d9a803b1d8c767801c8ec73b3c3b1484b80f201dc8a3483188ae131423743618c960d82411d00920d6400a00ec07719820072208c70723bd0d86292836108210076708801c8ec700743b188a50bee25d23b1c86f00391b9e0398077225d175e26f8115093d009e3238cfa803b266400e80af0052009400a80270baa175c91e839b0bd70b4473d45d7803a02bc01485d50d7a17ac1c984eb0bad17ae27e85ea8dab21dc46545eb8d7a17542ebc2d10dc914e63f886ad239113de3218f36875f193c80e41cf8c623b3c4bc40698c6a482a02ec5d5075e017200ec069039e0074277c28f058a0a6a26ecde51c950fc67058ebd02de395a00ec2d1003a02b405780a510620fc42ea84dd119e1b8226ec5d5014a1c0414386d5116d0fc62ea82c91da10e8e10a821d04363ca20e7c1cf11610e1e28b82e10dd606fc6b341cf80ee3b3c0e78978870b02ec01983ef21c101a6767806885ab05bc70642d3904637b2034c06905a60b544cc43838d3e17aa16ac0a5002a175416a870100ce13f416886e685ab02bc056801d014a20c41c185d522920b521c1c6bd05a90b4e03485d505a61b04052801500ce13f470942d5915a2622169c97900ee22c40e7c5dd0bda260c660898c80d3073c03482d312e2260c16a89810bda22a216ac6c10baa444a169c1cf0baa25f42ee85d711621b048898992839f01a416981cf004e0814056807700ea35ec6a182fd224636020e7c5a9131101a603480ad05fa0b0417c415982d20712034c5a105a601e4039806900ee01d44cc889102fa0fc40e781a102b233c46968d3d1a7209642128321018242f20e7c5d5015e02b42a284e30a910566448817d07e21684039807700ea05646838d511b2a0b5412c83830f86430c0e78d76870701e46ec8321083e00a400a85d5070e0e0c248839d07463b746e584f506dd05662d080790052005403b8075084a12540ac8d4f1b260b5412c84ef070e0e1418c839d1b8e0dbc26e895489df01e403b8d9300e634143e190c3039e35ca0acc5a100e601d442587c30ec613dc2778cf305aa03840ac44f790961f1c4018495084a069403b80750a723512277c5a1109642ec21281a500d2096406090be87e3168403c80751b7635241f88d33113236fa1f8c0791b7601cc67f86bd005200542ea88db09ee13bc1b783a91b6e102c1f8890a91b7) (ReplayFast.packedGroup 6 0x25a44938ab7126600443599107107e20346eb8875037e234c7c74dd780aa014c7554ab79e2a2462493c9271231037607d8941123213e406e493f81f624646eb893f124f13cc06ec11501b903ee6eb899501f625a448c88e580aa014c27c814c90e3240c418c2e505ba21c2405c5d507b503ee481891900aa014c28984cf01f606fc78a81451d5a03dc41840fb81f6133c48c880b0efa49243578d4111a7016478480551d1e125449340fb899e240c48c80fb1e8e202c55b88d30da221043dc88e505ba0bac18349279206016402b805500a621e47478f091df63564172892712c5202e267851300b2015427486dd01ba14b407b880a9e8f03ec4818919037e3ab478ac05500a613a40a64ead80aa014c43c8eab821a051207dc4570a26133c48088370fc603ec2374e9b833a07126fad0ab038920c648087291061375e9308dd69ad735ac7a04dd79232375c30880a7050e240c058805700aa0bec4c788df116609bc74d4dd7923239ec058805309fa111a6c4d0591d5535ae2d58f46868b0d147704cb7898a4992613c2171b112af69218eac956f1acc35a88d28bcf0b7c17089be8bb7176c2f38cb70be6309a2f3c5e70bba308a2edca7d156e176c55e45cf8d461a7c35292310b9d037602980dc88930774315437786ee11246eb4ac7822a46fa4e1cac705ce270a560c5670be648f255ac6c1211128be29384888e570bac517872b2431236e024806689bb13942ad43f189ba0fc40b981671be90c0e27f830d1f9d0b1e1638f15060630842fd8ab4858f0b1c61591ad15810b1e16383030bda29f2005c8db001635aa701c06b00e2380a216c42d1fe949461338bea84eb107413a524f84ce09bc58c52478d561ab463a51d98d664762922d005090d490e9218495091e3f62921cfdb09223f82920c16510753a8e2468ea2846f0b8411b4f238a460632503c4cf152d0cc61988f22940b28145078a070802251a536c4c5099e2a72524c2cd061d09ae5608a4904d629b291fc41d0cce114291ec8070f92205c2c683c1041a16c291cc4051b8532563758ba484af31846578c95098231f2112c1d104ae089291ac6430af608a431350d58c1e39ea2dfc6a921a906ae0d585bf005e080a806c06d201948ce0d69180a3cf479c4f0522f8a5e3042916c2a71f8548a61738ad29a7b107469e5173815206c48b98714a08f411c809522780de093c85f440f8e0e1484343840f01a2052a2c5c2e30c72099c0f2858aa44712342478eaaa4431a7c35185ca8297103c0a5840896274884628863b1625488631c863715f948762179236a34f08a40f04e1189e6384283fc6ab0c621eaa722c2eb20fe397a2b2d1ef0aca397a11bc45902a61bac3e891a70a9e08da3d2c2eb0f4a47ba013c65b004d1b1e22f8e4509be1b1c08183230901486e2678312a2ab17bc31b9154a32f00548cb52198d6217943674ec78c063b1a42ac0c110a9485621783e8a41f28642688a02a41718cc3188c52a407088466045058a36054c22c850522b147f625d8ff509711d26036850108421d228f3d1e713e921561f78854a3b7117c8ed4855882e215267bc51719ed47d66628ac504de2fb28f7c2eb22b1479e17589d4a3cb3e5c3338fb8a3c71e9c8ac51df8c461a9a7fcc1bf1f75096612e82591eb9377634f84b885670acc17b40ef81de35221c2cff91c820e146ee51dd81e605828ecc6b516b1089e292822682271aec5b741038206044c0184159832e0562690c6371a413bc63618ef0a1c300e48704d81819636028ddc199024925f6065897c931b1ac44c651a1818a4682874c41d21d1333631e8ccca323145c8c84d4587da35128d5c4f32355359e20c8d66922319144884dd38482374a6c9c0791b25255630289549d6b149475a51678176459a363c4df0d8d46c626d91ba9ffb19247fe51278c7a46c26fcc06b1bf109d606482749eb71ac47ad49478d5a251a34cc6ad0d313d6631e8f5899f3191467c45ad8d6616b287fc10f1f3135762909126852b0a546ae4b998bde2e626f0d039081d170e2158e49207212842e188531bc1056605e8158a027067c87f47e58a421f942b14659809e0c94201836c830b06bc073818502b506a60d486588d371a6c3519012a25f1c1489742b58a2a0d0426782b4a3ab045472251558d5220bc6a588150d1645528dbc4f3236d247648e86d28e8b1d1416d432f8c920cba844c4f5211147362f986bb06fa159c0fa85b0a397211c8629158a3931ae451751c78e1209fc322860d0d0d471635891c38bb218e46a5505fa0be24028d9cd4b0d9a1a448ea51ab82260d742424d238bf2348c86d519f8d5a469a8bdc34b090145ae27890729a43146469051578ace16ba466c28b11993fee1728ffa9f13179c0fa8f889b0718246c14a399942054c51c47938d8612e211fc2e700fa14743c9823ea2931aac3568c02a28f15b40118357199d1d16037874498bb31747d9513b8e02444a142d097050944be167912d85361a7c37147fd82a645622aac5671d7905d63fe87fb109a20240ba8554a2570ba48ac4fed8c7e3fb2891c6eb051620b288bc2cb222713ac9165107899224026ecc4c11bb13e0e6178c1d0992304210dc20d04363e0a87dc28f0d4d08c620c82308cef06640e246718cee19c437f49d78b76081a4d8c3570b3d26be4eb89b105ba26ba4ebc2e305be))) (q (q (ReplayFast.packedGroup 6 0x17e248cc5170b7d21d62648874922b179460f476b8ed6141a484c6391ba9240e45b8b2d0b7d23de37e824c91db04548ad48eb822a422a474c9c70a222cba438c5a910e22fd2473c8e707de0fb471648e79f7a0fdc71748e58a4e120c244846106da013c0c948df965a1b3246bc1b1097923466118bad1f762cc22aec52722d6043c278855d0efe0632461ca01098a27e2460c0d1012d162e03e858a801b003492246c7801a1b1a081c00d020522fe0068edc9167003484a41fd801a07f2457c00d1d7122ae0068e30914f00346df48a3801a3e7a450c00d2121227e006909e9137003488a4895801a3d5a449c00d2069223e0068e7e911300345e54885801a256214bc00d052d21a6006886891070034762487b801a43423e2c00d0f8921e6006915e816f003405b4031801a00c243bc00d200921d6297905e90e318dc3188bf690b718e43188aee90af143428c8bf08aff40e42e940fb8d66115c145885701f615fc2c2869890af1acc22b8d4b0d9a20dc3f191230b06499240ccd090d1a375215ac10d23d903f628c8341056a1a2c346881901f921266908884906313ec6d04191811e3e540c883df1b0d05d62b98f3882e314344fd416b8a5e05c418990850fc205ac749417182e205d440e480b916e304c5d68aed1662143417580688fe3448c2c1801e8e87193c7a546dd8d6a16fa124c2dd106e21043d387b905b20b5c18281530442098c12489fc8d7317c42ec8a788cdb301460045f5805639aa2d4c6330c6e30822c0d0811fd91176006909c87f709bc336423d844208f21edc6e9203503c6006811701e10e0e383867c83ff07fc780437f86320d0a17ac457233d088e326896081670b343858310801b003445940b19f8a3dcc2d58fd080b318dc0dc40578df60c5202ac6a51bb90036006891880a71a7c867400d801a0b34029822300aa02cc05880570a8e235c7ba820d1e85014e02a822312d2003405980b100a6151c1668d590aa236ca02ac05900aa1b747fb822391ca0b3400641d39fce3dfc2d48fde8023190c37f400d80220b0c006891883731ba483340a7a4863aba006c00d1282015402984f30b01028e2798013a0e61a948ce400d91be004c05380a3037202c402c8055021a0a7c17a86a50d3e003425f84c5097223da006c6b504c61b4441b81d30afa003411185d51a41088e42087b9106e1e9c481837f04de099c475892b0446230a1bfc8410f7220dc3d38903112a224c44d888f0447193c67a41d390821ee441b87a71206088c44a88931146074c447422390821ee441b87a7120609bc13388eb12e6230c0e9c64d19e906e646f80a30d6a029c1318013120602c443b8969099e043414f82f50d46244400685d50c0e06e4451896f0e56239a0dcc6b51206133c36888410f7220dc3d38513056a06e413381d3118223a43248cf483a71ad439588ec83731ad448186d110821ee441b87a71126229c44d86eb05ba191c8e18cf5111d003635a89030da220dc3d3800d00b2015c02983a30706224c45188a705ba0bac2ec91ef11e637044248e7481f3023c327824c814f21d446f8013132a1ad4481810d00aa014c0a384bf0da221043dc80a7060a0bac47640a792060b74476401391be004c05180f903a622240298059044612fc48186b505ca029c18487b51072202c36740a7897e1ad4053805900ae0154029828703721b3c2ea83a31156227c2ef88bf1212229a0dcc0a7050e240c0dc81bd05ca003402c805700aa21043dc830505e20dfc74a8d811ec50dfe02c805500a60aa46978e9d083217d2111c90305ca1ad4053805700aa40244b18841037e1ee44b4830509f20a1c7b282a91d3d074e07c89030146004c46f84c5201221043dc837f12d2074c1728d0c83a7131480488370fc625a43f8851324ca010c41a87eb08ae122c35a86ad016602c442b8d1507b6117424d83190a82015c0298ce91b463d9c0e9822321450f6e02c80550a5a1544746437f8146237c26280f9002613e468a80b100ae01547b28e9f05520bec7d140f9802622cc481826f131d028e43a8994802721d44ca88df002603e4051805900aa014c1ed860706fe24a2051c6b50cc6240c44482e501450f6e02c805307b503e600988df111203e433186b910e20fec051c903001a12fc27c900912d220dc42081bf1a821db43dc83070612464c17982f10836028a1fdc46900b20154029893306ff0f5419b814701ee23447c5896881f3222443a80130cc6237c008800d1206029c02c805700a624b4450864712ee22bc0fa80f907b60f547c58969037e348c6aa8d5312f21d0c91c8e0c81f30044006890300b2015c02984f909d205044b4894f037e39646aa8efd01f2031c1bf92008027240c418801300b2015c4c2865b19dd004e46f801105a2245425f84f909d225a442d88b31206402441b87e30d72004c05383eb0126146402b81f50bca24fc0df888310f218349328ce51c4a0fec43d493f9206003402c805700aa3eec6a089631d163bf417982f1084a033424a800a90b725a405980b100b2015c02a894f10b622bc0fa8e8b1dfa12542a08efe922b0fac234893291a3133c46889149107240c0df885b11060ad631b82b49267016402983db0c1a3cb2493c4c5223a234e28d8cb690eb0b440084581822a051a07dc5811a11037616e91ee802303ec481893f01ba) (ReplayFast.packedGroup 6 0x223a577cbc105d62e2a576c1291de12b3e8b98311036a12f255bcb63099e2d4254fc29b0542045c4474a9781e20a7a54acfa720762ba20d8c1b5036212d2549ca93143214645084a938a362a4628e8c3a94ef146c28c8a0c835310a40d44a6d8222223a529c341178122be2e78127115d28e60df90da94470b9c4d34a13805a226a503c51f23a927fe51c8ba280bb01741d483b31b8927f6511850f141927ee2888c428e531ad4368872910321a4c23649f985ce0b9451f49f785c20b7c4cd49c78996134462f48518e0e21422e5c1fd0b9526be0a08310932b2a5c2628a9e929f193412645e58bca26542ef894f155526565038aac8bcb17dc2f28cab099e31e24b1c56f12c5103e63085f714da103a4c7cfc71495262e5da863b15bd261626784c5187d25e67208eef02d23c924bbc65d246d25ce3758b8e92df31c42648c6492d314bc65649638ae2040a24ec63709391a1e00e85d50c921f143434903899e240c63949598bb217c45f9894f899e2a5249fcbdf0bca29a242dc9af10b60b841738ace922b147461a49038bca2a4a472c8e5155123f64798ab90bca32e2479c5d911d317c455f48e58bca329235ccb990d722e6448a8a7691bf077c31448d19982196c46e867f202923362878a12918702a46d2448990ee228a240cecd18d5103e54784c915210d8e323840e869f14941b1848309020d3c08143638a4a118443b810306c6122243ac8ad028d15d62e685cb086215d2438cc0d098a300a42dc2e5135d19f638386470cf9215e82784828fe306d405b47a98a1621d2334c6690f4317c42f48ac28b531bac2d4423f8c7608fa336c0f722b519a665e85f71571160e1728e0e8ab319b45f741b9866e37420b6c035185d03ee26c91da806b2cdc01a80fb104e06e45c18559158e280c61286b50d52302428d816d020e1b4480788370fc630642aec4590fe1144e2c1912282db30245018c2502da12fc2628c11042e0da45fd83410cd202cc166853b110606b476c416d82da0ba4059416d94061ad40b688370aba1b320b6c7a70cd2456207dc1b9006a24b407d8b3711962e0c6128a03176605b460e81bf0a2505b650186b5116e05b425f821717f618dc28e855d0b7d144e33487a482db2ecc50186b5201223cc41b84f10f4e085c8ac8bfb02da18dc80742178e0e144a07dcb370d6a03ec0dc88cb006a2e0c6128c0914062ecc2628c110cd247bc3d488390f42085c66590a50baa30a40f686c311b919a60a98c1881f706e4465892d006a2cdc07d8a03176623f460e40fb966e1c1c35a88cb0d5222dc5c18c251812280c28d900f01f618dc6088bfb09ca144e2908562837306e456385128abb17c453f4513806a06e42ae8b370d6a22dc5c18c251812041c60e85130da220dc2d48af30e1229fc2f880fd075e2fea2d4c2df128915760dc80350a461c248e9424988b230620dcc92d006a2cdc1248b83176606e42ae90751f05157616e8527201220dc3d3907722b1092659b892d006a1ad445b8b83184a30245d982dd0492041c60e90090a2620dc6ea87a7128a18dc8ac8af317f60544203c08f0a52063a124c5231de506e6383855c806b30bc1638035158e2cdc2038b83049224b40dc84bf0b5219a441b82168b5324b417b803513fa234408a861b0b5106e64968b370d6a101c5c182490d9a20dc3d39159037219a63d39159185a280c5d9907f02da3eea203c2c7006a2b1c59b803504922e0c08d892d0cd212fc51788e51f32101c49f880b8e1a4072334c6b50a4e1b3441b87a71a2e456223dc1d72061092601a8b8305ba2b1c5d941718e160c5201acc2f058e19a423d803504922e0c0b89149116e309459b8c2d1832041c501863102a6211c862912b0165092659b86b522920924612466988f615665c182e1140511ee8198034849322dc6168c0918321b34318850d21a506462948190806b0b1c01a41b99316304a01ac035125a232c23d8171119624b48a488b7042e20dc0dc87a7101e0924318855916fe30543fe89fe82e305c44ac89f68ab32ccc58f89c711d241fa124c92d2292300c6108bad16fa2cc4609880b0516092223dd149116e301c6118c2b166a2e0460b8a0102e218c44664035806a12fc0a1c10d127e041a01ac92d05ee0b1c30d803509163f8c7db813b0286050478c8eb11b8239d4061847a842f1b3c35a8b36837320e441b9149116e21c4407885717fe06e45f74035925a0bdc30d82c7006a232c2ac88c312c625646178fb7097e232c49682f71752476448186cf0c5e20dc42087a70f720c1c1828b370b5204f46e08f4f19ea085c52945a99cea05cc0b38e331dc61d348c281468ab3186c1638035119624b417b914914063f8c4ac8c2f09fe253c46f854b0b5221c442d88410a4240ac3dc85591fca3c640ce80cb0836112c3ee8779038e0c143348c2c806b24b417b80351fc60c34086893e806b043401a4963918625648a4885b1206258a42dc85b22c63082461c8c313ed258e45b8c0718562ec4578817100d1256628d851117fd253e45b880f106e237c61749418cbe02da496c92b125a2c9249fc5231c7e06343a6893382c6051a01ac16505ee13fc2a585231c7e06343a68163166e24b46e08e751d623c640618035033237d2496c92b21ca2dc2495cb8305d62cda2bfc57f231524a6355886c801b454c006421f843e)) (q (ReplayFast.packedGroup 6 0x1a7c352863f0d460b3414891bf02220a4c7f68893089218643c182c1146a32dc8d7822d066e355427f80b3231a155c5928157185e280c60489271821055e8df81350c3216ec30d8cb7059a33bc0f38c3c815b46fc08890cf05220a4c34f82cd05823b2468680ad0c2a3b4431f8fed006247841a8852a815b0b34867869f1d920a4435180ad207216e4312862d0c8608aa056d1bf225e1c144d782cf219e0a441608201059a2c94686869f02220a4c35185d30cbe45f417e8285015a08b432180311aba18ac6e9815714fe34bc7a18db3041a3dd20abd0cf05220b048df8201026a0b3467781e71a8e36bc67e8db302ae34c20f3c0c31aea352485a878103cd35d61d58f6e9abb190c31083e72379055e070816902ad355681c85b90f0518a6313862900f211726a9c05d02d90b3e16787050629309e7f783bf1b91084661392591aea084479d4c279eca309c79749259e3a3b9c71b89251b99051638482cd028a0c4261ecd311b6636b46a38cfd1b5e0fbc61e4d4987563d0238cc0bd0e310aa67da8ea705523dd26a0c8db054134f638582848b7b16f48814a49859a34f251ac2cd02e2292427f8a34996f0b34150811105360a448ba8cb69a7328d469c830e9a7b45d4150804900ce02a406982fd149132de3a98cb706a208d444d4d39829a45cc22342378d5a08da697cc19245e30720a2c29d01de05121bbc0c3038d017602e83769a4701441504d0f9f0a343a68ac3bd074e36b2687cdb507563f2219ac6a306693436166870b09f644b2684c43f18ad076e81081da80a70b340298ec89a0701cc03c840a99df04fc6b24ce9859a28d40594285862a0a141884bf5943214446344aa5821e2fd24d2c9a50a222a92672c1fd11452f165dc83411789333e265900e97e741d45f94cb798863b0c926829b02222fda655cbcb004246725d4c6cf106e20e44098ba899131bb42df496d80ee01cc4b6455d8fc61572642c6eb0db931e640987e30b121a542394c738a1a2892635c10d18850646189801f01ee0642632c2e505ba2782630c07700e6092a621c64f053e310c35190f897ff03dc088810117fe11d2621cec3053e22fc3518c8896eb0c4c5ba801e963f460458f4933821a38fc0c68047126530d64fa82e116f5024e054809293d7147428789ea98671ee4618ccf517152e9e5da843f174d308e58184c516093056291810d1c7e30540c64109822a0422378cc77098a3242200c6f10801308667a8b8e983f13c40094c15808e3c7a609c2eb0f61303682d8dcf06ce2212603c15101ba2e72602c11523d9300e61984c91861271e3a69027049921c64e3887098033b0c926829b069a0d7c44748f591ea382a5ffc33711652dd619b80f71df104265ba8ec302120a7c82d8367111d121608a84f306b646dc24286fd1b552fde1a8888e97eb148c0c9808923da45ac27891a3145d1d4e32587530b3d2fce291810f09e246dc0c68a2f01da0d9c6c8906297e33b0c082829f0d460a4443d8e0a936318344d84be5911e0a6a5b9c353111d2bde306802295bb08447cb411d823a0372568c44515ed258e16e82e315a1225656e82df16e51ae6761864d0b321a8c1b0ce1b112909ce139836112c6343a08ec167123d042608488b31c161a8c08e40218d4a008201ac6cb0069159616e856481fb133c07e45db8d72176a5bfc0cd247d1cae358872a82271acc08946ed8d121bb229bc41b0a6d22260658b7e8463030c1184577911237420ffc57703fd20c6291883089bb14f426e4be180da380a5e9c6a9248d03be15b80ee9797118475a45c38656170a5d6ce770c4d2ea635590a68fab14743ea4b9f84aa34f229ac1a30a691bb63768eba9737032469c4b99833a371a29bc19d0a6d055e0d1815696ff10648994b7d8c86340a49dc93b1bf12dd676188aa91673b0c45949db93b60b8491449db93b60b7c4db49ad85c226b2569cad315be0b7c5ba4ad385c60b7456948899cba22225bbc2dd17152da6324841096cb1b0c3518b65111d0dc6821805106e111e6353904308f23fc25a9cb53182213146044b658722174a5a9c4cb09a231925a3c9e10a222e4a4e5cbd30a16144451642dba0d60b6a4e4c9c90a3614344e549c9968e14444e440218522040c010888e947b47642df421384263e6a4fbc9f7133e0b9c51e4b49973e17645cd4a5d94ba17c45cd4191866e064256acb4913ba0b9c56a4b4985be0b844dd49ef93de27741728b7693df0b7417089ee9343149c4d04b45836a0bf2548cbe10bb22f9251ac14d16a63522518c01d0baa27f62e7838b111d1f3e7c086a68ddf1bbc2ef87ce93f727f428e89fa942f1c2c6ae4a05940a285c5a44a05899e13245a246ef946a1764518440188022a4437748cd8f6e2d942ec8b688ddf1bbc37a8401119a28125b8c341124d2d5635986b516a92d4e0a780e502992cce08a829e96631a9434f923124412cbe279848309e645ec0814a779f623ed476b81571c55285e2628b5292df25bc2678eb693f3040414f42d59bce37dc16a8ebe922b29dc48a4481990a12024dec6a305220a4c43d8cce9343046c7594915922a285a49fc93f0bb217c4535499b98ee133c654495993f22684171899a9207240c4de82e313e1240e17282e715c923964ac86cb12062392596c2e715b12c9691981ad163f475c14e48e597e62392578c35d0696) (ReplayFast.packedGroup 6 0x2d342c48341167d177e54885e90bbe2f7a21bc4371691025602780948e4b1aa4392868900d1172632d85730b9122465b589d90b4a47121aacc530c762c5213cc27906aa2b9a2b5c6ab227d0d5613c856a83c3191c1aa90f2828b15b40f08144900333147f98c95197e200458e485585ba203c37b87b30f5a33d2413cb7b05162caa400ce9117d91c2e8f389231216249c7f946ff9c92442c31245a5a3ce14445ea8b4705d62d6a2bcc5a50af1166e31d8a0c84473924111802f0b35111e4a8844686cf0d9c5b946798d1246ca2f3ccfb067e248a1b2c36517ed174e196903f1cd1025604a8192834306847508ed701c229da04ac0950152424a2e5c3490c823fa22d2c2df05c62de22bccad705ba2b9a27ac5a70b4a3dea19ac6a50669097612e84f5197503a62bc8d5701d116ee5cb8bdd05d62d8a2cdc5791eb116564b188948ad70b944df45598dd22d6a282cdc107563f7227ac6310c6e315a26cd1bd048d11ee36e8b6688e33fcc268892287ff32cc64b8c5b1bb232021b7c5e901f90c563758cd913c22e2c03e8ad886233ffc23d427f89ea120c37d86e284f71904816427985ce0b8c4f9425d8c6618c462842499b7a0eac7ec41db911e355c0ed42458d56303a111d23b1c92237a0f3c8931eb107761ff86fe83b71a8c074888e836331fc2678cb082e3437464d412b8d3e1a940da88d681d30f9c8b040938dd62e7202ec05d0c6a18cc3188af880bb0174588863b189d017631b863915f5015e4e08b1b162a41fc56c40538c8a167200aca49002900f63a682a1049a01248144015a06600f400a82cd00a61394095403d802a0b340b8803d04f608d413f80150e160b34029831109ca053429d9168807b0054385805d20220b3414d80530e36015c01e8093249a3b0c27289250362155a049c2cd0c360b1c1b48801245901761668d3d0029015e0598014807b13648f4401580a641bc16080148053179c7ce89de802b005438482cd062a0b34150801504f6353402b80291c9208d401e82cd053624942054057802a0b3402986c304f60a6c35281dd19810056014803d002a01747248093059a0a6c492805701d1017601e801501260b3402e82a0812701dc03982351ce2024a00ac2cd054200f45638029002a01740ed4015802a01cc03c823508163b0c84c41db9c920b3414d86a3124a102c6e9916080bb00a40298391059a29b414d4029859a00a4384831500521c24166827b00a60a8414d86a50d3e01741888acf044500a6563802903b600f4166805305420a6c352869f022201740f3888e844742e42a241e7a29a0752014c015005208d44138ec30c360dbc6a941db859a079c14d80530d86173c3518709062a0c4433a81da83cf00f4166829b0b9e32dc30d40e98c821022049c2350c9e23ea01ec2c100a641bc01e405d8b9612f201ec03d00ba2b1c30c82cd0536200476886a3048a088c2cd85bb1a462a1c687403d859a0a844488ac7059a014c14d803d191614147f8403d80a60b3414d8891158e044401e83911fe2223c9268234807b024c02982cd00ba2b1c361889105361a949188111235e1754148856b01d203dc2e98679066e3fc42ca88930052226c11682791282065409484bd097206d425f803d08f615641248470807b35940ab81e71ada36a467e8daf04ba00f442a489b9b1e08ac8ae467982220a6c14886a50d8615ac074924d0cf1224602e82cd0c360914400c29b041e0a441004093859a024c15045bb941622dc5398a7d14ea133c448409380ba024c30c82cd05361a9434f90d90db609144b086f9062909162dd816c81270174166811105360a44049889b00ee01cc122823481270a6c14886a50222040402985050c360c3c33c894f01260bf233cc6c303ba05122e5c135096514161c885ce80bb014c83782c10e120b3402e83108953200414d405d80ba02d42ab42cf8d8607f42e9405d859a0a84166917100ba234413f827b046a02dc56388c10e120b3402982ff035a14ac46a91a50ce205b41b486790a0a12a42508111020248c42e585db041e0b3a02ec8d1158e1c2429588d5234a05b41b4867900b924966918a8691a31c248cd48a1853e1a8c66442d585aa24322dac5b519e11c16191904c8a0b1c141dd8504912329f453c8a7114f627dc7ad47818ae62242382c50507620ef46e6462d805a0dba314c8ab181916ee2dd843f088a2a222ddcaad08822a12029d03300a5155e16082fc8a0b309c1d983b51bbd11ee6158bf90886306a029cac700a50fc632d912708f633021c2c65b02e900167f18ded00090b561f8820d05a90c36352846102060a7a181c1d713ae43320abcd751afd05167f68893229502b62828c1880a7292402940919982433430b4053815a1c2431e82ff059a055c0a281110582433c02985d11e8a34e418a83110d4a1a7c3518291104e2c9427f827f04022344224889b1bd6024410785db064a0b3e153892482af0b3405690cf237e0a4c14881110e1218f441283150cea08ac31440ad85820bfc16690cf237e0a4408880ad02ae17441638a350402083c1818deb01660da48d782a7164a24920abd0cf0d3e1a94056861b0c7e1a8c1668291237e04441498fed1126112411686190f06197c6aa8cb71d9e0b0451a91af1142055c0a68ce903660c341678d2f07090b3e7e283ab1b61055e056861b219e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b1c549422f845e1bac2df868b0d6a09140f28acc845f2c8c56c86b503ca3222112c35515aa27ec0fdcb9d190a2d9a0efc01513ee0d5455c89ab151a294452f851d0d6a1bac2df85d511fa17a42e48ac280d301a410281df0a12475454941df90b6077c37581fa840b175447e85fb0be217dc01a85c9197907ee1aa85bf0d161ad45a18b2b13aa2d9c2c58acc83bf0d5442d8b9d16f62c8c4f08b8b15b217c42c586b50d2216fa034c35510b61aa45258a6f157226ac5468a5114be147435a82eb0dd616fc03485d511fa17bc56185c9006902662ea85d080fb0014245809900fa005486782cd05220a4c4de887b03be492a099c2df05c2270203eca930d52216c2c08fed0ba20cdc2ea830302661bac0fd820516862cac4ea8acd00fa099c3ea863b07be1bdc8a587950479081637586b505161b3c2df8837106a21043d3879d0f7208bc47f82d705b20ab48098757218608946058204845f276417582058c762f020fdca51131e1b72099c5d510b6297c5bd8b2313c22e2c56c82670c7601f436e8cd119a6335c1069027198d0266002811511564752014c63d070900160998c950052001414982910d461a9451d8c5b163a230403e8205197e119c355822f19020d041bc91bf03f6026408883ff1c32224c3f48f5911b233121bcc2f71fe6385c8408f48845f32fc3558c5b163a18ec51d8c9500522b1c08a8ff317da0de467b8cb2840b04cc62d8b1d0c76230464b8029000a0a44351822f19021ab41028c95237e07ec07b85391965081651d8c5b163a01f431d8ac511822dbc64a82f71fe62fb47fd8cc50c8a31bc2ce8205198642040fa8e1e845f249400241fb802a02cc5a28560826708bc8df8111002a04cc00281fb146223f20fdc22f237e03dc0fd813315261a4c375843906aa28f2117c13303f60d548ec822f15260ff42f886f1173a403c51943fd95362ae44d58a8d16e22a8a18ac5d507e20b1a142c63d0cb6181c1c1422f95260bdc42d91d907fa10dc2df41fb826600143528ac7022a216c1bc81fb02da47641aa8d35045e17ec36785bf106e1a443758813173a39345c5422f93562a8c6678a5e83f71a944a84133800a0a4c14886a302660054166887b137a16740efc6f9050904ce002892523b20a4c14886a30d3e1a9442d82f70b023fb42e8863f066e21ec2ea830308920f7c0ef8c6f0afe0a0c31086cf0e1620dc42087e30f722a4c5a981fb11aa282c471813311a608bc58241df87be0cdc42d91d915262d4c3668837106a21043d387e30f3a1ee40fd8b5315261c2c4c788e303be047623a88d317222f4408e8b5883bf262c63d8b8f1cbe2d420a2d08d1e7d00164fc800480af16fc4728cdc800b001414f8b3300ae433c08881fd028a026417b8ff31476316c58e846700fa385a02bcb33053e026407b8005219e04440fe814510b64764549835500ae18f432d8cc1224e08840eb81df0c0e0e0c4b785f483bf216c0b690310baa0c5202bca930d261bac1aa885b23b21aa402b880f07fa1ecc20041459fda18fc2e88ec70606318c23c8145112616dc0ef469394be2e745c78b231dee2e422fac6d11baa20dc3f185f48873276c4d68ad513ee3bdc21c40578d521b4441b87e300ae203c2fac6eb0d2611bc5c742e78cb6330489381d70976173202bc6f500ae0b9c16f89e08ba726ac2888aa688cf32fc7768b1c862b476417b8b530d9a20dc3d381b7228233ec18a85be886f1bac66f8a5f173a079456c44018dde308c3788725181626521feccfb1216248c385894706820f663758b8a86e308ac86641fb8da220dc3e985bf0dd6278456c83fd171504ce7c88f3304163d7a002d0cf03f60a7c3648b33000a044422e8466800b0a7c364861315760a0c1b8811108ba1a9c2fa82050ba60a6c02e82f710b641740998141027a100400283d9100210dc43841fb853e1b2408a81fa88cf1a9c23385f506663d624f2c229175909ae4f2826a83f718fc2b681fa8dcf029414386e6921f192c487859893cf191430688589373137c8dc49b783e636141058d9c936b0b9467b49b38ae615fa471c9b31816238a4d9c9b7136a26e46f189b293cb493c5f4924f1405278e08081110061243e487861891c7278c4f389e91bc627923a9c8e3118a0d443a94a0da43e3742505ca0b187218ec5804a0b8c6a18cc57a49c3938629a23d2c2dd0f49270e5308a6701fa298a47fc6b5051623fa4d6c9c305be26b2501c26915cd267e16e82e5133d27f63018d7893e7382430189fc8ff31aa43fc49df83ca09124ebcf31040926fe6478c74935f0884411496385d63fea4b0c6370c622d024a8caf12219250641b815323c5249676783671fd923ee31f82050606423a46ac8d5148e18ec54448df86fa3e2246bc87706f115960a9856486a70d4c57e86331631235631a8633148102560c980950319205640a89f305c22de2468c29f0a52076c0458192919b418461741fb83f61672462c64b0d46231444748c198b6147451d415f816a057a45bc6ab21c5226e11484d8912b1bac67b481585ca0b744ef43538c7618d462b4061806e0182081c353020507ee82181fa86ab33fc1aa46ef97a213145e646b18d1609122efcbf50a3631ca281c5031abe116462f44378d521ac437784370bbe17a42ec88cd0dee327414582eb1cb51ac635486dd105e16fc40a868b0d62) (q (ReplayFast.packedGroup 6 0xde431d86f308720ff4056806908ce33ec17b8a3308e208643da883916ce266c8044219860e0c140df8263155235ec10c821d048635ba238c069015a0ff421c86f306f228cc67d8b671ff232a2233c3fd00d22c521bcc7b70c6618bc1fe806906f2119c65e85d50e0e0e0c26e865d0d0d119e00e86cb00090de6379843907fa02b4034837916ce1ad43678cfb173a250464d44558bee296a224ccfb112a2e721bcc62f07fa01a44e783790d6a1b3c41b88410f4e1ee467a89dc887302b403483fd17c510de1a0847281331aa43d987b50132203a1fec7b707f910062b988a287ff18dc1a0838487fb0ff463283fd015a30d21fec40107fe0ff42f88b430d6a1b3c41b88410f4e1ee44988b430d96001421b8b8a88030ffc0568bc087ff100428e83ff07fa17c436589d50d6a1b3c41b88410f4e1ee4446800513c210de3218cf4880318dc1fe85f1070a0cdc1a0840120ba1b72200cb5116461bac2df91d9022a26e21ffc0ad13d60ff431b83ff0d6a17c405685bf0dd62dea1ffc0ad16550ff654683fd0bd201a42ea8ac305ce23f21fec3fd0a3a26aa1fec63714a2050c36e43858d522ea4345868910d907e60fc879686f7134c31b837a85b7054c16d437ba2aa0cf433c43798b3626ea1b3c0f718f10d7e2ee915686af0a3c51843558c0e17220b5c6e902d50d36288876a8347068c3a441a984c206a2161c0cb0a8508be31b863118b102b61178069015a175447e86690cb619fa056d033158e02b2059ca2d0f562e5a056c34d06aa02cc69a82c100d246fc07b80ad05862d0c6268c5914222e2c35a84cf2416403a161c637058603f41a081b1156e2ac463c8837110d0d560598d35058201a45b38a33197a32a463b86b52416133c8078b9c869b08bc181c2cd104902b605681b58d6a2d42059c015016613e42ab81b50ab5044600a91bf219e044451842d98dda1ac42df422f858208ba16bc38f0b9e1e02161c0fd10921ad45b142b186820cf460442a7871e13843c9428b86821642122ca430bb22912119c1e5054d08be11a86cb237e043400241f38ada18fc31589772199077e0f989b71ae107360e684c909a630420e6c1cd183904662938119032507362658c8c836f180c64541438dd6297a082c90b125a0df45b541039e7e3dac1058f9681331a24387406980d2073401e877d00d23b0c01e81df1c1604142bb8f8710f6026425f86cb0285026601e806916fa08842bb864d01321b4c41b87a70fc608bc0db403d80d219347618099007a31bc08186a50d3e1a8c14789bd1c160d9c37f82330d96005412284bf04e62d4c26884b9166e2e0c08f88fe847b06fc5954233807a31bc081828f1bb6026436688370fc601a476186a31c160d9c4de80150c9a09cc117cb75045d040e034803d053e08f463790ef02061edc119827309a22cdc6148a7f17061cac5d94273971e2f3463d8a9b0e562d4211ec0151ffa471c4d89048846701a414d829f01323fb436988370f4e1f8c081823306a20b0c2e8856d053e3b0c18191a713c508ce028864d152613643db8bff044206da081cfed00a2193476182731136040a01ec0691d8600f470586a30ade15c4102c9e3053d00f6034803d039b00541668c00815b2a4c5c78c3b14322a6c63f86eb05c23d4201ec0690f6e17442b682050c060c0c084864d1d8608b4365857d05ee02b411e823300a2091414c8a87007a36a47b58f3f1a2a073211ec0ad00d2332410286030d961934761830304661d4c14c803d05ee01a4084864d01321b4c41b823d0fc62a4c0a28bff124508ce080805119923b0c8d389e31126410c2db8782815b1b2c034810919920814301915b0466091417b8c43053e3b0c083920f16a602b402784dd23022202122c471125902b65498b53241e12fc35286a9150e257c82e852d048a13444968b37119602b45c1424598762f3454d8c7f124618cc7fd4233813201a436988370f4e456c664830318860a7c084864d0466012c027894f04960a1c11080a9230208f416a89e113ea400c4ea423d90821ee441b87a714a2297c67a8a6e84671b4c41b87e30f4e0cdc26c8221036e007c117c8410f7220dc3d38b5b172633d45ea420580d233243268ec30d96243c30c835f069a22fc26c822913c501a63658069021a3b3c14f8f8703be1a9434f82931fda174431f88d110f60814224861906e2197c91b42059222008a0efc6a30ade15c454b40698f6e01a208ecbcd1606286451c8c7081bf2a6c2628aa280d33b3c36580050c9601a400a8357059a492a03ec4d1003d01a604c86cb1d9e00141398fed066e0d5c0348b51166e134436988370fc6007c5ad406981321b2c767800504e63fb41ab811d066e01a407488c50ada1ad43678837107a20d442087e3102e1e743dc807d03be037c2688af3176624ac60541dfa3ce077a06fc27300fa122c28d846d08ea115434a869701be1a9c361890f0cc6081415681f517ce302c58b420596d624b40fa85af0b620ac4130837b0cae1d7203ec92300f9047642d8a6f149626ac5288a5f153629fc28d86b50dd60bac2688d4b0e9e08cc4114069a3b21b3c41b88410f4e1f8c3dc86cb0e162d4c034807d03be146c08e41df9382302c4fa407d9606302c5e64069954626ac4938a9a800b001403e806903be0814099835503be089411e822e826704cc59689e0847b) (ReplayFast.packedGroup 6 0x59c86f4029a24e40e401441198c86362c623835d0d42279443b40898112046207cc331224d03c619f833d1769021e293810f010d026e010809b02fe14a43b4807907ce03e4338923501e247b20dec5db0ae60fc204dc0210a521d8c04d408b8a52022c1ac417f80420ad40bf88210042026e04d818f83b6398a0bfc11d0c820084365880a8283023c32085290e8603e48f6818f0452039c143887d0d0a104a08ed0330041037e32387092039026679e9153114d01f610c8c54804f18e44ef40218afa00843348027043a0084355905d00fa026435a86cf106e21043d387b9023a18c406f880e823b2e8c4ff80dc8133009c10e905d00fa00843558b6d14a227545918b5b0c6209bc0a985110dee02643fc8309060a16fc16c87ad04c206f40cd841d0d1e07940f1874480fb00840138b2b0d6a01f206fc5d30b4a1ec203ecbeb14de27d45ea86310a2222e2010c0210d960014013857d0baa00742f888f30cb615cc33e83150286091c1aa868100fa439c0f08a4b14a229bc06f8639241901f632d81d5246a0742010c005004e19041f5857d023a08b47c581411e6e196c8938cc103aa48d41ef822103a200d410e8205039a134c369883702fe1e9c3f187fb10462e4c03e9001171e08940108780839b1b2c5b18b97104607342eb8106840b087453789f517aa2f745bd882705b6402a0e8c607166208120a0c027043a376c3678837004e001408e8f8b045a198c0a08227048a21043dc88350f3a376c013822303a22dac83c8a3683a321043dc88350f3a20dc3d381d1073a21043dc883d102e20dc3b68027000a0fac8f382f305d6464c0df8a5f06122e7c1af4223844632b2122c8410f7220dc3fd87e30eda08b45b18b5b13aa06fc18383090f52094c5ac87a31646248c55b815305de2074770801f232214c48c44227800a009c3558be713ea2f545ee856716561fec6ed8b7b2192448c5e884590f4609ca0a0c6cb004e001408e8f8b1bb61b3c42087b9107a205c41b87e3045a0fac2be8617006a05040bf822716d628dc83c8cac844f001401388410f7220d43ce88370f4e3e2c11686630446089c0e8c305060e03240df81d113c1089e42087b9107a205c8f382eb037e297c1848d1b06bd088e2dd8ab123922e5a0bfc9cb10821ee441f880d106e1db45b18b5b14a2275459184d3037e22640a98f8f23f60c240bf85310a660bb4136894a82832f9c5378b2b17aa473403e8bd10bae09ca08ec6cb000a009c08e82230cb6330414283550c0e075c340922121ce0a6c17b829f1cde07840a0833712de1c2c7f14223804e216c1118ddb0d9e21043dc883d102e20dc4098663004e272c122822705022c3c58b8a4b1382231c0fa835f037e26347dd8309084e0bcc130826d2271089e5f38a6f0bf22ba20e8d003214a47240e842239f16001208ec027000a047466081d70446089c42d82210746272c36788370f4e09148018ad9050318e46ca83fd213509162ac89451599089e013885b004e27b45ea8ae907461ba41bc42239982449c2b9865b0c823cdc29087070d0608ac14091b5003200ac148855f0b860b3c775411d9bb61b3c41b88130fc620f440b8223044e21043dc8245023a10e458b411d93961f8c013800508922bcc5838a4b00fa47341b1811c8893204c6ca85f902850b5e7ee85ab1ef909166ed86cf106e204c3f1883d102e0914113cddb004e0014113846708920b5a233cae315b62b9451f807d239a2b7c1b1c5d71609088e2be86cb0c2e001401386410cfa21441b1885b006a0bdc111905d0e2a364c1858505097e2242224c9590bf2240a21cca37157e28e465642d78c7229bc0f285f90dda2ebc4f888f117ad09165668ddb0d9e21043dc8837102629442fc90db13a206fc5af422796522b242fc8a4c844b242c5c887fd143d02ce2b385ac804f15f40598669016600146f580150be217642ea857d0e123d140138227142a050c6ed88e5048a089448440b3800a0054059868d0d6a47643d189c916a2285c55b86d3106e1f8c21c846e8267433c53691be81672b1c16b81330de61bd436788370fc61aac05984670f562e4c2248b8e88cf1f8c50c8a250893486c21cc0f7237d04ce367883705ae04cc224905d08711126355863118fe06c45b68ca10aba2e8a099c30305ae04cc1d1c68b0d121ad45668b6313aa26b452886390a2e277a099cac702660e8a21cc5bf1442286448c8c7087470b5c50a83a287fb07940a143a38d9e20dc36586ab20ba16fc4a28b0313122b3456c855d160d0de631c85be85af37ac0024247934a145c4d142259446091210ecc651869086665680fd18f507ee32d8de880fb0cfc03e400580d20ff462987b707fa01a40fd8005015a08643548be31466112465441fb815a01a41fe89ee800b1edc1fe806913f601a41fe809300d20ff410c8005192207ec4a386690c7a104463b42198f6e18cc002843904320ff40348a33173a2d9c6488ca9037e132448f421987fa18bc0348b9d15722d9c65e872b082232e437889af198107460e88796800b10e410c87b707fa01a41128005043a281c513422580d20ff448a8005043b02b403483fd0c8627bc67d809310de098c6bd82470486075c23d85d507462ae2002c6cb043a0074002421d80d20ff41124219843223b410c86cb00d211c42ea88fd0ae60b5c18a42198f6e))) (q (q (ReplayFast.packedGroup 6 0xfbc299844a86c73de41618f6101a635fc77d807f07760d8c3c4853388ea1f6a1b1c2c31ec2034c6bf841b00fe02e4055865306c63db423a87db08960fac91b447580fe11d21ddcd7f1df601ac03f8b990e5a459a161c06b00fe095433382c31df50e7e1ca8f6f1eea01fc0688f611df60e7c7b8807107763de412a866705850eee7ba8f7101a2033c6bf83bb00c335fc0c380611e550eee20d807f01721cb439b87c10fbe442422885a10cc634da1cfcefb033a03447b0841b00fe02e41cf87370e621f7c9138b7f09550e7e77d819d01a23d8420d807f01720e7c5bf8f790c423d74913853321760eea299cefb019e35fc03f84a1800e35ca1ddc07f01a23d845bf8f79083602e42288663019e35fc41485a11a6d0e7e77d80cf1afe01fc05c853307750e567ba8395073e3dc42508e1d0a67034429944a19eea0e541cf8f71094235fc06985339ec2095412784ab9ef218847ae44a1873e3dc420d807f0172128439b87df08960fac25d44a180fe459a1cfc41b00fe0e7c3ed87d90e621f3439d84a11ec2034406985351c39128612a84a11c3a0fbc29c44a180fe033c6bf84a123423dda250cf7903ee35147b6439f80fe02e422583ef07da38747b680d11ec209541cf43959eea106c1ca8e1d019e03447b083b31afe3bec03f80b907771f6c3eb87311732000402f43b380fe02e42288b7f1a5a198c7bc8f770b7234da1cac3951df50e7e6968f7903ee3dda1cacf75033a01ac20d807f01721f2c3eb844f089501fe03f8f73077a0ec41d383bb1afe3db47b78f7701a6033c0fb8f611c3a3bec7bc86670aa609541ca8f75033a12aa1cac07f1ee60ef46bf80d31ec20e9c7b783bb1eee0ec47b681f71ef2095420e839d01560c8c1c9848b1df6154c0678e1d00d602e405491451d2e06642af913d0353155c732407f873a02ac052807f03523ddc1df83b31afe3db406980cf00960c8c742871d1ec2387477d839509423dd43358551033a12ac12a8f790b82228c1cf44ab883601ac05c8723089f0fac1f784bb1ee10e7e12990971ed506a603f839d015606a40fb85b91eda14cc72480cf1ee2239c70e8efb0ab21ce43dd8d44835301fc05c80ab014a3de41cf8f75089e3db48b683231d0a16842da848b09563a5c0d381a91ec2034470e8efb0aa2157c732805116c9157e0b98761202d06a67ba8f79017202a405282630cce157c70e804f052e3bec17e830f1ed62ff40d4455f9ef2199c12a8f75083a02e4035874b100a1952227c39f1eea107405c83b51afe034c0678f611c3a3bec33383f70ab21544227439f883a01fc1ce80b90e3a3da47b68f71076a01c41f68d7f01a6033c09c8efb1ec2387474b855904aa0664860407f873a02e40ab8f6f01a6033c20c839f1ec2387477d8f6d00d601fc39d83e31ef209542b843e381a63d8420c8efb019e387403f87390f761e3439d855f0aee3dc419083e28aef034c7b08efb019e387403580b90c423d741278571a15e066409c8e968abf0fbc7b8855d8c423d748f98f2a80ff012c2ac83eb07de3dc4192807f06d611f47324559855604fc732407f80fe3caa2abc16502d2150e8eb8eca8a73020c7954535a2ce35fa299cd7f02ae0ed48b68f6c8a3b1aac3188846818b1f5c3b980c50aa6071c13782708a2f0b447cb45058e02232210fc26903ca087a26cc6bd0dbd13261de886a834321cc0d0449f99ce421a24ecfb51f5e12347d94489873a005414782f7090f3fcc23cc24905e70ef417944758e62459a053c0a71579096e037825a88e7199422644718eee1d64809848b0a7d119e28085348893005417b435f89d60d7a13fc11507ce09fa21cc70318d9100631a8e4687e70b4438d43e985a223aa139c6bd04e507ae30281ea87cf1a9483d415f82be0fa21c5c0c300c50dc606581c508a2112c0e382e50c660fcc132901e843b01c420f90be83ff0b8c69540f98716173a04ac5271dca28bc2318094813319cc3374029813203e40ff82e7005215cc36290fa80531b142b9884b0cb6117c10e802883ff15cc425865b224e330431e83e703fe087480a84010c0e0dc2200c967080108762b99235087107fe89383e70ae6196c425821d03fe10e6044848881330264660865b084f075c9108e62813315f404d809886e31a7422f89b28133449c32d8cc103ae181c31e85270236474c83a89b31b961a7404c8486848f091c1b844139b6614046a342e78c0e3d5436282e682e305c46484409895a214a0e8c45703a10ff64fe801487e340e478b84088747079452743798bba159c2d8436387ee40946be435f8d7e1b921acc5b9240d0cce20b83ed109d0cc683a849f1b85085625880ec813b1d543e08495084a085404e4311862209bc1348ade86232c041338bc8814f488c053430781520a1a179c3a71b710bbe381901085db005c31642db86660fa2167c52121d50ac648683ab05a50a5614a843f08822c2a14acad115f50a0621a912884e71804370426d8c9a34a2102c20510c5079e2b68645203233e42ce802d03cd0986110823a848f187c3108e86848b18d49158e46844f1a6c78b8596844b181c01442238d56127210ec6c51982405446e421989fa0052102c45f052a1b1a0a5c64101560f940a541e398b60d0464041e185623a020edc311195e342461541d5919a330a0e8c6ab102107364c28c0282ff) (ReplayFast.packedGroup 6 0x7140058e651df602a42ab403b87ee03147b6400b80023dd477d8551083601fc05c803b02e6002c7b680c51d320202062c0ab07d60fbc91b8f7080170fdc74c885c80033bac003848b00023db40058d7f21461cb439987c10eaa1de46b38f6f094612c47b98e97018a404c7b58ecb034a03cc77d855324822192005c0011eda122c00380b90152033c0058e1d1df63dbc25184b11ee63a5c2a981990abe3994092873d0e7e1d643bc90130cee3b2c0b29180824b21740b2816901ab08e4765400b80023db40678e1d007e0fdc2458d670f861cec06a40018916000404f841d08323de47b781f70e3a12c47b98e9700160aec0928f6b00fe034c1e3830f1259049677d8d7f0aa6049439687330eaa1de4419901310ca035c9208eca824b35fc03f91670716387406886da8017000420c8f6f09623a5c38e8f73017206a46bf80c51df61d642a987771a4a1edc2e34001891600047b984a3094e3a5c0058d7f01063bea005cf6f00fe02e406983d11ec23bec0cc800b04aa0e7a000c001024a06a625f80070d3e1a94052804b035212e41918297212d06a60d48006824b00040038d7f024a3a5c0d4c2b7212d049677d855305d2122c03f80b919c2338c0cc80c50ebe1d6482287df0fee1ddc3998271089613540e38d9f071618cc28c8ffa818b3bec0cc848b00fe02e48dd88330546000c17b82ff00c1000677d8f6b091601fc05c819b018a35fc0698f6104a600047b984a3094e3dbc0058e96800303146bf80d31ec20c04129819b000238742a9806b0e3103160cd80011c3a01ac245807f017200cc0418f730aa601846b9872d0e661d543e5877905e2056443281251d9605948c28e96800301fc05c80cf01a235fc7b08efb0602066c0418f7310ce018400080c48107128c1ca8f6e80c3154c8888d72800f093c0f48007083a106420b8f791ede3dc425684af0c39001e0f480831c3a06a47b6804f00c23dcc0038d7f1df6154c0688f61049e01fc05c82631ae625c439b86630cce19ac3ef8f791eee112c8a683eb242e16ca131c0071afe00dc79540c583362e6c06241e99dd6093a0d4c0611ee6001c6bf80831c3a3bec2a980d11ec2093c03f833703d2428c39987370ef21f7c5bf83331ef23dc419583b3013e0ddc17f83011ed63c6c15e903922de16e41ee408381063bea0bdc4171ee1020e0038d7f0066093c03f8d730e5e1cec0418f6d04c605ea041c0071afe00cc03f8d730e5e1cec05483f710ba0aac0d440078152033c70e8efb000e05940b981690a863992003c0cf1c3a001c7b683f700c23dcc77d855300fe02e442e873f0e821de43ef844b013e367a003c0071ede034c7b0824f00fe02ac19183c71e4e0e4c20484ad1eee45e433586811859001e0678e1d00c23dcc12780831eda098c20c8efb019e38740308f7300fe22243ed87d921761cec1558e6501aa001c1c0837f892209ee0988e9681ab033c70e817b1df5020e77d80cf1c3a0fdc44487db21761efc86b846b1d2e04c47324061849e03547b780611c3a09ec0418f6d07ee3bec0698f6100fe0ee47bc837f21d10ee620c83f707723dac03f80b908763bac2a5848b0896408c6b343b99df6034c7b0806b17361ce42ac408380c23874127826304f60f440698f6100c2387406a8f6f00fe3cac04187410fbe43a41cfc3e31ef10dfe3ec873b0ab109ee03080d51ede093c77d8e1d1afe106425f807f0172338c23a83950e7a1f6c0bc8f6d04f6112c131c3eb07de06ee8c38f7082f702e405482ab035202020bcd1670e5e1ef439687c1006610641fb884522fe359c155844d06fe05e40bd863505e9018606a8f6f019e0344030824f01aa3dbc0678d7f1df60e540f48f6d01a23d8420c807f017202ac39687350e6e1c7c3ef826308a2152c0dd86db04ee45f47b543958916129c161c2311d2d06ee2a587c10f1a3bec0688f61019e01fc05c80ab015202941e78c2d05863de444181bb1ee21964034860b1f5506ee12a8e8903762eca161c07f0aba3dc4461848b1e09098e3e0824f01aa033c0f48f6d01a23d846bf8f6f0cc6199c3358f791eee0f3c8a685a10b66442423b91cf1ee107a60688f61019e35fc7b7841900fe02e401c83a500be168439687370e621f7c0f486630cce45347bc41e98f82359c2458efb01a23d8420c807f017225d42288f710a96395c765806d032e0f8491384aa81ab093c03f80ab0e3a128c7b682c31eee035470e80cf01a235fc36d8f61077219ac39a81e9103e3dc489b85a10bfa161c79540d58156093c1618f770e3a3db4251807f01720fdc06a8f6101a635fc29983631ef2098c89b8f711a9e25d21b1c41d08e5098e7b683f700f6093c03f80b922f2098c7b88417089609ee2a588c284c710b413d88c281ab093c03d80ab05863ddc251807f04c619ac1b183cb01a90d8e8e89103185a171434042c389460f242de91d0849f3dd412785511df5093e7ba83951ede0e7c70e8efb058601ac20d807f017206741278b99217e42bc3eb84752186112c6bf83ef01a63dc42ae8f60849f0b0c20d807f06c635fc0698f61049e3d741dd87db0fb242ec3e686211ee20c841f78f05217a125476581631d2d0eee03f80b908960fbc3108f7086c7106c03f80b9015611d43ed844b07d60fbc1fb8f71246e3db2161c41b00fe02e47bc82c31ec2034c6bf83631ee2)) (q (ReplayFast.packedGroup 6 0x1847b98e97091e1534296839d029a0f1c1e98f6f096a3ddc04e8a9d0fe6135c3eb85f70f1101860ce80cb0836001c7b9854d006e3db4005839d000204c46bf80c50f12112c33183eb1b863874035803322ce018439682ff03ee2e62062c0cb016f1f6c050c731008b44047954037800e3dcc005839d006e3dd42a6841b1df6011474b81311afe428c870873702ca1f7c041884e808b106c2a6848f0a6e032c40187af0fba1dec22580b70ced00de77d8337000e002c01b8e97036604c41ea843120a100de02280d5008a020c00580371afe001c7b9855301960e7408a80a10916404c03f875f1ede1f7c3fb83cd071e114c26b8f770cc61792050c0a1000e3dcc2a981591c3a032c69280450106002c01b8d7f023e0e7408a80e30fb6222422584531ede107420b8663079a3de47b88f77017e44dc20782bb018a360c5b040e3808a02840038f730aa6056470e80cb1a4a00dc6bf800b21761d6486b90b31ede10c41e6917d018b3ddc0009049066e3dac1758f2b0b3e161c5ca40a1808a020c00580371afe047c0038f730aa6032c1ce80010eee1dec85d87590fbe435c22584531ede107420b8663079a3de47b88f7700f20cac33588791ec20aec6c981af060e3b2c809848b02220e6a022c199000e3dcc0b28d9f0eea1cec42e8e1d030611c47654037823e001c00ec05b0299001e005839d000212fc274813f026a3bec6bf8e97006e3dbc1e183c91eda3ddc851801d0e6a1cc438f80c51eea0284765806d008a3d8436d866b000e09dc70e8f6b009a09d443c8f78818b428c39b87df0e661de40658551083619dc42780b782ca020a050c431035e1502022d0a30e5e1ef43968755003a00e47b78199019600046708ce300da038480990b30d7602845cc87cb1eea107420b8f791ee221e442f832b1ed60a9405b8713039600c40858f2b0106011205bc31d063e42da050d0a30e5a1d5485987370fbe1ccc3bc8039033200046708ce3014202dc7b583710aa23dd421887f0816f00041788259230605940b48e1d0482358a01bcefb026a3a5c0cc813f1afe032c00584e9073a045468f8ce1046212542498f75018a01441e780b71d96038c39e8765006e38740198169108602041fc81c3232a481417183da806f04fc6bf8efb026a3a5c0cc80cb001613a411884951eea031402883cf016e3b2c036839d01c23ddc19b8493093213f425f811519c2338c107838b0e5a1f043aa90b31e5600dc0ae8f710806461a0aecd1f064245dc85485a3051a1a6439091191531038e0688d7e816f3ddc6bf800b073a395c0d78f71016e0346398820f00c502de00e841900021f6c10e80b7086a3de41b1825b04aa0fac1f78f5d1ec2484470e40c5826a3a5c77d813f1afe08c424a8f7508320dd4065800b09d212fc1ce800119c2338c7b683d70072428c18c83a50baa1cb439787370e621d5439d87df02f238740628ecb0306061472b8d6321e24122062c231092612640cc80cb00da03848598713051a15a4416882b0f3e35dc156407fa08e359a02fc0cb0aa202743b9867680173bec03f800b0352017a005c00b1eda020e00083eb20920fdc70e405f81a204d474b808309d630440058f6d0916017c18c80c480bf0454068848b027e35fc0058f6d0072030c02f872f0f7a1cb403f84bf1a3e03dc1a1845708de1f843f580e31ede40e47b881891d9647746978f6f091612fc7ba90ad23e205743579179208215d20c4c7bb0eaa42cc85e86bb2159038e068813f1afe002c7b680390186017c3968083013a071a03fc0d1027e35fc041800b1eda059403f88451c3901fe03f81650002060c0c48ecb01c601b40cb8c2d027e032c0008d7f0072428c0e1872d0e660bfc3bc81c5087a1f2c0fbc265050e3d82071cd0506e5020e068800b1eda045427f813f1df635fc0718663035200e4061805f0e6e1f7c04187891ee9038e0058f6d01a2045409f8d7f00723bec06181351d2e13fc24584bf1a3e03dc0d4805f0e5a1cbc3aa87bd237620cc00780e3020e15f445e834707d611bc3f4883f2012076a0d4c0d1001601fc7b641078c360b1c7bb40d1822a03440838f7281a306a429f86cb1ee6002c7b6848b076203446bf90a30e661fd426b81e98aa63bea0d4c6cb00023dd40d481e911b635fa0f4cf731eea122c0058f6d00720edc77d854f241235ca0d4cf7300163db40d48d7f076e34ba0d4c00b1eda04c474b848f07623042005c00b1ee606a47b783a71df6154c60e400b822a002c77d81351d2e04fc6bf84ff03523dbc1188495038f22a47ba400b83523dbc245800b027e35fc09a82c31df5002e24581a91ede3dcc0e38d7f00160fac77d8419075a22243ed90bb0e6212841c0400b83523dbc1d6811500023fc41928f7100163c1470e87c71b86060c3bc8efb02ca3b2c0cb8d9e838f01440008066835304540b9c1a900a205ca0d4c0511d9e42620d2c7330a5200047958d510eb63d820b9c32317c90496456814c81e7122c247839308623dd2068c00111b5033e0988d7e818b3dbc18d90391ee101fe1da803b827e35fa005c3ad2236459a003c3f70e7a14e2000c00b1c3a033c6bf80d11ec200047ba8efb033a154420d800700fe02e4054818707161cb439987370ef21f7c8fb81c70f123b2c132900c801700047ba8efb033a154420d807f017200ec22587dd0ef2) (ReplayFast.packedGroup 6 0x3db401d80330006152c0008067079a3ddc04180cb008a387401f816922a101160248067079a415c6b190491166085c55d83570535007601d801c801f003c01d855b0005003e0198238801700e46b9400986ea001c01d80330006000400580091c3a01346b1800f1d2e0394098821711660bbc1ea8106801f00cc001803b1ee6001c7b683a10922003c608807f1d96039c41d8560801f00ec7b98491023e002470e8375000e3db400184b50a7a489403f8eca8017000401990491c3a002601d8f73000e3db41d080330006152c20c8083018200dc2258d7f0fb604c485d90d71d2d001e01d80030016001c7b7800f00123dc4452855a801f001c7b7803b074e3dca004c0330002002c91c8e1d000600ec7b9854b083e0c840078d7f02623a5c2488efb0702066405e80c50f8e00240b490450ef23b2c4c08d2523ae0bc40d68f6a801f107c0198001001648e470e91670e6e1f7c02f400b800e3dbc01d8f730066000420c83a700161f6c3eb8731008a3dc402d8e1d22ce35fc0988e971df612440cc800e80b7100c824400b800e3dbc005803b1ee60e9c20c80330006152c0308d7f018e016c02f844b1c3a3dc41f591670e661fd400284d7091a43d47ba4061800e3dbc01d8f73074e1064001854b02623a5c72a8efb0ac612446c08199019625f4383800f0ee63494132809c801700ec7b983a7083200cc00083251ee201143ed805f1afe22b41a48efb1b86002c444405f8006152c063805b0016112a022c03b1ee60e9c01980030a9642ec3988f0506fe35fc8b38efb00c63872003c007008a35fa003c05f1c3a001c227803b1ee60ef48b387370fbe1ccc3bc80bb0066000c2a5844b08363dd441d809f1d95017e01d8f73008a35fc06383bd016e016a022c05100020f1c0334007864600ec7b980330006152c00080d701ca039c74b8ecb033e001c70e9049008a03cc091875f0fbe016c4568d7e80b700cc000904900763dcc001854b018e0ef402d4045873a0f1c1e28d7f018e016c06887da800f039c76583230006152c02283c7078a35fc7bb800702d23bea022c0e51d2e039c765819f01ae00ec7b980030a9603cc09187590eee027a01dc0450076017c7b6847d02e5017e01d8045027e35fc01b841b082e3dd47b48f70808b000c09f8d7f0a963dbc01d81570832031c01b8f6d08fa01141f58060808b00dc7b680c70066000c2a580011b863fc470e832522ce3dc439b83ef1ad100ee27c8002806f00cc001854b0106428c87e884e8067000c2a58165006e38740c18efb1d96065c0198f6d019607143bb8731214635fc01d813f1ee500ee00180371c3a00ec0198f6d1df6060c76581970a96059406581c50eee1cc48518d7f0ef61f7c85d8773097e0ec42ad80451ede0dfc6b34045808a12ec22583ed1ee1011620e84171ef201147b8403b80663db401b8e1d1df6060c76581970006152c0b280cb038a1ddc39890a31afe1dec3ef877307d600ec7b9855b0fca0ec4225841d1ef2011605f86211ed605547ae403b80663db401b8e1d1df6060c76581970006152c0b280cb038a1ddc39890a3007500ce01b8e1d1df6060c765819702ca000c2a580cb038a1ddc398803300be35fc0ab804480bf00cc7b784191df6000c2a58165019604fc7b983a7019d00ce00080331a0e35fa019c0371c3a3bec0c18ecb032e000c2a58165019607143bb87310066011202dc3eb080605ec225403380b60c8c01b8e1d1df6060c76581970006152c0b280cb038a1de41ce8033077a1be47b9847d1fe2101c0d24037800605942a580371eda02046bf8efb00f63b2c03a805f02ae0c8c54f405f8176459c02f87331eea1de474d407b80f6000c29189648067148c2b1918f0e3a055a003c03301760efc003916707d60fbc39b8f710fbe48dc90e84151ef2199422840819df6000c01b8f6d0102000409f8f7302ca152c2ad80a11ede0e9c20c80cf84f603160cc86770922003c3b940a1878e45140924037806e020605e8efa806f00dc7b9813f02ca21146bf4037806e3a5c04080cf1d96000c2a583b722ce1ccc3bc809f82b23bea040c0371d2e05940408f6f07420fdc01f8007019d020677d8075006e3a5c072803f02ca000c2a5809f07d6020439f8779038a06740cd8f751ed612c4218821501de0ae40858e69065a1dfc672409f9df600fc0b280030a960fdc04087390e7e1eec3bc81c5013e12ec6a18f70806f059401b873f10b900de0b280030a961de433b8efa800f459c05d91648007001c7b981e90005002e1f78e1c800700dc7b680071ee6002c1ce8efb0196000c1e383d302623dbc7bb8e97092210640cc800f0ee61f5c692897d1a5a0bfc331809d86723d82007c7c10eaa0e04007812280073bec0018f75006e3db4003800b073a35fc08680631c3a017c0a681b30aad018e065800120920fac2018f71082e018605b844a80bf032c01991670e5e1cec040920507d606ea001c0071ee6002c1ce806102ca000c74b81311afe031c77d8f0301421dda001c06102ca001c7b980371eda002c1ce81a7091e017c6bf80630eaa048c77d8003218d017e0308165006e3db4005839d078e3dbc02f8efa80c3018477d4063891e0e7404e80631ede0f147bb4063818e106c2a6872d0fae1fcc03184510bee135a04ec0c7034e412c04e849680c3001c01b8f6d0016)))) (q (q (q (ReplayFast.packedGroup 6 0xd040808a5905ba1bdc40c87ad140a133c12b90032406321a080c6eb172103c63598de5098a46a204ac05b00fa347c04d86a923b21b3c41b87e3012a073407886eb127a2d0c61d8c4124ca115c28940f181362e2a04ac637070a16fc1a0897280fb026c16e813716ed016e02d809501e2040403e8355022e2d8c5a8836f16d9045e2be8669022e0b7409bcb8f01fa2e5a08bc57d0cd21ad468f8637022e25cc2df41179a3e18dc1a083850bd206c439441018096332c653883710820d043d387b916062d443218c2080fb03c404d857d11fa01f2078c9a100410256010907500b604745ee8bcd01fa17642f48be706aa2faa02dc11d01362f0401089a1012a026c0258d1f01e2376c5a18c55199620dc41a88410f3a1ee45c587a70dd60b7417590a51cbe400c080805b03f20c12078c355013608bc07883551a3e026c3d0905d0dba2d0a078c09b16ed025604d8c4c8097012c039c7b70135012e0258111009601cc04a80f118aa145408b88370b522e8208bd10720ea324a078c04b005202540258639045a15f433480f1066e045c41b88130b1222ec3488a8d044602b454a41178da61b3c25f90830efa4762078cdd100950256039804b189a32b40148cb10882028c60e4073809606e46b04057823613cc04a404b808a08b454a8073045a1edc010809b00ae04dc025865b1982075c731869f044a4882039c7b71a3e18e4116857d0d9600840a1863d00e603c402b85730cb6330479b8e63062a075c5b2811711a20e1411982d881e3047436582e30f0e347c31c822d0afa026c02b857302da0c54078891d15a5050e08e804b013604dc1718bdd023a2f042f480fd179904de2f48d1f0c720b640f28ab108862a32039c35500af047468f8639013601cc02b8d1111d20b6202bc11d013601cc6ed8d1f0c7215f40f2814300ad01ce31c857d05c601cc2ec8d1103ca270a039c57d17ae2f1c5dd893f01f9012e08e8d1f0c7208b456185f103ca026c16c82e3200e2f6407e8bbc804b1edc010401d822a137c714802520ea04f4476845f2372454c025814d02b6007409b8072803b04f48dc915320ea117c47680251c52012c0a6815b003a04de4bf80051fe622045148a2a803b04f48dc915308be23b483a80251c52012c0a6815b232e007409b815906460db40aa80050f8a076a0acc16d05ee0ac48f38478803b46e491b813d08be0094025814d027a46e48a9907502b623b42458cb505fa479c76b8fb31e0e3ed47d88e6d1c56153c210801c829b02d40948073896a1c1425b404ba37238a409e9055009606cc43a404b9c52151421888ed12fe1e3c83a813d2372117c24188a50dfa01cc1b6804b000a121c0b6407386521892012c11520ea090c039813d11da117c71484df137205340128f3d009e4154018832312be05b430b830a82af04f400a415589be117c47b8856829b0cc44dc414b957615aa09ec45f027a4432017c02f0c8615ec0a5413580ee04d20a5c229026904f68ea834b08be46ac37e847f18c2221209ac627242a18aa092c6030ba1009e2b385dd004d044e0898c9681af3af434a80d6824711943e74025804a454a03ac0750fcd024630d86170cb60242088c8ed004102be05781fd0501042e53f8c2d04d2399a083c1530f4900960158025069e0bb2080c6ab21ed03ce0bf911e81df18dc28c834106ce0a7a073caf70d710396268891c81c729ac0df89a681b714840a540d78a3210da04bca0d012d0356151809a81a314342c940cf8cbe36da065c50d02d5031e3758962818b1df460a40c38a1a08da060c4eb1f6502fe168912c817b06f416340bb8efa026a05bc2f70a2d00ee3f187fb007502861418fa8809b275c026409f85a221fa041c89712a901ee168827e80eb0cfc560405181460012022c2c1023900f61ad81b68037183c2f540198c02136200bc7b71fe5002638382cf00ea006c4f387070bfe15b4666839900121e4403480190c8a080c661859d0096166457b8045009e014400b816105aa01ec1694009803600f400480830c8a0932041c707126e079a040c069185d00f601e860b0036279c38385ff00ea15b466683991de6147c0349019040607540ef8ac4808b26a402281de807b006c32288588037020432283270106182c3068015013e006400b801b007a3fb4453805102be0a7c91b828f21723fcc4408a3a813f020c3068645010215b42ce832506d6027628f84f12369020e040856d0c8a165c90e838281031e0c33a85d080ff2b746d4407589ca1edc2b68c6f0c8a167448886ff002a01fc0348cc30b320c9c208807503e6406412389c70912020203acc6f11f615b4488801500fe01a47f982f70c8a167437f8cc3064e3b3c208829b053e07cc80c822b027a137429d87c500ea0bcc040cc1717622e045008b350aca29f203fc60b09c501ee6618aa106fa29f203ac211049229fa031c20d1ad501865f68cb3037e28ea02fc6ab109a24a43f48f9280b707040668308809b07d40004045943a0df4500403f8d82384a01dc459032100de4eb800080670b44000401d81b605bc233400b876e030c3b3800a801f1814282400984860724023400180020a82003c3c32071000601d80071eda00247b780011d2e04c46bf803708363dd425887b7088d000e34f84388003040408f800f1d96067c00e8d7f00923bec0048f6f000e) (ReplayFast.packedGroup 6 0x1af403d82d1087101ee019906900eb32842228c98806700cc03a839d0c2a020c03d8b5a8107326c1648bd501060fa463440758066326c64f8aa700321c0403d8b5b0e22445c55a8d1f190631a435b837d00ea244a03dcaa7193e07d415180e48067327c553839d0066328438086450c1622c4685820716b6320c11388de80672a9c64f844519321c445ad81f511f600ca00cc0191946134426984cb18d232645038c82803312fc8978bd50032326c0418c69007f0b448904019803231a426684c319320fcc6414019954e12fc8978bd5007e2d6c03d8c83098e3264381800917e600646508a25193e09bc1728e45172500fe25f895d0e221b04165803f19321b8c26684c70df631a41028c8281072a9c0418041818e02fc6518073188a18dc1a080f1012a01046418c1906aa327a041c0bf09de2d6c0418c9f03ea03961688036818f11a463380c700e6328a063c4690bbe20c468f40bf88d202fc65180c70bbe02ec63340c7817e328c06380731889031e65080bf194617a4318834101ea0e1205fcca1017e19040638a2501d6326422280e5183103d616e8b9281cb19044ae85cb0116227a063cca1154e09bc31886ab0a362e4c0638b5b0e220e1c64c40bf99422a9c1378d270c621aac2778b5b21622e4a03ec04d193d01c6166803680df329455481f516b9017e170805e80db0b7c122403d82ae0072001c7b7116a01b441b80032432261c03788e10d6a402436785f10bf626444bd891b06aa002401e896e80df000c0368837110e2382036c07111de1e9c037806d01ba0392038c94300e201b43fd8ee112b501be482806f00060474034897a80df0b04482406b8e0613ec05f4003932e01bc03e806d00e201ac07a895b111624144b5851105ca03f44a18ee10ffe1dc40c080f705a2000c83d40fd932e03d44b58703126d03d6037888b00fa03d4172890481eb265c03e806d00e201ac4ad8905037e0d3422c845b1286254c03dc6bf00f5039647688e081671aac44e406f932e01f4418806f0efa23bc4638905152a01b447082eb22b21e9c3d98c0b116901be08b806f023201c40358e3d1c2a15444b5406f8232045c03580fd016a10bc21582f900de04dc8fb80f507ca188c35380e50d821af4059898681fb04ac037c06b022e01bc08c8e271bf23354096896b120a23bc4ad80e505ba142c07e8c6b1cf225ec28e89908257046408b806b0c4204ac35f86c10d7a261c89b80b3841204b4059412b82560be409b91f701ea477a09bc11700da01ac6fe890511de0bac47082c51bf504ae310812b1cf20502095c119022e01ac7fa84bb246e0b6c095816301ca254c0968cdb1be238ec71a849312d601c43a38905125e23bc4ad82dd07ea0f6a095c119022e01b40358e07127637fc095812d92a625ac297895a825701b40359071025604b449a8dfd0bce24b208cc11700da01ac81b8119016a06bc0d98be1080e062c6f98def0976380429f848b23fa04fc1188cf28233045c0f7903717c2424c8fb877f00561a9c2a2806b00e210d42188573130e38e41018e20822f046438b8701065e347c04788ef120a24bc4a1811705ba1ab4423863701ce25ea08cc96b1322023c221892e822f256c07ed0c520da01b4038806f0a0e23bc4828697094903960b184bb0d7e344c25e82db016a03d2059ce231c8616ac71d408985220a7a03ec99700b7086489740298c96451c40540118afa1b2c02d808902da10fc2be805b0d960474014807d0042026c00e8e5d0062245c0b685ef011218dc19b80410c8636345cb86cf106e21043d387b900222f5c67a8b5e80231b2c08e802900fa008429380e5002100a604486370096008403e805b013602cc575833d00822c24014829481670224025805b087e2bca044c04b01362bfc02d857d0d9605b4010807d01120084365805b00fa047404d857d003a3974018891701fa134c79e91530c86224c22e86250c561944110811701662f0408c8b8910462cfa08cc07d0042149c008811d0d96039208bcbb7170e208c59d403188c611840178089006103f608e807d0bde026c2be86cb003a3634367883d102e30fc59e80fd239a2a1207ec11d004201f404d86cb0a4e004462480e580521c3203ec09b00fa313404d807d18e2016c3c58d1f0afa18dc01a80958bde039203ec05b00fa025407e85f10bde29fa04ac05b01362fec03e833f0bde133c3698837012a21043dc8d1f123a1e9c317809b00962bfc6188b4280fb025402d809b009601f45f78b39022e2e143958a80822f134c04d8b39201221043dc88350f3a20dc3d386b5186e045c61c81011709045e66089af170901f608b85ef00f9045e02d857d006901f604a8d1f00fa0dea04ac05b0136047404a8ba7013604745e0857d01fa17bc01a409580b6047436587871a3e026c5dc8bc518e22eac31b85ef1239016e04a811700b6026c08e8bc1023a03c45e641178136045c010405b823a016c04a809b0042012c5708bb711f204645e78bc314ca03f204ac021012a026c08bc11700ae008208bce5d0231040616e9003214a304c3c2409580b6026c04a85f1020207345418901106e1f8c04d85f11a3e1aa41ec811705ba203c2c292651501045e04d85f114a904062f485f10bb2347c3548637020203c46389107106e045c4b9880e822f0b7452b4101951e18dc68f86cb0d52)) (q (ReplayFast.packedGroup 6 0x1a400887b701220b9c0178201008233ec018801116aa190c11685730b42189425d85cd0baa1b3c42087b9106a1e7441b87a7002232f45ce8be302022d9a020c06900221edc67d85730d962824018c6510061001e3db82f700d2004467d80910d9603d409583af011e01043868cc10cb6449c30383551cde075c2e68171000e02dc29f8fe08083023c27b8643050a0104143824c806300840088cbd173a2f8c334920b05ba0fea012cb15080232f2010c01100d22ae2008c7b70022011c23086a100e600940108643026a00c2023c0110afa03540788c470041004601287b7002200840e487a100b201cc3db811d01062c9c0238a60810701643db80250c8601cc5a186b50d9e20dc42087a7186501663db8021002204742be80f10136016428c808307fe0b7409b80bb0d9d016604d87b70042009400881c90f421edc08e8bcd05ba1aa40a0883900b2006204dc7b70042009400881c90afa026c5908b8d02aa295a04dc7b7004200442be80f1013602ec36786b5164502ee0868523031a20dc077829302b9026e3db80838042009400881c90f410106054804080970e5c81c91268077142c267803a804b0354012804b0136020a012c0250a961edc0084025804a2c3c05d8083804a020c06ac77d0049020e2be80f10a4613e449940478be215f415186b501aa03c408e80110042011c2918ef30d9e20dc42088130f72035c02b805d0b22047c0a383410b2a020c0968304828f2b4c18883051799047e151892306822bba06bc57d0be21ad406a82a301e2047400880210d9e20dc40987a7106a1e7442087b9008e190c0ab816505460bdc731828901ae3cfc7a782af0532047c27c8e61028e3d3477a80d907a606648508f4881af0a8c491815f0c6e0a2a023c6b50be20a8c08e80210022148c77986cf10821ee441a879d106e1f8c3d3881301aa07940518e630d4a0a4c023864302b6248c0af8d211bca035c2aa84bf121603dc5b581591a01057e5c58cf51781056e2918ef30dce0a8c73182890d6a1b3c41a879d05ee0ab40f6820b02b63e5c0a2910f060e34ea0adce6305260a640ad415d9ca61582023c2a31cc60a2417b828313b20ab40f6820d0416040c6cc8299008e38fa0aac887106e0a8c010801101e203545c587e3102605540ab8b8f01de035c14980f702b715840acce531e45055e276801282ab29742f4845482570084095404d85460134661414d822a022446b400d8056003200bcbed14762b143558019192a14440a685211de6331431880171ff5053651d801917da01845d281530f4a1edc5b741439f823ef42808ed880a70bdc029890b0b762dac2978f8c828306d4367412d84ce09bc57d40f18d9600d400a8091004217bc00880f10c36026c096836902823f0c0868e3f0e9a37347a98e6305220acc7eb8f350402086a0a0c1e1006904de35a8b2a825b0244010811b01220044010852309e245ac0c6877f0ab5024604880150d9602f4096812b0a4e046c83a91d90d9e20dc3d38b67180e0632096c01517c5024600a8be3002a1b2c05e8b67012233ec35a86cf10821ee458a8c0b1571024600a86cb017a04ac0868b6719f60bdc8f6836918ee1b2c01a84d118a60cec7eb8091135e2e72095c03316cd02f62ea80bc8233110401a4117867e00d207ac1151c2100ce151802117c60a8c010803315721cac5ce40338546008407a85d5022e28cc00286690ae60a8c660865b0cfa32a401981bf0f5232440eb8f20822f0a8c0108cb881eb1ad415180210d9e21043dc80f513de33ec18240f58d6a0a8c01086cf106e1e9c55c8cb904de32f4660822120062e72038c1f500e102de24089be810304fc3a68cb4806b03d401a80810e060b4427d86e30d7a30a2040c7b7002a2ecc08b80350d7a07ac05b8081184a1aac53f8b37185a09bc31890b11705020608b8081228600d2059d25f0f7202ca05bc0b71a3d045e07a8c2882171aac31c81fe81eb16843db8a7f166e07d43db80e50069020653f8081006a1bf48e08c2d002a03d41378bb281eb020432680150f6e24b461286ab0c9e18bc07a8bfb1706421c287801881eb00545d940818c7a020205bc03f0069020600a828302161edc00a8035125a02da01ac081185e1edc01a4079809e03d203bc07700f24582088c6e90a5e1f4417a81670edd04263748511101d03f656281e5197d03d63cc88a10b3215bc4f14053814e324c07a81d2809f014c02780fd0c9a253c7f6827d21da19ec0ee878280a7013c7f68405080602643c1404f8c1a014c08481110ce619ec4a7804f239e392a088c0090c1a008c084852b1a7d014e029856f04da3b0c4f188f481fb00543068f4481eb13d416b40f18c7a1edc193802080173b6c654804b161d000e001800a81d7000c49c40c780061e6a05fcc81196628ec0618ba4812b484c5f2408397c6294c5e6407d92fe45f203dc6ab0d5a2d2a03ac2730df2450a022c7010bc501060558868803300cc65184ef154e2d6c0198ca3003230641688d8300f900ce0348c9b006601145ea403380d2326c36580191832010463480a30221006603a8c9b00660e7400a8bd5008231a400c88ed16b5006603a8c9b154e00cc65185fb00321b4c41b8813073a0a8c35a80d50022008462288491dd231a45528b0680eb00cc0348ca2806700cc35e81eb00f613ec03a407b8066) (ReplayFast.packedGroup 6 0xbdc0568009030a001c0238027021a001c03086ad17a600445f8811880c30b7468b811080530bdc0568009000e008c15a8027818a0a0c24f4023804600c2004c04300521df401480190012009c5e98137023a033c0038157109a1fa4018802508b2054c3368189017e03448cf83df066e047c25f87e480530064004802717a6001c056802902ae0474019817f004900a6004802717a6072402c8d1f000e022c06782dd108e4314086818d02a2037401940278c920182004c0091f16347c02c80d5000e002c01880690d5a099c0138cc100320884374823b18de03f2013c0690016347c02c800901aa04d40148137019e009a014c0310d5a002c0039147005200943d98109003100a68a389b100d2055486d40238a1a0062004c02300d2002c012804700621ab402c8267000e033c02183870076002407e823e804701a4023800b00621464011813700b2033c073810a8047024c322802315ee26f41b04007800e00a431d800a805300a402340078052001c023804f00a101860498078809f18dc09b804f0ba100a60938061060600a409b82b5002d018601481370c72002a014c127001200a44d880150f6e006402c802500c200cc0838042805331ac01480df030100a6003809b0051049e00380508137002402840078c66011c317809b0c6204dc0968127000d04b63318180800f310c00389e2824f15b41368229027902be4b48c92811f00cc039c2cd000901763568030807b356c0b88f12803b02bc01f88ed002a02b4067803f024e04dc05780150d5641d42eb8a0702ae047400e803d025a01cc37b81410f720174605808e827b092c201862a803b049c01f80d7003a02da07dc11501f5049e08a803f01f7024c31440ef8e124192057c485022a117c26d80ef1ca223b40be80af0c0e049a077c03f09b6420c09e80ef158e0402077c03f027a060c01f84db2106055c09b81350ace03d409e80b701de03ec00c83370dd222da077c4db210600fc09b81350ace03d409e80b708be2b1c0778337221903be2c7881b0f7201a4005805900c2436a057c115015e136c00c86e9007e117c772815723720cdc8d8813d01ea03bc56381010296024c093414b826e052c09a412789b646e41ae88ed08be0e3c4578e50815f136c01f845f23720d748d88e2911da0f14309895f0f261b0c57681270a8a48c405741898d5a020a0c2c08b031218dc0c28136831314a4023408b8a120064293804300b2022c374803100d2002c35680e703fd022e04580e78efa02b2045c08b00321ba4293850901ce00c405d91fe81cf142400c86e90a4e039c5e986fd0efa215401941858c7618cc00580e700a1022e02182dd00b1020e286894c8043020c045826f0041060e07e800a8303002c31a805082ff054c088401d860600720bdc16b00d105e674185011d4d05d601d852f008101de285850f00ed00d61e0803482e70ea401a4171875600d20b7c3b5006905b61df803482d717cc01a4169888a00d20b3c3bd0069058e263803482bf133401a415d85ba304a0adc5e1043d044637591ca8197142c065811082b31edc0564157804a144400c4155802a01820a3cfa11da614047d24141887e00d2039c08b00ee26d4039404d807601644da8024800b00140264137800a32fa00bc005002d03f600280fc817f001405f4113800a044a030c00500c104d60028cc2825b0014557412b800a0e8a08fc00503c5047600288148203001413c40f1800a076a077c00506a5035e002825c81ab00142bc40cf800a3252062c00504d502ee00291f4816f001458940ad800a3fca04dc005039d024e0028998812300145ab408f800a2f6a045c005177d020e0028c5680ef00146254073800a283a038c005169d01a60028ac480bb00145864059800a2fb2028c0051989011e0028c5a808700145d24041800a325a01dc005196500ce0028b6e80630014640402f800a2b2a012c005147500860028a8a803f001454c4011800a31f2005c0051639001e32583511fd5001603480210022001465c9219106a1e745ce80070efa2d9c0fa91c9006e0b3467d40078f6e01a4002802100222d9c65c807100650016005800500d200443db8091003e00943528523000e0a9c0b18e7310fd00967318024800f01a4003800b00221edc048801f09f20312012c00b0009007e0348007001600443db8091003e0d5402e838f015a001404980a31cc6347c2e78ed50baa11ea00fc00b00d200443db809100a201a4008800b0f6e1b2c05b8d1f16aa0244002801f1982196c3038426803f002c056800700d2004402e80931daa3752005c00700d200443db809100421b2c07a800b004a02dc4c98837107a1fec393802f1b361944893801e805f347c1ef801902e2140a012c0690f6e009400885610121009600580cf0a9206bc03487b71bd604ac0868f22801701a400887b7012219042b98077000e002c29084e11caa04ac045818e8017001c03480110f6e024407a80250022002a012c641000e1b0c03480110f6e02441c781750ca20d540108993107a1c9c00fc6690049001e03480110f6e02441ce8021000e00bc07a913100622e745b38ca918ee221c41b87fb003e006401d881d02a628ca00fc7fb0fc6133c1f58011003214c401d801f243628cc0218153068900c603480110f6e024400381fb197900be0568007800e))) (q (q (ReplayFast.packedGroup 6 0x248c00885bb02be001c2758db0802f001400485a1002e18543809113000a002467d8f35002200fc48586b70b76058c2d081050ace05ac68f8923022e115c23687e7100e1f2440b858d006a08341bc4017800a3cd467d800902d600fc1af8923020a045c7e48f171f8500260028cfb1e6a00442dd80090c1218445b580171216007468f803703ea007c5918b2b16da1bac16e85530165007e002860916d63cd401b81f50daa275c2738611003e44d405883890129007e002860916d63cd401b81f509ce18447cd8b2b04de2db200bc005002216ec01f8923098213f4004860916d63cd443f80e523ce07d411e8f0a8013001473d890b002216ec004803f09fa248c2608fce801300140048d8316d5004e1349250802301ac002400d954614bc558400b8a7e00543db892323ce242c2dd815f062614bc76f87e302a620247c78b7a800f001c002809f1a82001401f874d014a02a4032800b09d62c7c0088013001a04c4254400d800a13ac38d86bf0f6e0f9c14e92310966223c1c8800c80230014054871b20a500363db801505ee16ec44089cd0001002e05580a90a92001400580a9007e1d343db801505ee156c006813123ae004c2dd801120720682009c7b7002a0bdc514892323ce057c4bc85511e1500463db801505ee16ec0538873143500360058065015202943db8149025e00ac509400b800a02e4054800b007e1b5c09f84fb1186003414e813f0f6e04e43a6801505ee1a948c092310022220400982a91b1210944d580011dae3c1c75081f10819004e3db89d4802300543db808123cd003600288c30f6e04e436b84bf01a61d3400a80ab01520bdc0d5903922060e64742839323021804302840b062e0064008807b001a16ec4918cfb1216479c4b080ca80231edc00a82f705523a9420d85011c0a000447381791c9e0484760400b80160a82006c881028e26744e2826f13a5002e002835f23d600543db8131009204fc03382bf205e02ac4618d3713ae0e640298018801333ec2ee8f34800f0b44002c00501f6002c02381370c6e002401280230076055c003811d0d56033c0218005003a0104423906d21920062004c005014604dc0bd8007001a001400e8013003205d429f800b00221edc00482f701e23f6c7f2864920720d648c58616801b001400e8013003205d400580770dd2001c00881370d5602dc3db800d0226040441780410fde116c018849a802700bc00b800b000a004c01040178012033c00580d7000e007c09b86ab001a03540628157203d002e002801d004e00640ba853f01ea149400880070f6e002c327800905ee3f6c81583f12072449c386400b800a007407a87b7002e009c00381370202002c31c8041005200c60b1803a8053001400e8113004e00640ba86e9002e055c00881370d56203c02087ed119d009e014802f004e193c003800501ea149400e803112da3784046814c8053001c014403180220024163861b1fb900be04e8004804f001408a8bcb09e203d43db8017003a036c05e8393042e004400380c50c36028200bc017005e009c00c402f980a0012013c005003a05d429f802701ea0024008800701d2012c7ed80298f6e0bda013c641000e202a009c10f22d63c8c552877f0ac10046009800b000a004408d8e5d0a4e02241868b2f002200146e8800700121edc17b8023180a454c078802902e6009a014c32f1ba2021c456811b1cba02241868ee50a4e05941ba8469013219ec0b88d991b5234646d380cd21fe04ec453803d1a6636ec0cc80d9043a1d4407f4027800a374404388ad02e23702011c011002f307c0024013800a004408d822d1cba005c655800d800a218408d8e5d0a4e004c8cc8193012e02a4042800d2125005e00280f500ad00460088047002e008c00380cf026e1aac027800500122da402640238022008600f8007023a035c0ab8005004223b40564021800e033c09b86ab0176407a00fc00700b1005e00880250016011c0c1800700b204dc355905d047e099c0344011800e005c09b400982b2001e563800580d2001400385e1026a00242f681370022007c0104007800e00c435680690022002c01180270009001e0048015000e049400f803300d201cc0044007803e00cc03480110016001409b800702b604d2003c011030600c43568069000a002c1348023000e033c02182df0ae609840088183026e1944011800723f2047c81e4027819e01b40214021802a08d44f990ce802301a400482c1000a002401083fd026e17b40088031008e047c28c80310012001c1669033019e010c02f80248043023c004401180ba00440038043004a00c406782e1004e008400c40278012010c008802505c2033c0ab8015000e0f7c50b803b108e41b400c8093006200240218015000e030c86480f700820b3404a8389053a0d2419a4011a0660022002c051002201a4004801506060b0411a829b137a04dc14480cf004e044c0028029026500160038135000a17740388091005e04ac0e840298c0e03e2013c009002a13a418182c1046a433c099838900aa04a4077401f85820022008c2cd0013002402880310022009400f80588043054c041401f85ca001c06785830f661edc05687b100d100463be804300b200cc01480271a3e0b740568009021a3c8c0a880dd0f4e1ecc18280210a3200440ae801e804f) (ReplayFast.packedGroup 5 0x3c1c7cb8fb901c20324128841d018d002e002800320de0bdc00285a10006002c2738e7b003600741038001001200447dc8fb321963ed41c683cd22da10a46d48fad00721534638806f06820514264400b800a39f4273906f0d7e122c1038001001244d433080b512fe0e342178fb31f623ed47cb89490a9a033412881230346424c76b4003800a16840048025004e44bc68e80030cc225fc21a84330939000e0028027225e00942d08207000200240088023226e002c03e84310a8e3ee47d98fb1224a0654783825f0b4e108c7d680031f6e0f346d4400b800a16840128027004644dc8978009001603b40bb8ed71f623ed428080188017009401380230b42081c00080090052169c0058fb31d42123c7da400b800a081c000825f226e44bc008897f05f644940ca81ad0032050c0058fcd1fa63f2c78683cd0846000c209400b801a002a014cea91faa123c7e84023800a44bc2d082070002002400890cb02ee01f40114025800a168401284fd000a0024008912f1a3a1984646897f086a00aa012c005001200440128027225e00a40bb802b19190096002802509fa00a60028009002244bc03e8c5d191900960088025004e323401485510aa63f32014cf11000a34742d08207000200242d38f0f079a1074014802b9f6a15347d94029800a44bc78d82fb050e06544908e8f01d63562013c4fd0009009600285a1040e00040089255191a13f400080b10a9e3c242d58f10804700040589255091e3a8a010c1711f5d007e003816f1b51003600681f5015d005e17b801380b60012004c00500b60022005c95716c500263db8005001201d40028013001600243c88f3516d6005c4838283226a025492680e50646018a00bcf350026275c0c34013800a00fc49180090f223cd400885bb000e300486a860f002613f4141890b13ae130400082131f9d004e00282730df23b1a005c00900264934600829b1d860d940054013800a00243c88f35050627640098d9680170014004879100450026002803f000a3cd467d800902d6248c08b801f121600442dd81631a3e49943f38807117627643f188090fc241b40108fc31f7e1b6400b864f203a002c8f34017800a005c5b5800f0012008e00885bb028205a462c400b82c600446818095003200b40b0800a8043001479a8cfb001205ac4918117003e242c00885bb02c6347c93287e7100e22ec4ec92130fc620243f0906d002e2dac35e800706d242648a7864f0b9e00848f391dd0032058c008800b81e6002a010c005021a407436c814e803f00140048cfb002216ec00e892302be045c00f84eb1f7e348c84c81711f89007e0028009003a)) (q (ReplayFast.packedGroup 3 0x400d8fad003201fc88789830041006e2248009003d0066002800f158600240038da9002a059c0b681711f663edc7d783591d0a443c8f2400d800a11240048007001a36a2005c005001211240038da900163ebc00c800d82ce0302005c4490012001c0b88da8800700242d08003000e11246d4800d0016006678b816f1f59003600184490b42081c0008009001a3ee486585a71c923edc00c87830c29006689d8004801b00142d0800b086644ec330400b8012001c0108da8800700142d08207000200240088003091641bc73e800b20fa00348a690cb071a1512006c5a1001202d40ca81af03660c1c3308ed71d42) (ReplayFast.packedGroup 2 0x505a245d400b80050002000c004801119d633b40038207001600fc00984fd10fe347c794800d02060ce40a2400d95562b0c535899f1566038c882400b800a01140004007800a360c000c1d9000a0034005800f089200240038da9002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27426 : (runProg 6 (evenMask 217) (s27426,get4 s27426 0) p27426).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6523 := (m.poolC false [23, 46] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h28 h40 h63 h64 h76 h80 h82 h84 h87 h90 h93 h94 h104 h109 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27426 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3752,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z964 u84 84) u87 87),Z5000,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1956,Z5665,Z1956,Z1956⟩,⟨Z2694,Z6925,Z2694,Z2694⟩⟩,⟨⟨Z269,Z4096,Z269,Z269⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5138 u84 84),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R Z2183 u122 122),(R (R Z5788 u63 63) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z2927 u104 104),Z7157,(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4462,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1614,Z5274,Z1614,Z1614⟩,⟨Z2310,Z6723,Z2310,Z2310⟩,⟨(R u126 Z3301 126),(R (R Z7434 u28 28) u80 80),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z677,Z4700,Z677,Z677⟩,⟨(R Z1787 u3 3),(R Z5530 u93 93),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2563,Z6809,Z2563,Z2563⟩,⟨Z3495,Z7605,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R Z5029 u109 109),Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z5695,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2761 117),Z6965,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4162 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R Z5163 u84 84),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2217,(R (R (R Z5836 u63 63) u109 109) u127 127),Z2217,Z2217⟩,⟨(R u121 Z2961 121),(R Z7248 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R Z4523 u109 109),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R u1 Z1672 1),(R Z5421 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2388 126),Z6745,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3327,(R Z7471 u80 80),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z719 7),(R Z4908 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1820,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1820,Z1820⟩,⟨Z2613,Z6835,Z2613,Z2613⟩,⟨Z3575,Z7699,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3864,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1105,(R Z5062 u84 84),Z1105,Z1105⟩,⟨(R u40 Z2042 40),(R (R Z5724 u63 63) u127 127),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7031,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4234,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u90 Z1421 90),(R Z5190 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2243,Z5866,Z2243,Z2243⟩,⟨(R u121 Z3048 121),(R (R Z7297 u28 28) u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4586 u63 63) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1729,Z5461,Z1729,Z1729⟩,⟨(R Z2449 u109 109),(R Z6764 u80 80),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3380,(R (R Z7524 u28 28) u82 82),Z3380,Z3380⟩⟩,⟨⟨Z778,(R (R Z4936 u63 63) u127 127),Z778,Z778⟩,⟨Z1842,(R (R Z5607 u63 63) u127 127),Z1842,Z1842⟩,⟨Z2651,Z6854,Z2651,Z2651⟩,⟨Z3642,(R Z7745 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3935,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u7 Z1149 7),(R Z5116 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),Z5758,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z7086 u82 82),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4367 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1510 62),Z5238,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2273,(R Z6409 u28 28),Z2273,Z2273⟩,⟨(R Z3119 u122 122),Z7367,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4652,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1755,Z5492,Z1755,Z1755⟩,⟨(R (R Z2505 u80 80) u104 104),(R Z6787 u80 80),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3441,(R Z7578 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z859 u82 82),(R (R (R Z4978 u63 63) u93 93) u127 127),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1893,Z5640,Z1893,Z1893⟩,⟨Z2673,Z6881,Z2673,Z2673⟩,⟨Z3707,Z7791,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z969 u87 87),(R Z5004 u109 109),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z1971 u104 104),(R (R Z5671 u63 63) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2700,Z6931,Z2700,Z2700⟩⟩,⟨⟨Z290,(R (R Z4118 u63 63) u127 127),Z290,Z290⟩,⟨Z1235,(R Z5145 u84 84),Z1235,Z1235⟩,⟨(R Z2188 u122 122),Z5799,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z2938 57),Z7185,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u90 Z476 90),Z4470,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5293,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2348,Z6729,Z2348,Z2348⟩,⟨(R u126 Z3305 126),(R (R Z7446 u28 28) u80 80),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z696,(R (R Z4708 u63 63) u127 127),Z696,Z696⟩,⟨Z1793,(R Z5537 u93 93),Z1793,Z1793⟩,⟨Z2581,Z6814,Z2581,Z2581⟩,⟨Z3505,Z7616,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1056 117),Z5037,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1997 7),(R (R Z5701 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6983,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4172 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1358,(R Z5172 u84 84),Z1358,Z1358⟩,⟨Z2223,(R (R Z5842 u63 63) u127 127),Z2223,Z2223⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7256 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z526 76),Z4534,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u65 Z1695 65),Z5438,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2394 126),(R Z6750 u82 82),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3337,(R Z7490 u82 82),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z725 7),(R Z4919 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u40 Z1824 40),Z5589,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2623,(R Z6839 u28 28),Z2623,Z2623⟩,⟨Z3593,Z7716,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1126 u94 94),(R Z5071 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u40 Z2049 40),Z5733,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u126 Z2813 126),Z7050,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4252 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1427,Z5209,Z1427,Z1427⟩,⟨Z2248,Z6001,Z2248,Z2248⟩,⟨(R Z3069 u127 127),(R (R Z7310 u28 28) u82 82),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4598,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1739,Z5466,Z1739,Z1739⟩,⟨(R (R Z2453 u109 109) u127 127),Z6770,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3386,(R Z7531 u82 82),Z3386,Z3386⟩⟩,⟨⟨(R Z784 u12 12),Z4956,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1852,Z5614,Z1852,Z1852⟩,⟨Z2660,Z6859,Z2660,Z2660⟩,⟨Z3656,(R Z7752 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z194,Z3967,Z194,Z194⟩,⟨Z1195,(R Z5121 u84 84),Z1195,Z1195⟩,⟨Z2136,(R (R (R Z5767 u63 63) u109 109) u127 127),Z2136,Z2136⟩,⟨(R u40 Z2894 40),Z7111,(R u40 Z2894 40),(R u40 Z2894 40)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4402 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1553,(R (R Z5246 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u76 Z2277 76),Z6523,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7377,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z654,(R (R Z4670 u63 63) u127 127),Z654,Z654⟩,⟨Z1759,Z5500,Z1759,Z1759⟩,⟨(R u57 Z2522 57),(R Z6793 u82 82),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3449,Z7586,Z3449,Z3449⟩⟩,⟨⟨Z887,Z4982,Z887,Z887⟩,⟨(R Z1919 u109 109),Z5650,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2677,(R Z6891 u28 28),Z2677,Z2677⟩,⟨Z3713,Z7799,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3775,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z976,(R (R Z5011 u63 63) u127 127),Z976,Z976⟩,⟨Z1975,(R (R Z5679 u63 63) u127 127),Z1975,Z1975⟩,⟨Z2709,(R Z6937 u80 80),Z2709,Z2709⟩⟩,⟨⟨Z294,(R Z4132 u84 84),Z294,Z294⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5150 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2198,(R (R Z5806 u63 63) u127 127),Z2198,Z2198⟩,⟨(R u57 Z2942 57),(R Z7195 u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4486,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5300,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u62 Z2358 62),(R Z6733 u80 80),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3318,(R (R Z7452 u28 28) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4727 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1805,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1805,Z1805⟩,⟨Z2586,Z6822,Z2586,Z2586⟩,⟨Z3528,Z7634,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3840,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1079,Z5044,Z1079,Z1079⟩,⟨(R u71 Z2021 71),Z5708,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2783 62),(R Z6997 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4184 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1365 u28 28),(R (R (R Z5177 u63 63) u84 84) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2233,(R (R Z5851 u63 63) u127 127),Z2233,Z2233⟩,⟨(R u57 Z3020 57),Z7263,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4552 u63 63) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1703 65),Z5448,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2403,(R Z6754 u28 28),Z2403,Z2403⟩,⟨Z3353,(R Z7499 u82 82),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z748 71),Z4924,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u40 Z1829 40),Z5596,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2637,(R Z6844 u28 28),Z2637,Z2637⟩,⟨Z3614,(R Z7735 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u40 Z2055 40),Z5741,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z2825,Z7059,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z363 71),Z4332,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5224 u93 93),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2256,(R Z6047 u82 82),Z2256,Z2256⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7333 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z599,(R (R Z4618 u63 63) u127 127),Z599,Z599⟩,⟨Z1744,(R (R Z5472 u63 63) u127 127),Z1744,Z1744⟩,⟨(R u40 Z2463 40),Z6776,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3415,(R Z7539 u82 82),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z823 1),Z4961,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1859,(R (R Z5624 u63 63) u127 127),Z1859,Z1859⟩,⟨Z2664,Z6863,Z2664,Z2664⟩,⟨Z3670,(R Z7765 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4066 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1203,(R Z5127 u84 84),Z1203,Z1203⟩,⟨Z2160,(R (R Z5773 u63 63) u127 127),Z2160,Z2160⟩,⟨Z2908,(R Z7133 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4420 u63 63) u93 93) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1558,Z5256,Z1558,Z1558⟩,⟨(R u76 Z2281 76),Z6714,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u62 Z3191 62),(R (R Z7398 u80 80) u82 82),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z658,Z4676,Z658,Z658⟩,⟨Z1763,(R Z5509 u93 93),Z1763,Z1763⟩,⟨(R u121 Z2542 121),(R Z6799 u82 82),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3458,(R Z7591 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z922,Z4986,Z922,Z922⟩,⟨Z1931,(R Z5655 u109 109),Z1931,Z1931⟩,⟨Z2681,Z6914,Z2681,Z2681⟩,⟨Z3722,Z7827,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3782,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z983,(R (R Z5020 u63 63) u127 127),Z983,Z983⟩,⟨(R u40 (R u7 Z1984 7) 40),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R Z2717 u84 84),(R Z6951 u82 82),(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨Z298,(R Z4144 u84 84),Z298,Z298⟩,⟨(R u90 Z1317 90),(R Z5155 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2209,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2209,Z2209⟩,⟨(R u57 Z2948 57),Z7220,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z484,(R (R Z4510 u63 63) u127 127),Z484,Z484⟩,⟨(R u1 Z1663 1),Z5310,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2365 62),Z6739,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3322,(R Z7459 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4732 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1816,(R Z5572 u93 93),Z1816,Z1816⟩,⟨(R (R Z2608 u82 82) u122 122),Z6830,(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,⟨Z3547,(R Z7690 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1088,(R (R Z5055 u63 63) u127 127),Z1088,Z1088⟩,⟨(R u40 Z2035 40),Z5714,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u62 Z2790 62),Z7016,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z334,Z4196,Z334,Z334⟩,⟨Z1386,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1386,Z1386⟩,⟨Z2239,(R (R Z5856 u63 63) u127 127),Z2239,Z2239⟩,⟨(R u57 Z3033 57),Z7276,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z581 76),Z4566,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1714,Z5454,Z1714,Z1714⟩,⟨(R Z2427 u63 63),Z6758,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3372,(R Z7515 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z761,Z4928,Z761,Z761⟩,⟨Z1834,Z5601,Z1834,Z1834⟩,⟨Z2645,Z6849,Z2645,Z2645⟩,⟨Z3619,(R Z7740 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3903 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5106 u84 84) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),(R (R Z5751 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2850 u63 63),(R Z7069 u80 80),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4344,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1470,(R (R (R Z5234 u63 63) u93 93) u127 127),Z1470,Z1470⟩,⟨Z2269,Z6067,Z2269,Z2269⟩,⟨Z3114,(R Z7354 u28 28),Z3114,Z3114⟩⟩,⟨⟨Z625,(R (R (R Z4646 u63 63) u109 109) u127 127),Z625,Z625⟩,⟨Z1751,(R (R Z5480 u63 63) u127 127),Z1751,Z1751⟩,⟨Z2486,(R (R Z6783 u28 28) u80 80),Z2486,Z2486⟩,⟨Z3425,(R Z7549 u82 82),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z851 65),(R Z4967 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1868,Z5635,Z1868,Z1868⟩,⟨Z2668,Z6871,Z2668,Z2668⟩,⟨Z3690,Z7778,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4086,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1222,(R Z5133 u84 84),Z1222,Z1222⟩,⟨Z2171,Z5780,Z2171,Z2171⟩,⟨Z2917,Z7152,Z2917,Z2917⟩⟩,⟨⟨Z458,Z4436,Z458,Z458⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z5262,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u76 Z2286 76),Z6718,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3201 126),(R Z7412 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z666,Z4688,Z666,Z666⟩,⟨Z1770,(R Z5519 u93 93),Z1770,Z1770⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6804 u82 82),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3472,(R Z7596 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z932,Z4993,Z932,Z932⟩,⟨(R u40 Z1940 40),Z5661,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2685,Z6920,Z2685,Z2685⟩,⟨Z3733,Z7837,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3754,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5001 u63 63) u127 127),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1957,Z5666,Z1957,Z1957⟩,⟨Z2695,Z6926,Z2695,Z2695⟩⟩,⟨⟨Z270,Z4098,Z270,Z270⟩,⟨(R (R Z1230 u84 84) u87 87),(R Z5139 u84 84),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨(R Z2185 u122 122),(R (R (R Z5795 u63 63) u109 109) u127 127),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z2928 u104 104),(R Z7178 u28 28),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4466 u63 63) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1620,(R (R Z5276 u63 63) u127 127),Z1620,Z1620⟩,⟨Z2316,Z6724,Z2316,Z2316⟩,⟨(R u126 Z3302 126),(R Z7437 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z683,Z4704,Z683,Z683⟩,⟨(R Z1788 u3 3),(R (R (R Z5531 u63 63) u93 93) u127 127),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2566,Z6810,Z2566,Z2566⟩,⟨Z3498,Z7610,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3824,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1044,(R Z5030 u109 109),Z1044,Z1044⟩,⟨(R u7 Z1993 7),Z5696,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2764 117),Z6968,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4166 u84 84),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1341,(R (R (R Z5164 u63 63) u84 84) u127 127),Z1341,Z1341⟩,⟨Z2220,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2220,Z2220⟩,⟨(R u121 Z2962 121),(R Z7250 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z4526,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R u65 Z1689 65),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2390 126),Z6746,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3328,(R Z7472 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4913 u84 84) u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1821,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1821,Z1821⟩,⟨Z2616,Z6836,Z2616,Z2616⟩,⟨Z3579,Z7701,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1118,(R Z5067 u84 84),Z1118,Z1118⟩,⟨(R u40 Z2044 40),(R Z5726 u109 109),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7035,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4242,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2244,(R (R Z5868 u63 63) u127 127),Z2244,Z2244⟩,⟨(R u121 Z3058 121),(R Z7298 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4587 u63 63) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1734,(R (R Z5463 u63 63) u127 127),Z1734,Z1734⟩,⟨(R (R Z2450 u109 109) u127 127),Z6766,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3382,(R (R Z7528 u28 28) u82 82),Z3382,Z3382⟩⟩,⟨⟨(R Z779 u12 12),(R Z4952 u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1846,Z5608,Z1846,Z1846⟩,⟨Z2655,Z6855,Z2655,Z2655⟩,⟨Z3644,(R Z7746 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u12 12),Z3939,(R (R Z166 u3 3) u12 12),(R (R Z166 u3 3) u12 12)⟩,⟨Z1182,(R Z5117 u84 84),Z1182,Z1182⟩,⟨(R u121 Z2119 121),Z5759,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2878,(R Z7088 u82 82),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4368 u63 63) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u62 Z1515 62),(R Z5239 u109 109),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2274,(R Z6411 u28 28),Z2274,Z2274⟩,⟨(R Z3120 u122 122),Z7368,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4654,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1756,(R (R Z5493 u63 63) u127 127),Z1756,Z1756⟩,⟨(R (R Z2506 u80 80) u104 104),(R Z6789 u80 80),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3443,Z7581,Z3443,Z3443⟩⟩,⟨⟨Z868,Z4979,Z868,Z868⟩,⟨(R Z1894 u53 53),(R (R Z5642 u63 63) u127 127),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2674,Z6882,Z2674,Z2674⟩,⟨Z3708,Z7792,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3760,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z971,Z5005,Z971,Z971⟩,⟨(R Z1972 u104 104),Z5673,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2703,(R (R Z6932 u80 80) u82 82),Z2703,Z2703⟩⟩,⟨⟨Z291,(R (R Z4119 u63 63) u127 127),Z291,Z291⟩,⟨(R u57 Z1248 57),(R Z5146 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,Z5800,Z2189,Z2189⟩,⟨(R u57 Z2939 57),(R Z7189 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z477 76),Z4472,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1637,Z5295,Z1637,Z1637⟩,⟨(R u62 Z2351 62),Z6730,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3306 126),(R (R Z7449 u28 28) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4722,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1794,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1794,Z1794⟩,⟨Z2582,Z6815,Z2582,Z2582⟩,⟨Z3515,Z7628,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1070 u87 87) u93 93),Z5040,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u71 Z2016 71),Z5705,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6992 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4178 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1361,(R Z5173 u84 84),Z1361,Z1361⟩,⟨Z2224,Z5844,Z2224,Z2224⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7258,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z529 76),Z4542,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u65 Z1698 65),(R (R Z5442 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2396 u109 109),Z6751,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3339,(R (R Z7491 u28 28) u82 82),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u40 Z1825 40),Z5591,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2632,(R Z6840 u28 28),Z2632,Z2632⟩,⟨Z3595,Z7728,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R (R Z5072 u63 63) u84 84) u127 127),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u40 Z2052 40),Z5736,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u126 Z2815 126),(R Z7054 u82 82),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4316 u93 93),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u76 Z1430 76),Z5220,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2250,Z6003,Z2250,Z2250⟩,⟨Z3071,(R Z7322 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z596 76),Z4602,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1740,Z5467,Z1740,Z1740⟩,⟨Z2454,Z6771,Z2454,Z2454⟩,⟨Z3388,(R Z7532 u82 82),Z3388,Z3388⟩⟩,⟨⟨Z811,(R Z4958 u109 109),Z811,Z811⟩,⟨Z1853,Z5615,Z1853,Z1853⟩,⟨Z2661,Z6860,Z2661,Z2661⟩,⟨Z3661,(R Z7756 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z3971 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1197,(R Z5122 u84 84),Z1197,Z1197⟩,⟨Z2151,Z5768,Z2151,Z2151⟩,⟨(R u40 Z2897 40),Z7121,(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4410 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1554,Z5251,Z1554,Z1554⟩,⟨(R u76 Z2278 76),(R Z6533 u28 28),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7380,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z655,(R (R Z4671 u63 63) u127 127),Z655,Z655⟩,⟨Z1760,(R (R Z5502 u63 63) u127 127),Z1760,Z1760⟩,⟨(R u121 Z2535 121),(R Z6795 u82 82),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3451,(R Z7588 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R Z888 u26 26),(R Z4983 u109 109),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1924,(R (R Z5651 u63 63) u127 127),Z1924,Z1924⟩,⟨Z2678,Z6892,Z2678,Z2678⟩,⟨Z3716,Z7800,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3776,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z977,(R Z5013 u109 109),Z977,Z977⟩,⟨(R Z1976 u104 104),(R Z5681 u109 109),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2714 u84 84),(R Z6939 u80 80),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨Z295,(R (R Z4134 u84 84) u93 93),Z295,Z295⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5151 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2204,(R (R Z5810 u63 63) u127 127),Z2204,Z2204⟩,⟨(R u57 Z2943 57),(R Z7208 u82 82),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4490,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5301,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u62 Z2360 62),Z6735,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3319,(R Z7454 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z4728 u63 63) u127 127),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1813,(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),Z1813,Z1813⟩,⟨Z2589,Z6823,Z2589,Z2589⟩,⟨Z3531,(R Z7648 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1080,(R (R Z5046 u63 63) u127 127),Z1080,Z1080⟩,⟨(R u71 Z2022 71),Z5710,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2786 62),Z7007,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1368,(R Z5178 u84 84),Z1368,Z1368⟩,⟨Z2236,(R (R Z5852 u63 63) u127 127),Z2236,Z2236⟩,⟨(R u57 Z3021 57),Z7265,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z575 76),Z4554,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u65 Z1704 65),Z5451,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2405,Z6755,Z2405,Z2405⟩,⟨Z3355,(R Z7503 u82 82),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z749 71),Z4925,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u40 Z1830 40),(R (R Z5597 u63 63) u127 127),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2640,(R Z6845 u28 28),Z2640,Z2640⟩,⟨Z3615,(R Z7737 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3879,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5103 u84 84) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u40 Z2056 40),(R (R Z5742 u63 63) u127 127),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z2832,Z7061,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z366 71),Z4334,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u76 Z1439 76),(R Z5225 u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2259,Z6051,Z2259,Z2259⟩,⟨(R (R Z3097 u28 28) u64 64),Z7344,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z609,(R (R Z4619 u63 63) u127 127),Z609,Z609⟩,⟨Z1746,Z5474,Z1746,Z1746⟩,⟨(R u40 Z2472 40),(R (R Z6779 u80 80) u82 82),(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3417,(R Z7544 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z825 1),Z4963,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1860,(R Z5625 u109 109),Z1860,Z1860⟩,⟨Z2665,Z6865,Z2665,Z2665⟩,⟨Z3672,(R Z7766 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4072,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1205,(R Z5128 u84 84),Z1205,Z1205⟩,⟨Z2161,Z5774,Z2161,Z2161⟩,⟨Z2909,Z7138,Z2909,Z2909⟩⟩,⟨⟨(R u65 Z430 65),Z4430,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1559,(R (R Z5257 u63 63) u127 127),Z1559,Z1559⟩,⟨(R u76 Z2283 76),Z6715,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u62 Z3192 62),(R (R Z7400 u80 80) u82 82),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z663,Z4682,Z663,Z663⟩,⟨Z1764,(R Z5510 u93 93),Z1764,Z1764⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6800 u82 82),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3469,(R Z7593 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z924,Z4989,Z924,Z924⟩,⟨(R u40 Z1935 40),Z5656,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2682,(R Z6917 u80 80),Z2682,Z2682⟩,⟨Z3725,Z7828,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3783,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z986,Z5022,Z986,Z986⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5691,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R Z2718 u84 84),(R Z6952 u82 82),(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4146 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R Z5156 u63 63) u84 84) u127 127),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2210,(R (R (R Z5827 u63 63) u109 109) u127 127),Z2210,Z2210⟩,⟨(R u121 Z2955 121),(R Z7238 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4511 u63 63) u127 127),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u1 Z1666 1),(R (R Z5311 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2367 62),Z6740,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3323,(R Z7461 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z713 7),(R Z4904 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1817,(R Z5574 u93 93),Z1817,Z1817⟩,⟨(R (R Z2610 u82 82) u122 122),Z6831,(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,⟨Z3550,(R Z7693 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1098,(R (R Z5056 u63 63) u127 127),Z1098,Z1098⟩,⟨(R u40 Z2036 40),(R (R Z5716 u63 63) u127 127),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u62 Z2792 62),Z7019,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4206,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1388,(R Z5184 u84 84),Z1388,Z1388⟩,⟨Z2240,Z5860,Z2240,Z2240⟩,⟨(R u57 Z3034 57),Z7288,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z582 76),Z4570,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1723,Z5455,Z1723,Z1723⟩,⟨Z2432,Z6760,Z2432,Z2432⟩,⟨Z3373,(R Z7518 u82 82),Z3373,Z3373⟩⟩,⟨⟨Z768,Z4931,Z768,Z768⟩,⟨(R u40 Z1835 40),Z5603,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2646,Z6850,Z2646,Z2646⟩,⟨Z3620,(R Z7741 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z141,Z3915,Z141,Z141⟩,⟨(R u7 Z1145 7),(R (R Z5109 u84 84) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),(R (R Z5752 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2852 117),(R (R Z7072 u28 28) u80 80),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4348,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1472,Z5235,Z1472,Z1472⟩,⟨Z2270,Z6089,Z2270,Z2270⟩,⟨Z3115,(R Z7355 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z4647 u63 63) u109 109) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1752,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1752,Z1752⟩,⟨(R (R Z2502 u80 80) u104 104),(R Z6784 u80 80),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3427,(R Z7550 u82 82),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z853 65),(R Z4969 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1869 u104 104),Z5636,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2669,Z6872,Z2669,Z2669⟩,⟨Z3691,Z7779,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z247,(R Z4090 u109 109),Z247,Z247⟩,⟨Z1223,(R Z5135 u84 84),Z1223,Z1223⟩,⟨Z2173,(R (R Z5782 u63 63) u127 127),Z2173,Z2173⟩,⟨Z2922,Z7154,Z2922,Z2922⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4440 u109 109),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5265,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u76 Z2287 76),Z6720,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3202 126),(R (R Z7413 u28 28) u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z667,(R (R Z4691 u63 63) u127 127),Z667,Z667⟩,⟨Z1771,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1771,Z1771⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6806,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3475,Z7598,Z3475,Z3475⟩⟩,⟨⟨(R Z938 u3 3),(R Z4994 u109 109),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1943,(R (R Z5662 u63 63) u127 127),Z1943,Z1943⟩,⟨Z2686,(R Z6922 u28 28),Z2686,Z2686⟩,⟨Z3735,Z7849,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z967 u84 84),Z5002,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1968,Z5669,Z1968,Z1968⟩,⟨Z2697,Z6928,Z2697,Z2697⟩⟩,⟨⟨Z284,Z4114,Z284,Z284⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5141 u84 84),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R Z2186 u122 122),Z5796,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z2929 u104 104),Z7179,(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4467 u63 63) u127 127),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5284 u63 63) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2318,Z6725,Z2318,Z2318⟩,⟨(R u126 Z3303 126),(R Z7441 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z685,(R (R Z4706 u63 63) u127 127),Z685,Z685⟩,⟨(R Z1790 u3 3),(R Z5532 u93 93),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2572,Z6811,Z2572,Z2572⟩,⟨Z3500,Z7614,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3827,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1046 u53 53),(R (R (R Z5035 u63 63) u109 109) u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1995 7),(R (R Z5697 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6969,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4168 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1353,(R (R Z5165 u84 84) u109 109),Z1353,Z1353⟩,⟨Z2221,Z5838,Z2221,Z2221⟩,⟨(R u121 Z2963 121),(R Z7251 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),Z4528,(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R u65 Z1692 65),Z5431,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2391 126),Z6747,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3333,(R Z7483 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z722 7),(R Z4914 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1822,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1822,Z1822⟩,⟨Z2619,Z6837,Z2619,Z2619⟩,⟨Z3589,Z7702,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1123 u82 82) u94 94),(R Z5068 u84 84),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u40 Z2047 40),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u126 Z2809 126),Z7046,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4246,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 Z1424 90),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2245,(R (R Z5872 u63 63) u127 127),Z2245,Z2245⟩,⟨(R u121 Z3059 121),(R Z7300 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z4588 u63 63) u127 127),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1735,Z5464,Z1735,Z1735⟩,⟨(R (R Z2451 u109 109) u127 127),Z6767,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3384,(R (R Z7529 u28 28) u82 82),Z3384,Z3384⟩⟩,⟨⟨(R Z780 u12 12),Z4953,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1847,Z5610,Z1847,Z1847⟩,⟨Z2656,Z6856,Z2656,Z2656⟩,⟨Z3645,(R Z7750 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3947,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1191,(R Z5118 u84 84),Z1191,Z1191⟩,⟨(R u121 Z2125 121),(R (R Z5760 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u40 Z2884 40),(R Z7097 u28 28),(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4386 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 Z1516 62),Z5242,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u76 Z2275 76),Z6443,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3121 u122 122),Z7370,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z652,Z4662,Z652,Z652⟩,⟨Z1757,Z5496,Z1757,Z1757⟩,⟨Z2507,(R Z6790 u80 80),Z2507,Z2507⟩,⟨Z3445,Z7584,Z3445,Z3445⟩⟩,⟨⟨Z877,Z4980,Z877,Z877⟩,⟨(R u117 Z1900 117),Z5644,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2675,(R Z6887 u82 82),Z2675,Z2675⟩,⟨Z3710,Z7794,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z973,Z5006,Z973,Z973⟩,⟨(R Z1973 u104 104),Z5674,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2704,(R Z6933 u80 80),Z2704,Z2704⟩⟩,⟨⟨Z292,(R (R Z4120 u63 63) u127 127),Z292,Z292⟩,⟨(R u57 Z1250 57),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2194,(R (R Z5801 u63 63) u127 127),Z2194,Z2194⟩,⟨(R u57 Z2940 57),(R Z7191 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4474,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1650,Z5296,Z1650,Z1650⟩,⟨(R u62 Z2354 62),Z6731,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R Z3315 u127 127),(R (R Z7450 u28 28) u80 80),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4724,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1796,(R Z5548 u93 93),Z1796,Z1796⟩,⟨Z2584,Z6816,Z2584,Z2584⟩,⟨Z3517,Z7630,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R (R Z5041 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u71 Z2018 71),(R (R Z5706 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6993 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4180 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1363 u28 28),(R Z5175 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2226,(R (R Z5846 u63 63) u127 127),Z2226,Z2226⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7261,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z538,Z4546,Z538,Z538⟩,⟨(R u65 Z1700 65),Z5445,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2401,Z6752,Z2401,Z2401⟩,⟨Z3351,(R Z7494 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z745 71),Z4922,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1827,Z5592,Z1827,Z1827⟩,⟨Z2634,(R Z6841 u28 28),Z2634,Z2634⟩,⟨Z3596,(R Z7733 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1128 u82 82) u94 94),(R Z5089 u84 84),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u40 Z2053 40),(R (R Z5737 u63 63) u127 127),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u126 Z2816 126),Z7055,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4320,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5221 u63 63) u127 127),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2253,Z6005,Z2253,Z2253⟩,⟨(R Z3092 u64 64),Z7325,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4610,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1741,Z5468,Z1741,Z1741⟩,⟨(R u40 Z2459 40),Z6772,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3390,(R Z7535 u82 82),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z814 1),Z4959,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1854,(R (R Z5616 u63 63) u127 127),Z1854,Z1854⟩,⟨Z2662,Z6861,Z2662,Z2662⟩,⟨Z3663,(R Z7763 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4056,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1199,(R Z5125 u84 84),Z1199,Z1199⟩,⟨Z2157,Z5771,Z2157,Z2157⟩,⟨(R Z2900 u64 64),(R Z7128 u28 28),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4418 u63 63) u93 93) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1555,Z5252,Z1555,Z1555⟩,⟨Z2279,(R Z6535 u28 28),Z2279,Z2279⟩,⟨(R u62 Z3181 62),Z7381,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z656,(R (R Z4672 u63 63) u127 127),Z656,Z656⟩,⟨Z1761,(R (R Z5507 u63 63) u127 127),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6796 u28 28) u82 82),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3452,(R Z7589 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z917,Z4984,Z917,Z917⟩,⟨(R u40 Z1925 40),(R (R Z5652 u63 63) u127 127),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2679,Z6894,Z2679,Z2679⟩,⟨Z3718,Z7801,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3778,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z980,Z5014,Z980,Z980⟩,⟨Z1977,(R Z5684 u109 109),Z1977,Z1977⟩,⟨(R Z2715 u84 84),(R Z6940 u80 80),(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨Z296,(R Z4138 u84 84),Z296,Z296⟩,⟨(R u121 Z1276 121),(R Z5152 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,Z5814,Z2207,Z2207⟩,⟨(R u57 Z2945 57),Z7216,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4494,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z5302 u63 63) u127 127),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u62 Z2362 62),Z6737,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3320,(R Z7457 u80 80),Z3320,Z3320⟩⟩,⟨⟨Z705,(R (R Z4730 u63 63) u127 127),Z705,Z705⟩,⟨Z1814,(R Z5566 u93 93),Z1814,Z1814⟩,⟨Z2598,Z6826,Z2598,Z2598⟩,⟨Z3534,Z7669,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3858,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1082,Z5048,Z1082,Z1082⟩,⟨(R u71 Z2023 71),Z5711,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2787 62),Z7013,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1378,(R Z5180 u84 84),Z1378,Z1378⟩,⟨Z2237,Z5854,Z2237,Z2237⟩,⟨(R u57 Z3022 57),Z7274,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z576 76),Z4562,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1706,Z5452,Z1706,Z1706⟩,⟨Z2423,Z6756,Z2423,Z2423⟩,⟨Z3357,(R (R Z7512 u28 28) u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z751 71),Z4926,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u40 Z1831 40),Z5598,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2642,(R Z6846 u28 28),Z2642,Z2642⟩,⟨Z3616,(R Z7738 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3881,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5104 u84 84) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,(R (R Z5746 u63 63) u127 127),Z2083,Z2083⟩,⟨(R Z2848 u53 53),Z7064,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4336,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1461,(R Z5229 u93 93),Z1461,Z1461⟩,⟨(R Z2264 u12 12),Z6055,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3102,Z7346,Z3102,Z3102⟩⟩,⟨⟨Z620,(R (R Z4620 u63 63) u127 127),Z620,Z620⟩,⟨Z1749,Z5475,Z1749,Z1749⟩,⟨(R Z2477 u64 64),(R Z6780 u80 80),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3422,(R Z7546 u82 82),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4965 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1866 u104 104),(R (R (R Z5631 u63 63) u109 109) u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2666,Z6866,Z2666,Z2666⟩,⟨Z3677,(R Z7767 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4082,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1206,(R Z5131 u84 84),Z1206,Z1206⟩,⟨Z2162,Z5777,Z2162,Z2162⟩,⟨Z2911,Z7143,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z431 65),Z4432,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1600 u87 87) u93 93),Z5258,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u76 Z2284 76),(R Z6716 u80 80),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u62 Z3193 62),(R (R Z7402 u80 80) u82 82),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z664,Z4684,Z664,Z664⟩,⟨Z1765,(R Z5511 u93 93),Z1765,Z1765⟩,⟨(R u121 Z2547 121),(R Z6802 u82 82),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3470,(R Z7594 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z926,(R (R Z4990 u63 63) u127 127),Z926,Z926⟩,⟨(R u40 Z1936 40),Z5657,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2683,(R Z6918 u82 82),Z2683,Z2683⟩,⟨Z3729,Z7830,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3789,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z989,Z5027,Z989,Z989⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R Z5692 u63 63) u127 127),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u117 Z2757 117),(R Z6961 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4150 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5158 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2212,(R Z5829 u109 109),Z2212,Z2212⟩,⟨(R u121 Z2956 121),Z7241,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u90 Z486 90),Z4514,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u1 Z1668 1),(R (R Z5312 u63 63) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u62 Z2368 62),Z6741,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3324,(R Z7466 u80 80),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z714 7),(R Z4906 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1818,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1818,Z1818⟩,⟨(R (R Z2611 u82 82) u122 122),Z6832,(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3572,(R Z7694 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3862,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1100,(R (R Z5059 u84 84) u93 93),Z1100,Z1100⟩,⟨(R u40 Z2038 40),(R Z5717 u109 109),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7024,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4214,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1391,(R Z5185 u84 84),Z1391,Z1391⟩,⟨Z2241,(R (R Z5861 u63 63) u127 127),Z2241,Z2241⟩,⟨(R u121 Z3046 121),(R (R Z7293 u80 80) u82 82),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z586 76),Z4578,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1724,Z5457,Z1724,Z1724⟩,⟨Z2434,Z6761,Z2434,Z2434⟩,⟨Z3375,(R Z7520 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z772,Z4932,Z772,Z772⟩,⟨(R u40 Z1836 40),Z5605,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2647,Z6852,Z2647,Z2647⟩,⟨Z3633,(R Z7742 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),Z3923,(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨(R u7 Z1146 7),(R (R Z5112 u84 84) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2099 57),Z5754,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 Z2854 117),(R Z7073 u80 80),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u1 Z395 1),Z4352,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u62 Z1504 62),Z5236,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2271,Z6245,Z2271,Z2271⟩,⟨Z3117,(R Z7358 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R Z647 u109 109),(R (R (R Z4648 u63 63) u109 109) u127 127),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1753,Z5488,Z1753,Z1753⟩,⟨(R Z2503 u80 80),(R Z6785 u80 80),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3428,(R Z7568 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z854 65),(R Z4973 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1870 u104 104),(R (R Z5637 u63 63) u127 127),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2670,Z6878,Z2670,Z2670⟩,⟨Z3692,Z7780,Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z267,(R Z4092 u109 109),Z267,Z267⟩,⟨Z1224,(R Z5136 u84 84),Z1224,Z1224⟩,⟨Z2177,Z5786,Z2177,Z2177⟩,⟨(R Z2925 u104 104),Z7155,(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R Z462 u12 12),Z4442,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z5266,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u76 Z2288 76),(R Z6721 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3207 126),(R Z7416 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z675,(R (R Z4692 u63 63) u127 127),Z675,Z675⟩,⟨Z1773,(R Z5526 u93 93),Z1773,Z1773⟩,⟨Z2560,Z6807,Z2560,Z2560⟩,⟨Z3488,Z7603,Z3488,Z3488⟩⟩,⟨⟨(R Z940 u3 3),Z4996,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1949,Z5663,Z1949,Z1949⟩,⟨Z2689,Z6923,Z2689,Z2689⟩,⟨Z3739,Z7852,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3757,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z968 u84 84) u87 87),Z5003,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1969,Z5670,Z1969,Z1969⟩,⟨Z2698,Z6929,Z2698,Z2698⟩⟩,⟨⟨Z287,Z4116,Z287,Z287⟩,⟨(R (R Z1233 u84 84) u87 87),(R Z5142 u84 84),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R Z2187 u122 122),Z5797,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z2930 u104 104),Z7181,(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨Z473,(R (R Z4468 u63 63) u127 127),Z473,Z473⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R (R Z5291 u63 63) u109 109) u127 127),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2320,Z6728,Z2320,Z2320⟩,⟨(R u126 Z3304 126),(R (R Z7444 u28 28) u80 80),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z687,(R (R Z4707 u63 63) u127 127),Z687,Z687⟩,⟨(R Z1791 u3 3),(R Z5533 u93 93),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2576,Z6812,Z2576,Z2576⟩,⟨Z3501,Z7615,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3829,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1049 u53 53),Z5036,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1996 7),Z5700,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6979,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4170 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1355,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),Z1355,Z1355⟩,⟨Z2222,Z5841,Z2222,Z2222⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7254 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u76 Z523 76),Z4530,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u65 Z1694 65),Z5432,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2393 126),(R Z6749 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3335,(R Z7484 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z723 7),(R Z4916 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u40 Z1823 40),Z5588,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2620,Z6838,Z2620,Z2620⟩,⟨Z3591,Z7714,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1124 u82 82) u94 94),(R Z5070 u84 84),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u40 Z2048 40),Z5732,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u126 Z2812 126),Z7049,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z4251 u63 63) u127 127),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u76 Z1426 76),(R Z5208 u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2247,Z5955,Z2247,Z2247⟩,⟨(R u121 Z3060 121),(R Z7303 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4594,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1736,(R Z5465 u109 109),Z1736,Z1736⟩,⟨(R Z2452 u127 127),(R Z6769 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3385,(R (R Z7530 u28 28) u82 82),Z3385,Z3385⟩⟩,⟨⟨(R Z783 u12 12),Z4954,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1848,Z5612,Z1848,Z1848⟩,⟨Z2659,Z6857,Z2659,Z2659⟩,⟨Z3647,(R Z7751 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3963,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1193,(R Z5120 u84 84),Z1193,Z1193⟩,⟨(R Z2131 u109 109),(R Z5761 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u40 Z2888 40),Z7100,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4398 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 Z1520 62),Z5245,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2276,Z6497,Z2276,Z2276⟩,⟨(R Z3123 u122 122),Z7375,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z653,Z4666,Z653,Z653⟩,⟨Z1758,(R (R Z5498 u63 63) u127 127),Z1758,Z1758⟩,⟨(R u57 Z2509 57),(R Z6791 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3446,Z7585,Z3446,Z3446⟩⟩,⟨⟨(R Z885 u26 26),Z4981,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u117 Z1903 117),(R (R Z5646 u63 63) u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2676,Z6888,Z2676,Z2676⟩,⟨Z3712,Z7796,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z974,Z5010,Z974,Z974⟩,⟨(R Z1974 u104 104),Z5678,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2706,(R (R Z6936 u28 28) u80 80),Z2706,Z2706⟩⟩,⟨⟨Z293,(R Z4122 u84 84),Z293,Z293⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5148 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2196,Z5805,Z2196,Z2196⟩,⟨(R u57 Z2941 57),(R (R Z7192 u28 28) u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z479 76),Z4478,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5297 u63 63) u127 127),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u62 Z2356 62),Z6732,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3317,(R (R Z7451 u28 28) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z4726 u63 63) u127 127),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1799,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1799,Z1799⟩,⟨Z2585,Z6821,Z2585,Z2585⟩,⟨Z3519,Z7631,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3839,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,Z5042,Z1077,Z1077⟩,⟨(R u71 Z2019 71),(R (R Z5707 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2772,(R Z6995 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z326 71),(R Z4182 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1364 u28 28),(R Z5176 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2232,Z5850,Z2232,Z2232⟩,⟨Z3018,Z7262,Z3018,Z3018⟩⟩,⟨⟨Z545,(R (R Z4551 u63 63) u127 127),Z545,Z545⟩,⟨(R u65 Z1701 65),(R Z5446 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2402,Z6753,Z2402,Z2402⟩,⟨Z3352,(R Z7497 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z746 71),(R Z4923 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1828,Z5593,Z1828,Z1828⟩,⟨Z2635,(R Z6842 u28 28),Z2635,Z2635⟩,⟨Z3613,(R Z7734 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3877,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),(R Z5100 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u40 Z2054 40),Z5740,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u126 Z2818 126),(R Z7058 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4324,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 Z1433 90),(R Z5222 u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2254,Z6007,Z2254,Z2254⟩,⟨(R (R Z3093 u28 28) u64 64),Z7330,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4614,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1743,Z5471,Z1743,Z1743⟩,⟨Z2461,Z6773,Z2461,Z2461⟩,⟨Z3413,(R Z7537 u82 82),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z817 1),Z4960,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1858,Z5618,Z1858,Z1858⟩,⟨Z2663,Z6862,Z2663,Z2663⟩,⟨Z3665,(R Z7764 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4064,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1200,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1200,Z1200⟩,⟨Z2159,Z5772,Z2159,Z2159⟩,⟨Z2905,(R Z7130 u28 28),Z2905,Z2905⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4419 u63 63) u93 93) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1556,Z5255,Z1556,Z1556⟩,⟨Z2280,Z6713,Z2280,Z2280⟩,⟨(R u62 Z3182 62),Z7392,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z657,Z4674,Z657,Z657⟩,⟨Z1762,(R (R Z5508 u63 63) u127 127),Z1762,Z1762⟩,⟨(R u121 Z2541 121),(R Z6797 u82 82),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3456,(R Z7590 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z921,Z4985,Z921,Z921⟩,⟨(R u40 Z1928 40),Z5653,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2680,Z6901,Z2680,Z2680⟩,⟨Z3719,Z7813,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z982,Z5015,Z982,Z982⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5685 u109 109),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R Z2716 u84 84),(R Z6950 u82 82),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z297,(R Z4142 u84 84),Z297,Z297⟩,⟨(R u121 Z1277 121),(R Z5154 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2208,(R (R Z5816 u63 63) u127 127),Z2208,Z2208⟩,⟨(R u57 Z2947 57),(R Z7217 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u90 Z483 90),Z4502,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1659,(R (R Z5306 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u62 Z2364 62),(R Z6738 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3321,(R Z7458 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4731 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1815,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1815,Z1815⟩,⟨(R Z2607 u122 122),(R Z6829 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3546,(R Z7688 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1086,(R (R Z5050 u63 63) u127 127),Z1086,Z1086⟩,⟨(R u40 Z2031 40),Z5712,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u62 Z2789 62),Z7014,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R (R Z4188 u63 63) u84 84) u127 127),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1379,(R Z5181 u84 84),Z1379,Z1379⟩,⟨Z2238,Z5855,Z2238,Z2238⟩,⟨(R u57 Z3032 57),Z7275,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z580 76),Z4564,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1712,(R (R Z5453 u63 63) u127 127),Z1712,Z1712⟩,⟨(R Z2426 u63 63),Z6757,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3359,(R Z7513 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R Z754 u80 80),Z4927,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1833,Z5599,Z1833,Z1833⟩,⟨Z2644,Z6848,Z2644,Z2644⟩,⟨Z3617,(R Z7739 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3899,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5105 u84 84) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),Z5750,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2849 u53 53) u63 63),(R (R Z7068 u80 80) u82 82),(R (R Z2849 u53 53) u63 63),(R (R Z2849 u53 53) u63 63)⟩⟩,⟨⟨Z387,(R Z4340 u109 109),Z387,Z387⟩,⟨Z1469,(R Z5233 u93 93),Z1469,Z1469⟩,⟨(R Z2267 u12 12),Z6059,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3105,(R Z7353 u28 28),Z3105,Z3105⟩⟩,⟨⟨Z621,(R Z4624 u109 109),Z621,Z621⟩,⟨Z1750,Z5479,Z1750,Z1750⟩,⟨Z2481,(R Z6782 u80 80),Z2481,Z2481⟩,⟨Z3424,(R Z7548 u82 82),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z849 65),(R Z4966 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1867 u104 104),Z5633,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2667,Z6867,Z2667,Z2667⟩,⟨Z3689,Z7774,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4084,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1207,(R Z5132 u84 84),Z1207,Z1207⟩,⟨Z2164,(R (R Z5778 u63 63) u127 127),Z2164,Z2164⟩,⟨Z2913,Z7145,Z2913,Z2913⟩⟩,⟨⟨Z440,Z4434,Z440,Z440⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5261,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2285,(R Z6717 u82 82),Z2285,Z2285⟩,⟨(R (R u62 Z3194 62) u64 64),(R (R Z7404 u80 80) u82 82),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z665,Z4686,Z665,Z665⟩,⟨Z1767,(R Z5515 u93 93),Z1767,Z1767⟩,⟨(R u121 Z2548 121),(R Z6803 u82 82),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3471,(R Z7595 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z928,Z4992,Z928,Z928⟩,⟨(R u40 Z1937 40),Z5660,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2684,Z6919,Z2684,Z2684⟩,⟨Z3732,Z7831,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z992 u28 28),(R (R Z5028 u63 63) u127 127),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1990 7),Z5693,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2758 117),Z6962,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4154 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R Z5162 u84 84),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2216,(R (R (R Z5831 u63 63) u109 109) u127 127),Z2216,Z2216⟩,⟨(R u121 Z2957 121),Z7244,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z493,Z4518,Z493,Z493⟩,⟨(R u1 Z1669 1),(R Z5419 u93 93),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u126 Z2386 126),Z6742,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3326,(R Z7470 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4907 u84 84) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u40 Z1819 40),(R Z5578 u93 93),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R (R Z2612 u82 82) u122 122),Z6833,(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩,⟨Z3574,(R Z7695 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3863,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1102,(R Z5060 u84 84),Z1102,Z1102⟩,⟨(R u40 Z2041 40),Z5718,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7026,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4218,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1392,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1392,Z1392⟩,⟨Z2242,(R (R Z5862 u63 63) u127 127),Z2242,Z2242⟩,⟨(R u121 Z3047 121),(R Z7294 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z587 76),Z4582,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1726,Z5459,Z1726,Z1726⟩,⟨(R (R Z2448 u109 109) u127 127),Z6762,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3376,(R (R Z7522 u28 28) u82 82),Z3376,Z3376⟩⟩,⟨⟨Z774,Z4935,Z774,Z774⟩,⟨(R u40 Z1837 40),Z5606,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2649,Z6853,Z2649,Z2649⟩,⟨Z3635,(R Z7744 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z3931,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2112 121),Z5755,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2863 117),(R Z7075 u80 80),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4366 u63 63) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u62 Z1509 62),Z5237,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u76 Z2272 76),(R Z6367 u82 82),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z3118 u122 122),(R Z7359 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4650,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1754,Z5489,Z1754,Z1754⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z6786 u80 80),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3430,Z7569,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z856 65),(R Z4977 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,Z5638,Z1871,Z1871⟩,⟨Z2671,Z6879,Z2671,Z2671⟩,⟨Z3696,Z7781,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z268,Z4094,Z268,Z268⟩,⟨Z1228,(R (R (R Z5137 u63 63) u84 84) u127 127),Z1228,Z1228⟩,⟨Z2180,(R (R Z5787 u63 63) u127 127),Z2180,Z2180⟩,⟨Z2926,Z7156,Z2926,Z2926⟩⟩,⟨⟨(R (R Z463 u12 12) u26 26),Z4444,(R (R Z463 u12 12) u26 26),(R (R Z463 u12 12) u26 26)⟩,⟨Z1606,(R (R Z5267 u63 63) u127 127),Z1606,Z1606⟩,⟨Z2289,Z6722,Z2289,Z2289⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7420 u80 80),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z676,Z4698,Z676,Z676⟩,⟨Z1782,(R Z5529 u93 93),Z1782,Z1782⟩,⟨Z2561,(R Z6808 u28 28),Z2561,Z2561⟩,⟨Z3489,Z7604,Z3489,Z3489⟩⟩,⟨⟨Z958,Z4999,Z958,Z958⟩,⟨Z1955,(R Z5664 u109 109),Z1955,Z1955⟩,⟨Z2693,Z6924,Z2693,Z2693⟩,Z3741⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27426 ok27426)
