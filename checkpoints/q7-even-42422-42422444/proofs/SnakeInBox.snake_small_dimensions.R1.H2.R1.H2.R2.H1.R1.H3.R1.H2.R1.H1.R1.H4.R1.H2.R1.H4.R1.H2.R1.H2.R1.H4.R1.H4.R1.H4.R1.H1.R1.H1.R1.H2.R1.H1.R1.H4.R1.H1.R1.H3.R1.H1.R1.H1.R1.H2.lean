import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s26238 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136348770959444) (lf 90117) (lf 90117)) (node (lf 101717107859607) (lf 1026930672914726970) (lf 101717107859607) (lf 101717107859607)) (node (lf 12913148743045081579550) (lf 138003608961118) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3490077)) (node (node (lf 1695889) (lf 1035937872303685660) (lf 1695889) (lf 1695889)) (node (lf 46734412161093) (lf 8412697192288196706376) (lf 46734412161093) (lf 46734412161093)) (node (lf 7584145509) (lf 828747003226963980) (lf 7584145509) (lf 7584145509)) (lf 3391829)) (node (node (lf 10478164998020038606860) (lf 16643981370) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 44535388921925) (lf 8855473103149164445786) (lf 44535388921925) (lf 44535388921925)) (node (lf 131957436235982) (lf 8781559990880253329434) (lf 131957436235982) (lf 131957436235982)) (lf 9328607260)) (node (node (lf 26941055131661) (lf 8633941012189639344172) (lf 26941055131661) (lf 26941055131661)) (node (lf 65426915254343) (lf 1130494776270176282) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056427) (lf 909831590145245232) (lf 2056427) (lf 2056427)) (lf 100064886882358))) (node (node (node (lf 106663500660870) (lf 131956428857456) (lf 106663500660870) (lf 106663500660870)) (node (lf 136902151184567) (lf 1053962166686400570) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709890961617) (lf 1130522267282505802) (lf 123709890961617) (lf 123709890961617)) (lf 3195179)) (node (node (lf 5436088337) (lf 1080981565829988380) (lf 5436088337) (lf 5436088337)) (node (lf 56630687883331) (lf 117653516222540) (lf 56630687883331) (lf 56630687883331)) (node (lf 13355938164705535475786) (lf 999900281742016524) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3424613)) (node (node (lf 35736342732817) (lf 125357748158536) (lf 35736342732817) (lf 35736342732817)) (node (lf 5302214727) (lf 137998776573974) (lf 5302214727) (lf 5302214727)) (node (lf 141303419117745) (lf 999910174259494944) (lf 141303419117745) (lf 141303419117745)) (lf 12886007872)) (node (node (lf 1062946280693907596) (lf 963864884029325356) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1777753) (lf 16844898336) (lf 1777753) (lf 1777753)) (node (lf 210014640652382) (lf 130854635896942) (lf 210014640652382) (lf 210014640652382)) (lf 9328754746))) (node (node (node (lf 9740205138888510980100) (lf 1835036) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4362575901) (lf 963875879145603136) (lf 4362575901) (lf 4362575901)) (node (lf 15772475619) (lf 7969741112153366380552) (lf 15772475619) (lf 15772475619)) (lf 3359035)) (node (node (lf 14429905047) (lf 105564659515436) (lf 14429905047) (lf 14429905047)) (node (lf 5436416069) (lf 1053968763756265548) (lf 5436416069) (lf 5436416069)) (node (lf 7315742797) (lf 909828289865531414) (lf 7315742797) (lf 7315742797)) (lf 3424627)) (node (node (lf 12013887651) (lf 15704342612) (lf 12013887651) (lf 12013887651)) (node (lf 12396576851988690042896) (lf 1130534357481406472) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023603) (lf 7453277330577507614758) (lf 2023603) (lf 2023603)) (lf 1835147)) (node (node (lf 11216124826914795126800) (lf 900819985864540214) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1117015867454570696) (lf 1130500274633703462) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3449251) (lf 1071978769453793374) (lf 3449251) (lf 3449251)) (lf 1026926277485690944))) (node (node (node (lf 81000833945388945089052676) (lf 109955995090972) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 140750441922736) (lf 1026930672914759752) (lf 140750441922736) (lf 140750441922736)) (node (lf 129757741613220) (lf 1071961174046523400) (lf 129757741613220) (lf 129757741613220)) (lf 3260743)) (node (node (lf 50031738724379) (lf 15033876534) (lf 50031738724379) (lf 50031738724379)) (node (lf 118760746287240) (lf 1117024657037197396) (lf 118760746287240) (lf 118760746287240)) (node (lf 7584211051) (lf 828755800259641370) (lf 7584211051) (lf 7584211051)) (lf 3473789)) (node (node (lf 127005875298467) (lf 15705309290) (lf 127005875298467) (lf 127005875298467)) (node (lf 1728595) (lf 137998775877654) (lf 1728595) (lf 1728595)) (node (lf 974935) (lf 999890383050162214) (lf 974935) (lf 974935)) (lf 900814492802809900)) (node (node (lf 1499315) (lf 1008923976489680950) (lf 1499315) (lf 1499315)) (node (lf 9224371956933029609626) (lf 1130517867088445482) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211535) (lf 999917870841004102) (lf 3211535) (lf 3211535)) (lf 9328820300)))) (node (node (node (node (lf 155659) (lf 1053959969877868630) (lf 155659) (lf 155659)) (node (lf 135802505322647) (lf 128649974612026) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025162959) (lf 16845881414) (lf 123710025162959) (lf 123710025162959)) (lf 3244321)) (node (node (lf 1695879) (lf 126450682920988) (lf 1695879) (lf 1695879)) (node (lf 55531042021381) (lf 1035951073020133448) (lf 55531042021381) (lf 55531042021381)) (node (lf 7584145481) (lf 7453223273088327909388) (lf 7584145481) (lf 7584145481)) (lf 3490135)) (node (node (lf 6375612447) (lf 117660629778496) (lf 6375612447) (lf 6375612447)) (node (lf 51132458688525) (lf 1080989269927788644) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211025) (lf 909820588183601184) (lf 7584211025) (lf 7584211025)) (lf 9328820252)) (node (node (lf 26941055082509) (lf 7896107278036934131756) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232641372183) (lf 138001461231642) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105595) (lf 936845484885590064) (lf 2105595) (lf 2105595)) (lf 981884783653765174))) (node (node (node (lf 2483134469) (lf 1080989264223535204) (lf 2483134469) (lf 2483134469)) (node (lf 2039993) (lf 1080992560946430010) (lf 2039993) (lf 2039993)) (node (lf 1153045214564942040) (lf 1130534363252768862) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3326251)) (node (node (lf 14026940557) (lf 126458870415388) (lf 14026940557) (lf 14026940557)) (node (lf 98531217821735768159698950) (lf 126450682986572) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407546245291) (lf 828747003898052630) (lf 131407546245291) (lf 131407546245291)) (lf 3359083)) (node (node (lf 1297071879269629968) (lf 136352864600136) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 7449731143) (lf 137997836353544) (lf 7449731143) (lf 7449731143)) (node (lf 9445818464107209818288) (lf 7453232293481722200100) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 13422911560)) (node (node (lf 3288719399) (lf 1116987273641623596) (lf 3288719399) (lf 3288719399)) (node (lf 66526426865737) (lf 138003608223776) (lf 66526426865737) (lf 66526426865737)) (node (lf 17248952545) (lf 999906881764573252) (lf 17248952545) (lf 17248952545)) (lf 15033524282))) (node (node (node (lf 109960827576454) (lf 16643981340) (lf 109960827576454) (lf 109960827576454)) (node (lf 12886466742) (lf 1053947873035190336) (lf 12886466742) (lf 12886466742)) (node (lf 15772442787) (lf 104465953783816) (lf 15772442787) (lf 15772442787)) (lf 3506491)) (node (node (lf 1515671) (lf 117659287601196) (lf 1515671) (lf 1515671)) (node (lf 4899512329) (lf 1117024657037197388) (lf 4899512329) (lf 4899512329)) (node (lf 7584194605) (lf 999903580947988502) (lf 7584194605) (lf 7584194605)) (lf 3375481)) (node (node (lf 10773348923200854310916) (lf 125358687682646) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 132505178595529) (lf 1130494775330652172) (lf 132505178595529) (lf 132505178595529)) (node (lf 1859795) (lf 909828290939273254) (lf 1859795) (lf 1859795)) (lf 15436177510)) (node (node (lf 132504104607917) (lf 900819986669961270) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232909840411) (lf 137999849930790) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 118760007204934) (lf 3178761) (lf 3178761)) (lf 109956263641099))) (node (node (node (lf 94567664820362) (lf 136347495383068) (lf 94567664820362) (lf 94567664820362)) (node (lf 5033730115) (lf 963880277192114248) (lf 5033730115) (lf 5033730115)) (node (lf 7449927719) (lf 909801896486158344) (lf 7449927719) (lf 7449927719)) (lf 3195211)) (node (node (lf 85231410240267290920763402) (lf 131953610063926) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 58829979623499) (lf 1053965472469172310) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449960551) (lf 7969786158045244817434) (lf 7449960551) (lf 7449960551)) (lf 3383707)) (node (node (lf 126456052375686) (lf 128658162139236) (lf 126456052375686) (lf 126456052375686)) (node (lf 14698602707) (lf 1130500273559961622) (lf 14698602707) (lf 14698602707)) (node (lf 16712130743) (lf 8191327237512327004198) (lf 16712130743) (lf 16712130743)) (lf 963864887586111532)) (node (node (lf 1466533) (lf 8412697182392592056374) (lf 1466533) (lf 1466533)) (node (lf 6241869909) (lf 104465416757296) (lf 6241869909) (lf 6241869909)) (lf 3326223) (lf 125353386082380)))) (node (node (node (node (lf 548883) (lf 1035947770123173978) (lf 548883) (lf 548883)) (node (lf 9076653869361651925142) (lf 125351037141050) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008928926708973726) (lf 138003609010270) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3227941)) (node (node (lf 1140957193) (lf 119852807913500) (lf 1140957193) (lf 1140957193)) (node (lf 13423386818) (lf 8486529204579442917448) (lf 13423386818) (lf 13423386818)) (node (lf 8121000009) (lf 7453250294686092181516) (lf 8121000009) (lf 8121000009)) (lf 3391835)) (node (node (lf 10671579287) (lf 126456722931776) (lf 10671579287) (lf 10671579287)) (node (lf 59928820162573) (lf 8634112179761805312100) (lf 59928820162573) (lf 59928820162573)) (node (lf 7583965233) (lf 12348604448) (lf 7583965233) (lf 7583965233)) (lf 128652189450268)) (node (node (lf 90673421238059478307602444) (lf 9150485875051465343020) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122609976631447) (lf 1130525562596212762) (lf 122609976631447) (lf 122609976631447)) (node (lf 2105565) (lf 7969930285327948841008) (lf 2105565) (lf 2105565)) (lf 1026920779927552054))) (node (node (node (lf 319495) (lf 11543085084) (lf 319495) (lf 319495)) (node (lf 1414163272303001626) (lf 7896107289032050409536) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 1859683) (lf 7969669054559328321544) (lf 1859683) (lf 1859683)) (lf 3211569)) (node (node (lf 1812127763) (lf 1080989262411497500) (lf 1812127763) (lf 1812127763)) (node (lf 4899528773) (lf 981902372551442508) (lf 4899528773) (lf 4899528773)) (node (lf 9224444023324234498250) (lf 7453250300183650320406) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3285391)) (node (node (lf 2886000675) (lf 15301640268) (lf 2886000675) (lf 2886000675)) (node (lf 16040730831) (lf 1130500272620437512) (lf 16040730831) (lf 16040730831)) (node (lf 958563) (lf 909828290805055524) (lf 958563) (lf 958563)) (lf 1138772)) (node (node (lf 7449468967) (lf 1053965469650599980) (lf 7449468967) (lf 7449468967)) (node (lf 15101272279) (lf 1130500274499485732) (lf 15101272279) (lf 15101272279)) (node (lf 3187075) (lf 122058139484230) (lf 3187075) (lf 3187075)) (lf 128652189450298))) (node (node (node (lf 614411) (lf 94563100622876) (lf 614411) (lf 614411)) (node (lf 1581121) (lf 1053965470992777280) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 936849886690279432) (lf 7315693637) (lf 7315693637)) (lf 3408193)) (node (node (lf 1777801) (lf 126455380754476) (lf 1777801) (lf 1777801)) (node (lf 5973286921) (lf 1117010363385823316) (lf 5973286921) (lf 5973286921)) (node (lf 16175177963) (lf 999881586957139990) (lf 16175177963) (lf 16175177963)) (lf 3506553)) (node (node (lf 15369347237) (lf 15034171482) (lf 15369347237) (lf 15369347237)) (node (lf 132505178546321) (lf 104463000838156) (lf 132505178546321) (lf 132505178546321)) (node (lf 991349) (lf 1071957877524906022) (lf 991349) (lf 991349)) (lf 16107266160)) (node (node (lf 131954281685164) (lf 8412616117599299239990) (lf 131954281685164) (lf 131954281685164)) (node (lf 12765561280206010400794) (lf 1130525563401519142) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3293449) (lf 999917877283504216) (lf 3293449) (lf 3293449)) (lf 981894678989979720))) (node (node (node (lf 385035) (lf 1026926274868150300) (lf 385035) (lf 385035)) (node (lf 13624713411) (lf 1053952271081701448) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526567) (lf 7674755336560062316552) (lf 131407143526567) (lf 131407143526567)) (lf 3457357)) (node (node (lf 119857371897994) (lf 688186) (lf 119857371897994) (lf 119857371897994)) (node (lf 129206509461699) (lf 9150611998930776129622) (lf 129206509461699) (lf 129206509461699)) (node (lf 110620845065368920025317422) (lf 909828290133966874) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3539327)) (node (node (lf 90068884478223274941366282) (lf 131956831289446) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102762974726248130400632900) (lf 137998776188950) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1117028512710705334) (lf 882806693443436586) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 123156846174252)) (node (node (lf 30239992635415) (lf 9150666024534118629430) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241820701) (lf 1130517867491098672) (lf 6241820701) (lf 6241820701)) (lf 3293463) (lf 117656804573268)))) (node (node (node (node (lf 1597575) (lf 1117012563684425818) (lf 1597575) (lf 1597575)) (node (lf 12953526455) (lf 1053959967663112250) (lf 12953526455) (lf 12953526455)) (node (lf 123710025212121) (lf 138002668585030) (lf 123710025212121) (lf 123710025212121)) (lf 3260711)) (node (node (lf 2214731785) (lf 131948912214044) (lf 2214731785) (lf 2214731785)) (node (lf 15302459589) (lf 9150620998433449492552) (lf 15302459589) (lf 15302459589)) (node (lf 1925227) (lf 882806691430170636) (lf 1925227) (lf 1925227)) (lf 3277151)) (node (node (lf 14966579351) (lf 13422461000) (lf 14966579351) (lf 14966579351)) (node (lf 5436465227) (lf 8855491124144743727206) (lf 5436465227) (lf 5436465227)) (node (lf 141303419363537) (lf 111055641034784) (lf 141303419363537) (lf 141303419363537)) (lf 11543863340)) (node (node (lf 97318390243469) (lf 1026915279751970860) (lf 97318390243469) (lf 97318390243469)) (node (lf 9076798002144061571222) (lf 138000118136864) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210014640652382) (lf 12752191558) (lf 210014640652382) (lf 210014640652382)) (lf 1080963975456096310))) (node (node (node (lf 1368199) (lf 13422362652) (lf 1368199) (lf 1368199)) (node (lf 4362575931) (lf 8486403099391829803072) (lf 4362575931) (lf 4362575931)) (node (lf 15504023779) (lf 7969732104954111623176) (lf 15504023779) (lf 15504023779)) (lf 3359031)) (node (node (lf 10256777044239291965446) (lf 1117021358502264860) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 44535120453641) (lf 136354475212876) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224444022773874507946) (lf 7969786155846221561878) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3408241)) (node (node (lf 15235063971) (lf 14630469716) (lf 15235063971) (lf 15235063971)) (node (lf 1712209) (lf 1130514566271811592) (lf 1712209) (lf 1712209)) (node (lf 13651122103079349665842) (lf 972867685371658276) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 14630871130)) (node (node (lf 35737416605713) (lf 9150611975841031946284) (lf 35737416605713) (lf 35737416605713)) (node (lf 136904298930377) (lf 1130514568150859812) (lf 136904298930377) (lf 136904298930377)) (node (lf 3252619) (lf 972891881070067792) (lf 3252619) (lf 3252619)) (lf 105562445086784))) (node (node (node (lf 1663115) (lf 1053936877918584860) (lf 1663115) (lf 1663115)) (node (lf 106115691389105) (lf 109956800544840) (lf 106115691389105) (lf 106115691389105)) (node (lf 129757741859012) (lf 882809989696618504) (lf 129757741859012) (lf 129757741859012)) (lf 3195205)) (node (node (lf 1269787) (lf 12214435894) (lf 1269787) (lf 1269787)) (node (lf 119311039013001) (lf 136354475212884) (lf 119311039013001) (lf 119311039013001)) (node (lf 16175177901) (lf 909811792090497050) (lf 16175177901) (lf 16175177901)) (lf 3375485)) (node (node (lf 10847144907794593103878) (lf 131956025983066) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1080978823360086160) (lf 1130517865075179532) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 991351) (lf 8191237165519779430438) (lf 991351) (lf 991351)) (lf 16644137080)) (node (node (lf 1466419) (lf 1116992771199696950) (lf 1466419) (lf 1466419)) (node (lf 122610245066907) (lf 1130511270018580522) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 7969930296323065118788) (lf 3244301) (lf 3244301)) (lf 1035937874518523976))) (node (node (node (lf 81605370723245044590002182) (lf 963880277192015900) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15235375299) (lf 8412679177889687191624) (lf 15235375299) (lf 15235375299)) (node (lf 130857387704486) (lf 6493929530858903093260) (lf 130857387704486) (lf 130857387704486)) (lf 3244369)) (node (node (lf 51129237069837) (lf 15301640250) (lf 51129237069837) (lf 51129237069837)) (node (lf 1053955576127045770) (lf 1080987070501879898) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 131407411994831) (lf 909831588668850202) (lf 131407411994831) (lf 131407411994831)) (lf 229387)) (node (node (lf 1053936882281627786) (lf 136355548954736) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1761367) (lf 1130525562327777302) (lf 1761367) (lf 1761367)) (node (lf 140754200477880) (lf 936853187506864170) (lf 140754200477880) (lf 140754200477880)) (lf 1053936877918584843)) (node (node (lf 11437512780695877238806) (lf 109956263641146) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826911) (lf 16845881528) (lf 1826911) (lf 1826911)) (lf 3244315) (lf 126453166162004))))) (node (node (node (node (node (lf 155653) (lf 981902375571374166) (lf 155653) (lf 155653)) (node (lf 105015642841239) (lf 1053952271081603130) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025195735) (lf 130854232694894) (lf 123710025195735) (lf 123710025195735)) (lf 3522845)) (node (node (lf 1302667) (lf 1117002666804314140) (lf 1302667) (lf 1302667)) (node (lf 55530505183301) (lf 8634058121173113978952) (lf 55530505183301) (lf 55530505183301)) (node (lf 8121016421) (lf 7453178237092054122508) (lf 8121016421) (lf 8121016421)) (lf 3424597)) (node (node (lf 1302559) (lf 109964048269376) (lf 1302559) (lf 1302559)) (node (lf 59928820162635) (lf 8855491117547673960538) (lf 59928820162635) (lf 59928820162635)) (node (lf 131407344877774) (lf 909817289648668704) (lf 131407344877774) (lf 131407344877774)) (lf 105562444922908)) (node (node (lf 59926672416811) (lf 9150449846254446313516) (lf 59926672416811) (lf 59926672416811)) (node (lf 48934106488855) (lf 1130496975293464602) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056411) (lf 1071961176730878000) (lf 2056411) (lf 2056411)) (lf 100064886947894))) (node (node (node (lf 872488965) (lf 136354475368568) (lf 872488965) (lf 872488965)) (node (lf 16711622839) (lf 1080989262411497530) (lf 16711622839) (lf 16711622839)) (node (lf 141302345441489) (lf 1130525565817438282) (lf 141302345441489) (lf 141302345441489)) (lf 3244331)) (node (node (lf 5436219409) (lf 1117010363385823260) (lf 5436219409) (lf 5436219409)) (node (lf 98530627489893313900199942) (lf 119852807913548) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13355938164705535475754) (lf 1071957875780075532) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3457381)) (node (node (lf 10625612834976808796176) (lf 126457259802696) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 6375989323) (lf 16845881461) (lf 6375989323) (lf 6375989323)) (node (lf 1153054011731837136) (lf 1071967769371164704) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 12885426187)) (node (node (lf 1062944631225090188) (lf 123156845723692) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106603593) (lf 111058526748704) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249018097) (lf 107764488126532) (lf 17249018097) (lf 17249018097)) (lf 9328820282))) (node (node (node (lf 1188989884648439812) (lf 15301640220) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 4094009373) (lf 981890277923520576) (lf 4094009373) (lf 4094009373)) (node (lf 15504007363) (lf 7453250292487068925960) (lf 15504007363) (lf 15504007363)) (lf 3391803)) (node (node (lf 118209782210711) (lf 109962706092076) (lf 118209782210711) (lf 118209782210711)) (node (lf 44535120437257) (lf 1080990361923141708) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742765) (lf 104463671541782) (lf 7315742765) (lf 7315742765)) (lf 3506547)) (node (node (lf 15235113123) (lf 16107044948) (lf 15235113123) (lf 15235113123)) (node (lf 101553901283135817486237712) (lf 1130485979237498892) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056419) (lf 104465954029606) (lf 2056419) (lf 2056419)) (lf 15301640203)) (node (node (lf 11216124835161333678096) (lf 1026920777309962294) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1794139) (lf 101166210785318) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 972885284402954308) (lf 3514795) (lf 3514795)) (lf 1080969473014235200))) (node (node (node (lf 81000834017446539126980612) (lf 119852807700508) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 140750441873584) (lf 1053952271081635912) (lf 140750441873584) (lf 140750441873584)) (node (lf 1892455) (lf 882780298453483528) (lf 1892455) (lf 1892455)) (lf 3293511)) (node (node (lf 50029859659795) (lf 125356540198966) (lf 50029859659795) (lf 50029859659795)) (node (lf 118761216090248) (lf 1008926177660452950) (lf 118761216090248) (lf 118761216090248)) (node (lf 7584211047) (lf 855777398023864346) (lf 7584211047) (lf 7584211047)) (lf 3506557)) (node (node (lf 100066766635142) (lf 16107962480) (lf 100066766635142) (lf 100066766635142)) (node (lf 5839167571) (lf 1130493676490096662) (lf 5839167571) (lf 5839167571)) (node (lf 974903) (lf 7674755353052736733222) (lf 974903) (lf 974903)) (lf 94567328743468)) (node (node (lf 1466531) (lf 8412679167994082541622) (lf 1466531) (lf 1466531)) (node (lf 9224362949183415074970) (lf 1130525563669954602) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244303) (lf 8191327260602071187536) (lf 3244303) (lf 3244303)) (lf 117656804573260)))) (node (node (node (node (lf 286731) (lf 1117010364392734806) (lf 286731) (lf 286731)) (node (lf 135801968320663) (lf 131948912148538) (lf 135801968320663) (lf 135801968320663)) (node (lf 123710025162911) (lf 138002266832970) (lf 123710025162911) (lf 123710025162911)) (lf 3277089)) (node (node (lf 1695903) (lf 131948912148508) (lf 1695903) (lf 1695903)) (node (lf 97926090784102505085681668) (lf 1053965471529648200) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8121016393) (lf 828753600296828940) (lf 8121016393) (lf 8121016393)) (lf 3227993)) (node (node (lf 2080595991) (lf 119859653066816) (lf 2080595991) (lf 2080595991)) (node (lf 59928551710733) (lf 1080990369439416422) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584210993) (lf 909823886718533664) (lf 7584210993) (lf 7584210993)) (lf 119856096296988)) (node (node (lf 90673421238059478307651620) (lf 1008916279237083180) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 65426780905495) (lf 137999044624410) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056429) (lf 972874282441424944) (lf 2056429) (lf 2056429)) (lf 123157516566539))) (node (node (node (lf 4630618117) (lf 1053968765970890854) (lf 4630618117) (lf 4630618117)) (node (lf 33539064422427) (lf 1117024657037197370) (lf 33539064422427) (lf 33539064422427)) (node (lf 1153045214564942032) (lf 7453115184498247565320) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3391789)) (node (node (lf 11879456905) (lf 131956428636188) (lf 11879456905) (lf 11879456905)) (node (lf 1646665) (lf 128649974677580) (lf 1646665) (lf 1646665)) (node (lf 131407411962059) (lf 7453178242589612261398) (lf 131407411962059) (lf 131407411962059)) (lf 3391851)) (node (node (lf 1335331) (lf 688204) (lf 1335331) (lf 1335331)) (node (lf 7449862223) (lf 1130493675550572552) (lf 7449862223) (lf 7449862223)) (node (lf 1153054011731607728) (lf 828755800930730020) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 1138764)) (node (node (lf 7449485359) (lf 9150548925446248644652) (lf 7449485359) (lf 7449485359)) (node (lf 1549304248486510664) (lf 138004682096672) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 17248952513) (lf 111063023042630) (lf 17248952513) (lf 17248952513)) (lf 125351036928011))) (node (node (node (lf 106507) (lf 94561892663324) (lf 106507) (lf 106507)) (node (lf 12886466718) (lf 8412679173491640680512) (lf 12886466718) (lf 12886466718)) (node (lf 1876069) (lf 882806691161735176) (lf 1876069) (lf 1876069)) (lf 3522875)) (node (node (lf 1777815) (lf 119858310889516) (lf 1777815) (lf 1777815)) (node (lf 5973352521) (lf 123159664312404) (lf 5973352521) (lf 5973352521)) (node (lf 7315693645) (lf 909809593067552790) (lf 7315693645) (lf 7315693645)) (lf 3408249)) (node (node (lf 11611185315) (lf 126458199326806) (lf 11611185315) (lf 11611185315)) (node (lf 132506252353743) (lf 1130496974353940492) (lf 132506252353743) (lf 132506252353743)) (node (lf 1859763) (lf 936849888703545382) (lf 1859763) (lf 1859763)) (lf 15704612970)) (node (node (lf 132503030833297) (lf 7896107283534492270646) (lf 132503030833297) (lf 132503030833297)) (node (lf 50033349713947) (lf 1130514568285077542) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211529) (lf 122058542137414) (lf 3211529) (lf 3211529)) (lf 109960491532360))) (node (node (node (lf 11543879818) (lf 900825483422728220) (lf 11543879818) (lf 11543879818)) (node (lf 5033746499) (lf 981894675970031688) (lf 5033746499) (lf 5033746499)) (node (lf 6912794663) (lf 936823494653034504) (lf 6912794663) (lf 6912794663)) (lf 3244363)) (node (node (lf 85232590831888008332066826) (lf 136351656640566) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 99739700883462732043010058) (lf 1080987070233444438) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076833871) (lf 104465953931290) (lf 61030076833871) (lf 61030076833871)) (lf 3408255)) (node (node (lf 1400875) (lf 131956697071716) (lf 1400875) (lf 1400875)) (node (lf 14430134467) (lf 138001058545686) (lf 14430134467) (lf 14430134467)) (node (lf 16577781975) (lf 828759099868315690) (lf 16577781975) (lf 16577781975)) (lf 981879282806915083)) (node (node (lf 1515685) (lf 1035951071812173878) (lf 1515685) (lf 1515685)) (node (lf 6241869901) (lf 138001461411888) (lf 6241869901) (lf 6241869901)) (lf 3162391) (lf 125353654517836)))) (node (node (node (node (lf 548899) (lf 1035947770391609434) (lf 548899) (lf 548899)) (node (lf 9076626847213796245654) (lf 136347495596090) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008928926708908190) (lf 138004682752110) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3162407)) (node (node (lf 2214731789) (lf 15033073692) (lf 2214731789) (lf 2214731789)) (node (lf 125357748953282) (lf 8634103157169387765832) (lf 125357748953282) (lf 125357748953282)) (node (lf 8121098313) (lf 855780695619272716) (lf 8121098313) (lf 8121098313)) (lf 3473755)) (node (node (lf 12819095707) (lf 131954281152576) (lf 12819095707) (lf 12819095707)) (node (lf 100344827939107644646129676) (lf 8855491123045232099428) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13577312605488510795824) (lf 111063023042592) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 131950724382748)) (node (node (lf 97318390292645) (lf 94563637755948) (lf 97318390292645) (lf 97318390292645)) (node (lf 135804653068439) (lf 1130534358689366042) (lf 135804653068439) (lf 135804653068439)) (node (lf 1941725) (lf 8191327243009885143088) (lf 1941725) (lf 1941725)) (lf 1035927979182309430))) (node (node (node (lf 581639) (lf 12214255644) (lf 581639) (lf 581639)) (node (lf 1414163272302936090) (lf 8043681241621995257920) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 6913040483) (lf 7453178234893030866952) (lf 6913040483) (lf 6913040483)) (lf 3244337)) (node (node (lf 1237015) (lf 1117018059967332380) (lf 1237015) (lf 1237015)) (node (lf 40136939708425) (lf 1117010363385823308) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234498218) (lf 7231916392896497319958) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3309935)) (node (node (lf 11208532131) (lf 15435874380) (lf 11208532131) (lf 11208532131)) (node (lf 14966972619) (lf 138001058430984) (lf 14966972619) (lf 14966972619)) (node (lf 974947) (lf 909831589339938852) (lf 974947) (lf 974947)) (lf 14362402902)) (node (node (lf 1450033) (lf 1117015864433901612) (lf 1450033) (lf 1450033)) (node (lf 136903762043081) (lf 138001058660388) (lf 136903762043081) (lf 136903762043081)) (node (lf 3195139) (lf 130854232637510) (lf 3195139) (lf 3195139)) (lf 131948912001035))) (node (node (node (lf 1155211) (lf 94563637493788) (lf 1155211) (lf 1155211)) (node (lf 1441187618913386528) (lf 1117015865776078912) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6778560549) (lf 972878683709308936) (lf 6778560549) (lf 6778560549)) (lf 3440961)) (node (node (lf 1777849) (lf 131952938975276) (lf 1777849) (lf 1777849)) (node (lf 119311039013061) (lf 1117012562409111636) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906726117) (lf 8191264178321450680342) (lf 15906726117) (lf 15906726117)) (lf 3539321)) (node (node (lf 125355869642914) (lf 125358956118106) (lf 125355869642914) (lf 125355869642914)) (node (lf 132506252353681) (lf 138001461116940) (lf 132506252353681) (lf 132506252353681)) (node (lf 958565) (lf 104464745283622) (lf 958565) (lf 958565)) (lf 16643981319)) (node (node (lf 131953275011216) (lf 8486403093894271664182) (lf 131953275011216) (lf 131953275011216)) (node (lf 122610379350219) (lf 1130500274902138922) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326217) (lf 936856480001867844) (lf 3326217) (lf 3326217)) (lf 981894679258415176))) (node (node (node (lf 647179) (lf 1116998268757737500) (lf 647179) (lf 647179)) (node (lf 14161584323) (lf 1080973869248577608) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941351) (lf 8781559980984648679432) (lf 135805726941351) (lf 135805726941351)) (lf 3490125)) (node (node (lf 18143888236557) (lf 14362001466) (lf 18143888236557) (lf 18143888236557)) (node (lf 129207314768067) (lf 9150639020528540401750) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192090855) (lf 936849887898239002) (lf 132507192090855) (lf 132507192090855)) (lf 117656804573195)) (node (node (lf 90068884532267570048622602) (lf 136354877866086) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12544308438262711230546) (lf 1130514567211335702) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2039929) (lf 909828291207708714) (lf 2039929) (lf 2039929)) (lf 1026915279751708683)) (node (node (lf 65424633159703) (lf 900825483422728250) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241755165) (lf 1130522265537675312) (lf 6241755165) (lf 6241755165)) (lf 3326231) (lf 119855827861588)))) (node (node (node (node (lf 1335435) (lf 125359359090788) (lf 1335435) (lf 1335435)) (node (lf 1515703) (lf 1117010363385823290) (lf 1515703) (lf 1515703)) (node (lf 123710025212113) (lf 138003608223814) (lf 123710025212113) (lf 123710025212113)) (lf 3309863)) (node (node (lf 3288473609) (lf 136347495596060) (lf 3288473609) (lf 3288473609)) (node (lf 56630151028807) (lf 8855491107652069310536) (lf 56630151028807) (lf 56630151028807)) (node (lf 61030211084331) (lf 101164465569804) (lf 61030211084331) (lf 61030211084331)) (lf 3318163)) (node (node (lf 14966841503) (lf 117661166649416) (lf 14966841503) (lf 14966841503)) (node (lf 5436465223) (lf 9150639029324633423974) (lf 5436465223) (lf 5436465223)) (node (lf 141303419363505) (lf 118753161953312) (lf 141303419363505) (lf 141303419363505)) (lf 12214919222)) (node (node (lf 130304007577765) (lf 1053936877918847020) (lf 130304007577765) (lf 130304007577765)) (node (lf 1108004270019068054) (lf 138000520839200) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 25636552814) (lf 111063426596938) (lf 25636552814) (lf 25636552814)) (lf 1116992772475125814))) (node (node (node (lf 1122313) (lf 622620) (lf 1122313) (lf 1122313)) (node (lf 4094124077) (lf 9150485886046581620800) (lf 4094124077) (lf 4094124077)) (node (lf 15772459235) (lf 828753600028393480) (lf 15772459235) (lf 15772459235)) (lf 3408183)) (node (node (lf 84023517546408279781031942) (lf 1117024657037197340) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5973286983) (lf 1053967664244621388) (lf 5973286983) (lf 5973286983)) (node (lf 1941613) (lf 8191147084731138834454) (lf 1941613) (lf 1941613)) (lf 3482023)) (node (node (lf 11476983971) (lf 1835092) (lf 11476983971) (lf 11476983971)) (node (lf 62127843434569) (lf 1130517864806744072) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056439) (lf 828755801064947750) (lf 2056439) (lf 2056439)) (lf 1835015)) (node (node (lf 62126769446957) (lf 8855491092258906521644) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101272265) (lf 1130525563267301412) (lf 15101272265) (lf 15101272265)) (node (lf 3293443) (lf 1071971072872398928) (lf 3293443) (lf 3293443)) (lf 963875882702389312))) (node (node (node (lf 1155085) (lf 1116987273641295900) (lf 1155085) (lf 1155085)) (node (lf 141300197695665) (lf 963880277192048712) (lf 141300197695665) (lf 141300197695665)) (node (lf 129757741858980) (lf 909831587460890632) (lf 129757741858980) (lf 129757741858980)) (lf 3162439)) (node (node (lf 50029859676187) (lf 12214501430) (lf 50029859676187) (lf 50029859676187)) (node (lf 118761216090308) (lf 1080989262411497556) (lf 118761216090308) (lf 118761216090308)) (node (lf 15906676909) (lf 7453223280784909303834) (lf 15906676909) (lf 15906676909)) (lf 3391869)) (node (node (lf 10847144912192639614982) (lf 136354072559706) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1080987069898670224) (lf 1130525561656688652) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8121147479) (lf 909818389160575014) (lf 8121147479) (lf 8121147479)) (lf 819749693805658123)) (node (node (lf 3959873587) (lf 123157516812342) (lf 3959873587) (lf 3959873587)) (node (lf 122610245001371) (lf 138000118366250) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 8191327254005001420868) (lf 3260685) (lf 3260685)) (lf 1053952273296474184))) (node (node (node (lf 1187979) (lf 981894675969933340) (lf 1187979) (lf 1187979)) (node (lf 1017928978064244931) (lf 8634040106774604464200) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 135255434215590) (lf 7453160222693544607756) (lf 135255434215590) (lf 135255434215590)) (lf 3260753)) (node (node (lf 33537319477261) (lf 15435874362) (lf 33537319477261) (lf 33537319477261)) (node (lf 1053962173398212746) (lf 1117015867520909402) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 131957436268774) (lf 1071961175254482970) (lf 131957436268774) (lf 131957436268774)) (lf 1138716)) (node (node (lf 128654337392778) (lf 864785690750566444) (lf 128654337392778) (lf 128654337392778)) (node (lf 48934106587207) (lf 1130534358420930582) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058410315055288) (lf 1071961176328224810) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 1053936880133685292)) (node (node (lf 101717107957927) (lf 109956800512058) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376087639) (lf 16845832262) (lf 6376087639) (lf 6376087639)) (lf 3277083) (lf 128652189450324))))) (node (node (node (node (node (lf 286725) (lf 123159664713814) (lf 286725) (lf 286725)) (node (lf 105015642742935) (lf 1117002666804314170) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025195727) (lf 138004682702958) (lf 123710025195727) (lf 123710025195727)) (lf 3178785)) (node (node (lf 1695883) (lf 119852807847964) (lf 1695883) (lf 1695883)) (node (lf 55531042054213) (lf 9150566955237920948296) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040457) (lf 101164465258508) (lf 6913040457) (lf 6913040457)) (lf 3473749)) (node (node (lf 2214846491) (lf 12885524544) (lf 2214846491) (lf 2214846491)) (node (lf 44535388921869) (lf 9150666044325327929434) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974385) (lf 101166210138144) (lf 1974385) (lf 1974385)) (lf 109960491499548)) (node (node (lf 24741897609229) (lf 900814488574951468) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641470487) (lf 1130500273828397082) (lf 52232641470487) (lf 52232641470487)) (node (lf 892989) (lf 7969876242132420296752) (lf 892989) (lf 892989)) (lf 963870384875814966))) (node (node (node (lf 2483101701) (lf 1053967664244621323) (lf 2483101701) (lf 2483101701)) (node (lf 1581241) (lf 1053968763756265530) (lf 1581241) (lf 1581241)) (node (lf 9445746397716005191888) (lf 1130534361910591562) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3260715)) (node (node (lf 9731940489) (lf 1080983764853276700) (lf 9731940489) (lf 9731940489)) (node (lf 98531217785703672605851654) (lf 15033073740) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13355938164705535279146) (lf 909804095509413900) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3506533)) (node (node (lf 1297054836638056464) (lf 128656283091016) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 7449731147) (lf 1130480481410842632) (lf 7449731147) (lf 7449731147)) (node (lf 1153054011731837104) (lf 972891874627551264) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 12886040640)) (node (node (lf 1062946280693858444) (lf 1026915279752036396) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526426882133) (lf 138002265882656) (lf 66526426882133) (lf 66526426882133)) (node (lf 17249018081) (lf 936856486981271620) (lf 17249018081) (lf 17249018081)) (lf 117657073008698))) (node (node (node (lf 1188989885118226438) (lf 15435874332) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 106115691372703) (lf 123158187900992) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007331) (lf 7453277314084833198088) (lf 15504007331) (lf 15504007331)) (lf 3440955)) (node (node (lf 963870386419851398) (lf 11543347244) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 5973286981) (lf 1080992560946430028) (lf 5973286981) (lf 5973286981)) (node (lf 7584194661) (lf 909831588400414742) (lf 7584194661) (lf 7584194661)) (lf 3539315)) (node (node (lf 1351717) (lf 16643981396) (lf 1351717) (lf 1351717)) (node (lf 12396716465226540187664) (lf 137998104789004) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056403) (lf 882806693175001126) (lf 2056403) (lf 2056403)) (lf 15301959780)) (node (node (lf 11216124835161333661712) (lf 9150449851752004452406) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 51133398212635) (lf 138001058676774) (lf 51133398212635) (lf 51133398212635)) (node (lf 3547567) (lf 111063425695814) (lf 3547567) (lf 3547567)) (lf 109956263641095))) (node (node (node (lf 94567664820362) (lf 125351036928028) (lf 94567664820362) (lf 94567664820362)) (node (lf 1597507) (lf 1080973869248512072) (lf 1597507) (lf 1597507)) (node (lf 6913024071) (lf 7674728314962298044424) (lf 6913024071) (lf 6913024071)) (lf 3342663)) (node (node (lf 50031738740763) (lf 126456051843126) (lf 50031738740763) (lf 50031738740763)) (node (lf 1663051) (lf 8634058128869695373398) (lf 1663051) (lf 1663051)) (node (lf 62129856897103) (lf 7453250302382673575962) (lf 62129856897103) (lf 62129856897103)) (lf 3539325)) (node (node (lf 126455045701766) (lf 16644833400) (lf 126455045701766) (lf 126455045701766)) (node (lf 6107603027) (lf 1130494776001740822) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 8781559997477323096102) (lf 16712130791) (lf 16712130791)) (lf 94563637493771)) (node (node (lf 12282388643) (lf 8855401025763917086774) (lf 12282388643) (lf 12282388643)) (node (lf 9224371956382669815962) (lf 1130534359763107882) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260687) (lf 8781623070961850581072) (lf 3260687) (lf 3260687)) (lf 119856096297036)))) (node (node (node (node (lf 548875) (lf 123159933182042) (lf 548875) (lf 548875)) (node (lf 7010591510958326464662) (lf 136347495530554) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008928926708973774) (lf 138002669486160) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3178789)) (node (node (lf 927828394321723526) (lf 136347495530524) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 97926681079912863791333380) (lf 1080987069293920328) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8121098341) (lf 7453232280287582666764) (lf 8121098341) (lf 8121098341)) (lf 3277145)) (node (node (lf 6375596059) (lf 15033958464) (lf 6375596059) (lf 6375596059)) (node (lf 44535388872717) (lf 1080992568462671978) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856716849) (lf 12752191520) (lf 62129856716849) (lf 62129856716849)) (lf 15033524252)) (node (node (lf 90673421238059478307651596) (lf 8412616112101741101100) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 103367511432038939215151174) (lf 1130514567479771162) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056413) (lf 7674755358550294872112) (lf 2056413) (lf 2056413)) (lf 123157517262902))) (node (node (node (lf 73735) (lf 1080992562758418538) (lf 73735) (lf 73735)) (node (lf 32439015923739) (lf 900825483691229248) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153045214564909264) (lf 675614715594063880) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3457325)) (node (node (lf 14026940553) (lf 136354475212828) (lf 14026940553) (lf 14026940553)) (node (lf 44535120453701) (lf 131948912214092) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411765419) (lf 909809593067241494) (lf 131407411765419) (lf 131407411765419)) (lf 3457387)) (node (node (lf 2617548835) (lf 14630469708) (lf 2617548835) (lf 2617548835)) (node (lf 14027448523) (lf 1130494775062216712) (lf 14027448523) (lf 14027448523)) (node (lf 1153054011597390000) (lf 7453250307880231714852) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 1106004)) (node (node (lf 3154468903) (lf 1008926174841880620) (lf 3154468903) (lf 3154468903)) (node (lf 123709622509769) (lf 1130494776941264932) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248821441) (lf 114361557975110) (lf 17248821441) (lf 17248821441)) (lf 125353654517818))) (node (node (node (lf 221195) (lf 864785690750451740) (lf 221195) (lf 221195)) (node (lf 105565935550622) (lf 8634058116775067467840) (lf 105565935550622) (lf 105565935550622)) (node (lf 7315693667) (lf 101164197134344) (lf 7315693667) (lf 7315693667)) (lf 3350935)) (node (node (lf 12416376969) (lf 15033794604) (lf 12416376969) (lf 12416376969)) (node (lf 48933703852041) (lf 1026938369496236116) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693613) (lf 936831191234428950) (lf 7315693613) (lf 7315693613)) (lf 3424633)) (node (node (lf 125905692565667) (lf 131955757547606) (lf 125905692565667) (lf 125905692565667)) (node (lf 132506252353737) (lf 1130500272888872972) (lf 132506252353737) (lf 132506252353737)) (node (lf 1728691) (lf 972878685722574886) (lf 1728691) (lf 1728691)) (lf 16107044871)) (node (node (lf 132504104607889) (lf 8043681236124437119030) (lf 132504104607889) (lf 132504104607889)) (node (lf 12765570287955625001034) (lf 1130517866820010022) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3227913) (lf 130854635290694) (lf 3227913) (lf 3227913)) (lf 109960223162440))) (node (node (node (lf 253969) (lf 981890277923356700) (lf 253969) (lf 253969)) (node (lf 5570650179) (lf 123158724771912) (lf 5570650179) (lf 5570650179)) (node (lf 65428391780423) (lf 972852292208869384) (lf 65428391780423) (lf 65428391780423)) (lf 3293515)) (node (node (lf 10604470410) (lf 12885426234) (lf 10604470410) (lf 10604470410)) (node (lf 99740291233317385855918090) (lf 1117015867252473942) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7449960527) (lf 882806692369694746) (lf 7449960527) (lf 7449960527)) (lf 3441023)) (node (node (lf 58827831877675) (lf 136354743648356) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698569923) (lf 138001461198870) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 855780697632538666) (lf 16577781943) (lf 16577781943)) (lf 981879286095626284)) (node (node (lf 12349489316) (lf 1117015865104990262) (lf 12349489316) (lf 12349489316)) (node (lf 6241869853) (lf 138000521019440) (lf 6241869853) (lf 6241869853)) (lf 3227927) (lf 128652189450316)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053962168901124186) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9076653869361651826838) (lf 981902372551442490) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008928926440472734) (lf 1130517868833275972) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3211559)) (node (node (lf 3288473613) (lf 125351037141020) (lf 3288473613) (lf 3288473613)) (node (lf 125357748953282) (lf 9150611991234194735176) (lf 125357748953282) (lf 125357748953282)) (node (lf 1621357445350457416) (lf 7453277316283856453644) (lf 1621357445350457416) (lf 1621357445350457416)) (lf 3490139)) (node (node (lf 14966579355) (lf 136352327729216) (lf 14966579355) (lf 14966579355)) (node (lf 100344827939109294114897932) (lf 9150639028225121796196) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507192107217) (lf 122058139484192) (lf 132507192107217) (lf 132507192107217)) (lf 136347495137287)) (node (node (lf 97318390292621) (lf 981879282807177260) (lf 97318390292621) (lf 97318390292621)) (node (lf 1108007568621101266) (lf 137999715434528) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 140754267504860) (lf 8781623053369664536624) (lf 140754267504860) (lf 140754267504860)) (lf 1053942377691824182))) (node (node (node (lf 1122439) (lf 475164) (lf 1122439) (lf 1122439)) (node (lf 11584825526706189451290) (lf 1008916280579260480) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 7181475939) (lf 909801896485847048) (lf 7181475939) (lf 7181475939)) (lf 3260721)) (node (node (lf 10256632915856606773254) (lf 1053968763756265500) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 48933703852103) (lf 1117012562409111628) (lf 48933703852103) (lf 48933703852103)) (node (lf 9224444023324234301610) (lf 792716002487304214) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342703)) (node (node (lf 11476967587) (lf 16107044940) (lf 11476967587) (lf 11476967587)) (node (lf 16040714443) (lf 138001461084168) (lf 16040714443) (lf 16040714443)) (node (lf 974899) (lf 909817289648947236) (lf 974899) (lf 974899)) (lf 14362001419)) (node (node (lf 35737416622125) (lf 8634103141776224976940) (lf 35737416622125) (lf 35737416622125)) (node (lf 14564384969) (lf 138001461313572) (lf 14564384969) (lf 14564384969)) (node (lf 3219847) (lf 936859785516154954) (lf 3219847) (lf 3219847)) (lf 131950724382778))) (node (node (node (lf 1269899) (lf 981879282806915100) (lf 1269899) (lf 1269899)) (node (lf 175926223011888) (lf 8855464081656258527296) (lf 175926223011888) (lf 175926223011888)) (node (lf 107598678076771388835266596) (lf 999900281473581064) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522881)) (node (node (lf 14564139145) (lf 136350985551916) (lf 14564139145) (lf 14564139145)) (node (lf 114912455598217) (lf 128657893703764) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726061) (lf 7969930271034297679894) (lf 15906726061) (lf 15906726061)) (lf 3187075)) (node (node (lf 1368103) (lf 126458467762266) (lf 1368103) (lf 1368103)) (node (lf 1080987069898670280) (lf 137998105100300) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 958549) (lf 909831589474156582) (lf 958549) (lf 958549)) (lf 16644104312)) (node (node (lf 1080969475564863632) (lf 8633977046484216512566) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 121510733373595) (lf 138001058709546) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178765) (lf 972885277557702724) (lf 3178765) (lf 3178765)) (lf 123158725222472))) (node (node (node (lf 385055) (lf 109956263641116) (lf 385055) (lf 385055)) (node (lf 15235326147) (lf 1117002666804412488) (lf 15235326147) (lf 15235326147)) (node (lf 135255904018658) (lf 7969930263337716285448) (lf 135255904018658) (lf 135255904018658)) (lf 3178833)) (node (node (lf 51129505521691) (lf 14630469690) (lf 51129505521691) (lf 51129505521691)) (node (lf 1053962173398212802) (lf 9150666042126304673878) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 132507192090831) (lf 972878684917268506) (lf 132507192090831) (lf 132507192090831)) (lf 15033491467)) (node (node (lf 94569476931722) (lf 131957099724906) (lf 94569476931722) (lf 94569476931722)) (node (lf 12544308438262509879364) (lf 1130517865746268182) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1693419988264583256) (lf 936849888971980842) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1026915282369413164)) (node (node (lf 1396180759362289702) (lf 1026926274868150330) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 15101305051) (lf 1130525564072607792) (lf 15101305051) (lf 15101305051)) (lf 3162395) (lf 15033524308)))) (node (node (node (node (lf 1597579) (lf 126458870718566) (lf 1597579) (lf 1597579)) (node (lf 16711622839) (lf 123159932780602) (lf 16711622839) (lf 16711622839)) (node (lf 123710025179345) (lf 138004682096710) (lf 123710025179345) (lf 123710025179345)) (lf 3326247)) (node (node (lf 5435957257) (lf 981902372551442460) (lf 5435957257) (lf 5435957257)) (node (lf 56630687899719) (lf 9150639012831959007304) (lf 56630687899719) (lf 56630687899719)) (node (lf 59930565173291) (lf 909828289194442764) (lf 59930565173291) (lf 59930565173291)) (lf 3342687)) (node (node (lf 999903581552459926) (lf 119860189937736) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 6376005711) (lf 9150666050922397696102) (lf 6376005711) (lf 6376005711)) (node (lf 132507191877809) (lf 936859778536783904) (lf 132507191877809) (lf 132507191877809)) (lf 475147)) (node (node (lf 792728653582860428) (lf 1080958476085723180) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1108007568621101206) (lf 16845832224) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 25636552798) (lf 118760007991384) (lf 25636552798) (lf 25636552798)) (lf 105562444922938))) (node (node (node (lf 1188959098322862084) (lf 688156) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 4094124061) (lf 105558754033728) (lf 4094124061) (lf 4094124061)) (node (lf 15369789635) (lf 747672309632122888) (lf 15369789635) (lf 15369789635)) (lf 3424567)) (node (node (lf 12282224791) (lf 100067101294636) (lf 12282224791) (lf 12282224791)) (node (lf 48933166964745) (lf 1080989262411497548) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584194667) (lf 882806692101259286) (lf 7584194667) (lf 7584194667)) (lf 3359091)) (node (node (lf 12013854883) (lf 15301640276) (lf 12013854883) (lf 12013854883)) (node (lf 62127843418185) (lf 1130522262853320712) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023651) (lf 7453250308979743342630) (lf 2023651) (lf 2023651)) (lf 1835143)) (node (node (lf 62125695672337) (lf 9150638997438796218412) (lf 62125695672337) (lf 62125695672337)) (node (lf 16711950553) (lf 1130534359360454692) (lf 16711950553) (lf 16711950553)) (node (lf 3318163) (lf 999917876880851032) (lf 3318163) (lf 3318163)) (lf 981890281211904064))) (node (node (node (lf 42334217805837) (lf 900819985864507420) (lf 42334217805837) (lf 42334217805837)) (node (lf 106115624272048) (lf 981894675969966152) (lf 106115624272048) (lf 106115624272048)) (node (lf 125909249589412) (lf 936853185225162760) (lf 125909249589412) (lf 125909249589412)) (lf 3211591)) (node (node (lf 32437539397651) (lf 117659958689846) (lf 32437539397651) (lf 32437539397651)) (node (lf 972891882211803272) (lf 1117018059967332436) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1957999) (lf 828753601236353050) (lf 1957999) (lf 1957999)) (lf 3416479)) (node (node (lf 10847144912193109417990) (lf 15302656100) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8855446076609906933904) (lf 1130534357749841932) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8121147447) (lf 936839987327451174) (lf 8121147447) (lf 8121147447)) (lf 819749699509993516)) (node (node (lf 3691405347) (lf 1026920777310175286) (lf 3691405347) (lf 3691405347)) (node (lf 9224371956933029675210) (lf 909820591069544490) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293453) (lf 936859778536783942) (lf 3293453) (lf 3293453)) (lf 1117002666804314119))) (node (node (node (lf 1187975) (lf 123158724673564) (lf 1187975) (lf 1187975)) (node (lf 1613893) (lf 9150548940839411433544) (lf 1613893) (lf 1613893)) (node (lf 135255904018598) (lf 8191029985643268849676) (lf 135255904018598) (lf 135255904018598)) (lf 3342673)) (node (node (lf 51129505521677) (lf 15704342586) (lf 51129505521677) (lf 51129505521677)) (node (lf 1053962173196812426) (lf 8855464095949909688410) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1080995317913796814) (lf 7674755346455666966554) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 94567328481308)) (node (node (lf 1417261) (lf 94563637608492) (lf 1417261) (lf 1417261)) (node (lf 52232775721031) (lf 137999044313114) (lf 52232775721031) (lf 52232775721031)) (node (lf 136905708208312) (lf 909820588183830570) (lf 136905708208312) (lf 136905708208312)) (lf 1080958477897957420)) (node (node (lf 105015777091751) (lf 963880277192015930) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376087631) (lf 138002266783818) (lf 6376087631) (lf 6376087631)) (lf 3293467) (lf 131950724382804))))) (node (node (node (node (node (lf 548869) (lf 1026938372113596502) (lf 548869) (lf 548869)) (node (lf 135802505322663) (lf 126450682921018) (lf 135802505322663) (lf 135802505322663)) (node (lf 123710025195679) (lf 138001864179780) (lf 123710025195679) (lf 123710025195679)) (lf 3211553)) (node (node (lf 1302663) (lf 15033008156) (lf 1302663) (lf 1302663)) (node (lf 55531042086981) (lf 1026943873765376072) (lf 55531042086981) (lf 55531042086981)) (node (lf 8121098343) (lf 909804095509102604) (lf 8121098343) (lf 8121098343)) (lf 3490133)) (node (node (lf 2214846487) (lf 12885590080) (lf 2214846487) (lf 2214846487)) (node (lf 42336231399437) (lf 1035953273654001764) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211053) (lf 909818389160312864) (lf 7584211053) (lf 7584211053)) (lf 9328754716)) (node (node (lf 33538124898317) (lf 900814489111822380) (lf 33538124898317) (lf 33538124898317)) (node (lf 47834326425623) (lf 138001058578458) (lf 47834326425623) (lf 47834326425623)) (node (lf 1711431637323710524) (lf 909823886718713904) (lf 1711431637323710524) (lf 1711431637323710524)) (lf 963870385144250422))) (node (node (node (lf 4630585349) (lf 1053967666459263076) (lf 4630585349) (lf 4630585349)) (node (lf 16711688377) (lf 1080990361923141690) (lf 16711688377) (lf 16711688377)) (node (lf 1013431976714764496) (lf 1130525566220091472) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3309867)) (node (node (lf 11879456909) (lf 1117012562409111580) (lf 11879456909) (lf 11879456909)) (node (lf 98531217821735768226848774) (lf 125351037141068) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13355929156955920744490) (lf 8191264172823892541452) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3342697)) (node (node (lf 10625612834976808796176) (lf 131954818023496) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 6375989319) (lf 1130488177992351752) (lf 6375989319) (lf 6375989319)) (node (lf 1085498367919390896) (lf 828753601907441700) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 13422878792)) (node (node (lf 3288719403) (lf 1053936877918912556) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882121) (lf 138002668584992) (lf 66526426882121) (lf 66526426882121)) (node (lf 17249018049) (lf 972885284000301124) (lf 17249018049) (lf 17249018049)) (lf 119856096297018))) (node (node (node (lf 13490069641) (lf 16107044892) (lf 13490069641) (lf 13490069641)) (node (lf 105565935550622) (lf 1026926274868314176) (lf 105565935550622) (lf 105565935550622)) (node (lf 15772442819) (lf 7969786148149640167432) (lf 15772442819) (lf 15772442819)) (lf 3473723)) (node (node (lf 1237129) (lf 11543412780) (lf 1237129) (lf 1237129)) (node (lf 48933166948361) (lf 1117021358502264908) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584194637) (lf 972881983183716374) (lf 7584194637) (lf 7584194637)) (lf 3252619)) (node (node (lf 1315075282931302404) (lf 15034138710) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 123709085573321) (lf 1130493675819008012) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056371) (lf 101166210400294) (lf 2056371) (lf 2056371)) (lf 15435874315)) (node (node (lf 106114751766673) (lf 900819986133090358) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232909905947) (lf 138001461329958) (lf 52232909905947) (lf 52232909905947)) (node (lf 3383707) (lf 114361960628294) (lf 3383707) (lf 3383707)) (lf 109960223096904))) (node (node (node (lf 9664831626) (lf 128649974464540) (lf 9664831626) (lf 9664831626)) (node (lf 4765294659) (lf 1117002666804346952) (lf 4765294659) (lf 4765294659)) (node (lf 7449927751) (lf 7969876220142187741192) (lf 7449927751) (lf 7449927751)) (lf 3162443)) (node (node (lf 50031738707987) (lf 128655075131446) (lf 50031738707987) (lf 50031738707987)) (node (lf 50032947060803) (lf 1026943874704900182) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584210991) (lf 7453277323980437848090) (lf 7584210991) (lf 7584210991)) (lf 3359103)) (node (node (lf 1035927981061849222) (lf 126459138850916) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6107619411) (lf 1130496975025029142) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 7969930279830390702118) (lf 16712130775) (lf 16712130775)) (lf 94567328809004)) (node (node (lf 12416606373) (lf 9150548930943806783542) (lf 12416606373) (lf 12416606373)) (node (lf 1810525) (lf 138001058758704) (lf 1810525) (lf 1810525)) (lf 3293455) (lf 15033524300)))) (node (node (node (node (lf 286739) (lf 1026940571136852058) (lf 286739) (lf 286739)) (node (lf 9076653869361651925158) (lf 15033073722) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8265145767599913156766) (lf 138003206357080) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3195173)) (node (node (lf 1187857) (lf 117653516222492) (lf 1187857) (lf 1187857)) (node (lf 125907571876035) (lf 1117015866312949832) (lf 125907571876035) (lf 125907571876035)) (node (lf 7584129097) (lf 828755799320117260) (lf 7584129097) (lf 7584129097)) (lf 3359067)) (node (node (lf 6375596055) (lf 125357211287616) (lf 6375596055) (lf 6375596055)) (node (lf 51132727140365) (lf 1117024664016584816) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584194609) (lf 107764488110112) (lf 7584194609) (lf 7584194609)) (lf 125353654517788)) (node (node (lf 90673421238057828838834188) (lf 8633977040986658373676) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 122610110881943) (lf 1130522264061280282) (lf 122610110881943) (lf 122610110881943)) (node (lf 2105581) (lf 7969903263730184568880) (lf 2105581) (lf 2105581)) (lf 1026920777309929483))) (node (node (node (lf 188423) (lf 1117024658312331376) (lf 188423) (lf 188423)) (node (lf 1414163272303001642) (lf 900825484228100160) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 1153045214430691536) (lf 7453160220494521352200) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3178801)) (node (node (lf 14027202705) (lf 1053967664244621340) (lf 14027202705) (lf 14027202705)) (node (lf 48933166964805) (lf 136347495596108) (lf 48933166964805) (lf 48933166964805)) (node (lf 129207851638955) (lf 828753600967917590) (lf 129207851638955) (lf 129207851638955)) (lf 3506539)) (node (node (lf 2885984291) (lf 1835084) (lf 2885984291) (lf 2885984291)) (node (lf 14966989007) (lf 1130496974085505032) (lf 14966989007) (lf 14966989007)) (node (lf 974965) (lf 7453277329477995986980) (lf 974965) (lf 974965)) (lf 688139)) (node (node (lf 7449468971) (lf 8634058105779951190060) (lf 7449468971) (lf 7449468971)) (node (lf 136904298930391) (lf 1130496975964553252) (lf 136904298930391) (lf 136904298930391)) (node (lf 3162371) (lf 118759604551750) (lf 3162371) (lf 3162371)) (lf 126453166161978))) (node (node (node (lf 352267) (lf 900814488306286620) (lf 352267) (lf 352267)) (node (lf 12819284126) (lf 1026943873228505152) (lf 12819284126) (lf 12819284126)) (node (lf 6778806341) (lf 909828288926007304) (lf 6778806341) (lf 6778806341)) (lf 3375425)) (node (node (lf 1515657) (lf 125355869110316) (lf 1515657) (lf 1515657)) (node (lf 5436416009) (lf 1053959967663112276) (lf 5436416009) (lf 5436416009)) (node (lf 7315497005) (lf 972859988790263830) (lf 7315497005) (lf 7315497005)) (lf 3449251)) (node (node (lf 15369281699) (lf 136353804124246) (lf 15369281699) (lf 15369281699)) (node (lf 123709085524113) (lf 138001058463756) (lf 123709085524113) (lf 123709085524113)) (node (lf 1126035161941164210) (lf 999900283486847014) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 16107044875)) (node (node (lf 105564995944592) (lf 1008916279908171830) (lf 105564995944592) (lf 105564995944592)) (node (lf 12765570287955625000986) (lf 1130522264866586662) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3260681) (lf 972891881472720976) (lf 3260681) (lf 3260681)) (lf 963880280480464968))) (node (node (node (lf 647185) (lf 123158187737116) (lf 647185) (lf 647185)) (node (lf 6644392003) (lf 1026930672914825288) (lf 6644392003) (lf 6644392003)) (node (lf 61029808136231) (lf 999873890375745544) (lf 61029808136231) (lf 61029808136231)) (lf 3375437)) (node (node (lf 14631002250) (lf 13422362682) (lf 14631002250) (lf 14631002250)) (node (lf 99740291233317385788735498) (lf 8855464093750886432854) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960495) (lf 101165405093914) (lf 7449960495) (lf 7449960495)) (lf 3473791)) (node (node (lf 58827831894059) (lf 128658296356966) (lf 58827831894059) (lf 58827831894059)) (node (lf 119861130453186) (lf 1130511268676403222) (lf 119861130453186) (lf 119861130453186)) (node (lf 16577650871) (lf 7453277332776530870314) (lf 16577650871) (lf 16577650871)) (lf 123156845395979)) (node (node (lf 1499191) (lf 8855464076158700388406) (lf 1499191) (lf 1499191)) (node (lf 6241820749) (lf 1130514568956166192) (lf 6241820749) (lf 6241820749)) (lf 3277079) (lf 131950724382796)))) (node (node (node (node (lf 1335431) (lf 1080983766665396314) (lf 1335431) (lf 1335431)) (node (lf 9076653868811560468630) (lf 123159664312378) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1004422578034032798) (lf 138002265882694) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3227943)) (node (node (lf 5435957261) (lf 126450682986524) (lf 5435957261) (lf 5435957261)) (node (lf 15302435010) (lf 8634112164368642523208) (lf 15302435010) (lf 15302435010)) (node (lf 1621361844068057160) (lf 104465953816588) (lf 1621361844068057160) (lf 1621361844068057160)) (lf 3244383)) (node (node (lf 12819095703) (lf 13422395464) (lf 12819095703) (lf 12819095703)) (node (lf 1695823) (lf 9150666049822886068324) (lf 1695823) (lf 1695823)) (node (lf 132507192107185) (lf 111063425695776) (lf 132507192107185) (lf 132507192107185)) (lf 136348770959388)) (node (node (lf 95119232770189) (lf 123156845658156) (lf 95119232770189) (lf 95119232770189)) (node (lf 999917878962176150) (lf 137999849668640) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 7986864223) (lf 107764891713604) (lf 7986864223) (lf 7986864223)) (lf 1080963973643681803))) (node (node (node (lf 1237127) (lf 12885426204) (lf 1237127) (lf 1237127)) (node (lf 1414162721943142426) (lf 8412616123096857378880) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181492323) (lf 7453223270889304653832) (lf 7181492323) (lf 7181492323)) (lf 3309873)) (node (node (lf 10256777031044682629126) (lf 1080992560946429980) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 5436416071) (lf 128657893703756) (lf 5436416071) (lf 5436416071)) (node (lf 9224435015574619766954) (lf 7453277321781414592534) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3375473)) (node (node (lf 12013838499) (lf 16643981388) (lf 12013838499) (lf 12013838499)) (node (lf 16040845519) (lf 137997836664840) (lf 16040845519) (lf 16040845519)) (node (lf 679987) (lf 936838887815823396) (lf 679987) (lf 679987)) (lf 14362435670)) (node (node (lf 62126769446959) (lf 8855464070661142249516) (lf 62126769446959) (lf 62126769446959)) (node (lf 16711885015) (lf 137999715713060) (lf 16711885015) (lf 16711885015)) (node (lf 3227907) (lf 999910180299456586) (lf 3227907) (lf 3227907)) (lf 105562445021248))) (node (node (node (lf 1400971) (lf 1026915279751708700) (lf 1400971) (lf 1400971)) (node (lf 175926223011872) (lf 9150639008433912496192) (lf 175926223011872) (lf 175926223011872)) (node (lf 125909316706469) (lf 1071957875511640072) (lf 125909316706469) (lf 125909316706469)) (lf 3547567)) (node (node (lf 118759605059720) (lf 109963377180726) (lf 118759605059720) (lf 118759605059720)) (node (lf 119310502109321) (lf 131956428636244) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175177957) (lf 101165404782618) (lf 16175177957) (lf 16175177957)) (lf 3219847)) (node (node (lf 10846928735012479320070) (lf 128657491050586) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1008921229322158224) (lf 1130514566540247052) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023543) (lf 1071961176059789350) (lf 2023543) (lf 2023543)) (lf 16643981323)) (node (node (lf 131954281685136) (lf 9150485880549023481910) (lf 131954281685136) (lf 131954281685136)) (node (lf 122610245066955) (lf 138001461362730) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 999906875724578884) (lf 3195149) (lf 3195149)) (lf 1026930675263766600))) (node (node (node (lf 647199) (lf 109956800512028) (lf 647199) (lf 647199)) (node (lf 14161633475) (lf 1008923977697640520) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720846502) (lf 8191327221019652587528) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3211601)) (node (node (lf 33537051025421) (lf 1835066) (lf 33537051025421) (lf 33537051025421)) (node (lf 981897982089117834) (lf 1053965472737607770) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507192058063) (lf 999900282681540634) (lf 132507192058063) (lf 132507192058063)) (lf 1105948)) (node (node (lf 128654404575370) (lf 136355146301546) (lf 128654404575370) (lf 128654404575370)) (node (lf 12544308438262711230532) (lf 1130522263792844822) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 140754200477912) (lf 909831589742592042) (lf 140754200477912) (lf 140754200477912)) (lf 1035922481624170540)) (node (node (lf 1396180759362289686) (lf 1116998268757737530) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 15034196186) (lf 1130534360165761072) (lf 15034196186) (lf 15034196186)) (lf 3195163) (lf 125353654517844)))) (node (node (node (node (lf 1597603) (lf 128657893974122) (lf 1597603) (lf 1597603)) (node (lf 12953526455) (lf 1035947767908483130) (lf 12953526455) (lf 12953526455)) (node (lf 141302345490641) (lf 1130517869235929162) (lf 141302345490641) (lf 141302345490641)) (lf 3162411)) (node (node (lf 3288604689) (lf 123159664312348) (lf 3288604689) (lf 3288604689)) (node (lf 47834057990211) (lf 9150666034429723279432) (lf 47834057990211) (lf 47834057990211)) (node (lf 61030076604459) (lf 972878683977744396) (lf 61030076604459) (lf 61030076604459)) (lf 3514795)) (node (node (lf 35736342749213) (lf 15034024008) (lf 35736342749213) (lf 35736342749213)) (node (lf 7449747535) (lf 9150666053121420951658) (lf 7449747535) (lf 7449747535)) (node (lf 132507057660081) (lf 972888576092618784) (lf 132507057660081) (lf 132507057660081)) (lf 1138746)) (node (node (lf 1062946280693907620) (lf 1116987273641558060) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1108007568553951382) (lf 16845881376) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 25636487262) (lf 122058542874718) (lf 25636487262) (lf 25636487262)) (lf 109960491499578))) (node (node (node (lf 9740205138888510980100) (lf 14630469660) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4362575917) (lf 1116998268757835840) (lf 4362575917) (lf 4362575917)) (node (lf 15369789603) (lf 7453232278088559411208) (lf 15369789603) (lf 15369789603)) (lf 3522871)) (node (node (lf 14429708439) (lf 11543199788) (lf 14429708439) (lf 14429708439)) (node (lf 4899528713) (lf 1117018059967332428) (lf 4899528713) (lf 4899528713)) (node (lf 7315742821) (lf 101165136658454) (lf 7315742821) (lf 7315742821)) (lf 3391859)) (node (node (lf 15235080355) (lf 15435874388) (lf 15235080355) (lf 15235080355)) (node (lf 12396716465226540220488) (lf 1130525561388253192) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2023635) (lf 828759099599880230) (lf 2023635) (lf 2023635)) (lf 1835019)) (node (node (lf 11215908654132681342992) (lf 9150666019036560490540) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711885001) (lf 1130496976098770982) (lf 16711885001) (lf 16711885001)) (node (lf 3350935) (lf 1071975470918910040) (lf 3350935) (lf 3350935)) (lf 123158188351552))) (node (node (node (lf 80999653353768227677749252) (lf 105557411708956) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 140750441922744) (lf 123158724706376) (lf 140750441922744) (lf 140750441922744)) (node (lf 1062975421309026468) (lf 972881982244192264) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3227975)) (node (node (lf 50029725442067) (lf 119858981978166) (lf 50029725442067) (lf 50029725442067)) (node (lf 114362699776136) (lf 1117021358502264916) (lf 114362699776136) (lf 114362699776136)) (node (lf 62129856929895) (lf 7453232287984164061210) (lf 62129856929895) (lf 62129856929895)) (lf 3441021)) (node (node (lf 88859811120685952352403462) (lf 15436873830) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1080987069898621072) (lf 1130488178931875862) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 974951) (lf 972868784883286054) (lf 974951) (lf 974951)) (lf 94567328596012)) (node (node (lf 3959840787) (lf 1116992771199762486) (lf 3959840787) (lf 3959840787)) (node (lf 9224371956933029675162) (lf 1130514568553513002) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162383) (lf 972891874627551302) (lf 3162383) (lf 3162383)) (lf 1117002666804314123))) (node (node (node (lf 1302673) (lf 1026930672914726940) (lf 1302673) (lf 1302673)) (node (lf 55531042021443) (lf 1008926176720928840) (lf 55531042021443) (lf 55531042021443)) (node (lf 1108016365720846502) (lf 6272586616372495335436) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3375445)) (node (node (lf 10478164998020239958042) (lf 16107044922) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8634058124478159274122) (lf 8634112174264247173210) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131957436268750) (lf 8191264180520473935898) (lf 131957436268750) (lf 131957436268750)) (lf 100064886702108)) (node (node (lf 26941055131685) (lf 1116987273641410604) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232775720983) (lf 1130493676758532122) (lf 52232775720983) (lf 52232775720983)) (node (lf 140754200232120) (lf 909828291610361904) (lf 140754200232120) (lf 140754200232120)) (lf 100060658843659)) (node (node (lf 105015777091735) (lf 123158724673594) (lf 105015777091735) (lf 105015777091735)) (node (lf 6376087583) (lf 138002669437008) (lf 6376087583) (lf 6376087583)) (lf 3326235) (lf 136348502523988))))))
set_option maxRecDepth 524288 in
private def p26238 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x232c1fd88c89e2302c477a4f0f8662023274dc1a703522efa74cc02f17c62f6c74c810f1d353c360178b2f17b60afc0224f0b864e2f22784c07f01060192781cf03049d3b9e7738b5f020a2d82783c103173204147248b829cff05c403c8e7f0c413c1636a861e9cd3086c7344f038432092a2dcc251049116c601881ab00f2178c2dc86170bbe16c43178ec51cbe07bc124825109c6070a747c0570b0205dc0bd817d02563a3a780c25103853bfe03c8efd9d56397a77dc6c70c2d3be608b81ff049d3bde3048ef38d8e1732777c0c90b6a3bbc77b8b651de6041c5cb4eef809a3bba77bc09f172d3bce2da8b65005e301477b81ab00f2177c2f185b10b7218142f68b971de600bc05a81ef049209440944ef786522f2277ac02f00f23acc05d4ef381623bba778c6e90c813bbe7398b809ddb022c1274eeb8b061604774c05905f53b9e083810b16f918c6310863103813b965e5846f182d3b8e36b85d69cb7396c0e04e038a72161c70186bc9dc33b742ce4edf8aa2391476ec5871c061b9a30ac04f006204c476281710c2a3b6e36b86209d573aac30b4ed980623b1276bc05300c93b562c084e114493b0e1968ec29da70c941948c168b7f199403c85bf0bd116f6309861b0b6216f42e486631d593b462dc8ecf8bc601e2752cea50356160c7538b8317b62f8459783290a1a2c0451380e51d9b01e42ef85e30b6216e42e4865f1d5b3ab40204ecb8d8e197a764c04f0356160c2c08ec9063e143458c8b01144e05b40e0862f0b62177c30980791d8a03945c04ec98b062f3460c8ec50652186c2de8663054a0a9c1358379183e0ccc20b4ec7825605ea762c13102b13b0e0298ec18b06160417d4ebf8b12151c29d821304c6092275ec0310b02055c72f812b02f62f4a74bc32917d92d8e24f826b07920bba2dace971d0a399c60285b516c62f5274cc0b11ce62e0a5b1cc051d2e16d42c4804f16c6098c124824b03de0814081811b02263a6275dc97502da23fa5d7c03d000602d25c6c38917f518c636b863096c7301474b85b517cd215602c832d011916d67428e670072160c2c081fd049e058c041808b0206046c089801f025604cc17f8b630b6a2e6c5c28b4d17622f4c5fa8bef01e60f240c288548b6b00bc7538baf171a16d40bf8181168d2e360d58ba516ae2e34611809f01e60cac7504baf8b062d2c5d78b8317322f7c5f1818901e60f2442a4b63822e020c7338b6316cd3ae675980789d6f1b1c2f64eb587122daa74cc1ab16d62e745c3802f0162027c05a8e991d6717b4755c6c70bc53a5e7558e969d6316f431b4eaf821604345bc4ead800e0a92755c1330072150c29d847502c93aa624f89569d4f01340278b829d4b028c04d8b3a9d471b542f54ea1805e39da74fc02f004a026474ec03d00f2395e72b85c89d370e2405d4e9996d63004017832b00f126be01c81fd02c517ee35885fa8b6b06bc02785830b020c9424f89af02e218842da85e100f2027c5be83c917512d8e739801f0b061604045811b022e0bfc5b48b6316be2dcc5bc817f093e0f244d74e978a8e3a5c0fe81ec9d2f162c0298e95033e39440344e958b0204ec0bd4e9384b23a460fe82489d1f06a401880791cba178c12885b90492185c0f781569d1b0944745c1ef049139ae73586129d13042c05a4e2b837e38ac0ab4e878daa184a742c58b0b0206840d28e8380ae04d40bd4e818daa196a73fc6d70bc139f612883171cf7048c03c8e570c09394e2a3853b006e00e41098e529cf301fc0e74e7780f239d62ef85b10c0a0492739c1131c9139c62f78e6f8d621862736c0b5007a17ac735c6d50b9139a61128248980b39a41128c049cd3092410d8c049ccf1604732c05702ed398e2de861a8d571b743554e618c3601e42de85e69cbf04c40ab4e5d837e396e03c8e598c5e395e36a85de9cab0c9c60e4e53810e093a728c07f049d393e01c8e4d8266058a725c21d0af139262c180f180aa03c231fc08b049517162e2863e827f04f409f854e8b87170c368464f8c9e095a723c0c1042503fe07080fe9c8b15642ce4e438b4615da720c0c1073538fe09b80208b8f171c3274e3d826a054a71dc5630b3938e612b81f71c6f193c31cc6e90c7115d62a885749c6b159c1db85a7044e15ea360c6c10a711a0e36786829c671a5434f86488d1f1ba434745c18b8218f40fb46b7839a02321afc6e70dd21ada1aac35501020d7a718c55507460d8c1b84e2d9c5a31d415b8c6c9c5f16942bf4e2d85960aec6354e2b8c2638a636a862e9c4f1984712c6b10bdd04de09b81390a9d388e2b3840c9c43148c70fc33701190e6629e8549073138762d3857e9c3715942be4e1984e609d40f4854e9c2f0ee42bf4e15865e0d72709c03501560122708c6d50ce9383e0a58020873b0e7429f83969c17107c20d8594967f2ce41e48b3e882301641388e0a881b1044045840c9c1b00d405682d50091382e19682f69c13161c12a86db0dba1942703c14f004138161e685870d1e380e37486d89c0304ec0ba4dff89820ba42524dfd831637ee2c3862d0d761b826fcc3eb05d20f421a3c347069e02326fbc59b1beb1b246f9c6e90dcd37c62d28223077a15ea6f7c5490a7e058c23d4ded95ae0e945754deb8aa215742ba4de99bd2130c4ba4de982a2234a6f3c1db047208ba55cc33d1571) (q (ReplayFast.packedGroup 6 0x56c78d808b0b022df42f58217035206b40d88b9b17322eac73381c909fd085e78d8b7d009a040c0458083005a16045ce82591736026c10b8bab0a0613fc2318505038618cc363861702b23b14736421797360cac74785b1173107c60078f1b03e607c45be41f382362e7a0f8c0b3001e2ea4128815b0116020c2c185470a7616042f5821703e206a40d681b117d62f5c609817b1eba13fc00f8b530a3a0bfc6068c0b060a0f2449641f18be207cc0f88e29016200b42dd81590c361a6c33185fd18160c8c1e482528bfb022c04185830b020bfc604826507120c9c15445bb81161604231850308d2304a129cb23009a040c01685e70b7617f403c80eb013609047858253002a1944136826f16bb1b7435f85388be338a4081802d16ba17c40ab4b5d8116020c2c18581035206b40d88beb17ae304c0bd8f5d09fe007c5a9851d05fe3034605830511b117ae058815b001e022c01685830b0209240f785eb174a0f245ae81a9035a06c45cd8b9917563d7427f8b450a3a2e9c182892c96bb00b40818eab0be3186c34d85f1016917ae081808b0106160c2c082ff1742007c1c4817b01762e642f781ad1cde397a0adcb97001f056c5d7800f16ba17ac0f78f37178917ae0ad8baf001e3c6c5c08099020600b405a85eb0daa18140944b5d975e056c00780b30116150c29d858117823afc777863588f6140a032c5cd0d8e1824094400f82360264016800f171a182430586c70d6217342f686170bca18d401e8103005a000c05b806517ea0e245f64065804600140008099005a040c045807f010616040d481bf038601e40ac817d0a0a139403284ff16b92e3608180990251003e00781ef0236026478d8103005a3cdc5c38c0101622fdc5d98b830b921b542f58b8d016d2fde78d8b87009a0264081808b010600b47aa8f5717aa39d40d6807906463b045fe400f9e36040c5de8bf7170a2e1c12c800e97ef040c5de8099005a013405880b51e8617ac2f780f30daa1ac400785c90bca18645c18bf704b23d8a5c1c02d17053d8e5a78f3f1765181e058804d0c0e03a20adc25102b607bc1248bae9d2f3c6c5c480b1009a02640458083005a160c2c0803f0b921b542d7801504ca0bfc605826b18112ebe5d78e971e1701fc04180231e153a5e78d8b890132040c016803f0b9a1b1c3048f629c53020c2c0812b026238a25d7cbaf181a3c6c5c480b10166047404c8103005a3a5c05b85eb0daa18147b1c12500fe020c0798f0b80ce2d4a74bc58306f2103420e8c0f070630225d7c2b918112e4e04c8b7f805a0112303c5f70dae181c092415b84a2026478d8103005a003c5c0804d016a17ac2f786d50d6217242f2815b00f22dfc5d68b83804a00f25bfc09900fe020c016803d00462d2479f80651782065c74d44eb80463a5a0adcf0b1ee9003e04c8f1b02062ef42758b8502b62dfc7aa8b83035a003a0adc0991e36040c045802d0b0204b40078baf03621a6c5c9861b02b513ae0818bbd1eee026401680b50bd61b542e484eb169a008c01e4bbd813206a400744eb805a040c05a85ef0d6218642f586d50b920264045858109d6003c01e81b1000a00945de815b82b6118c2814e9781e6017a5decbe51eaa2ef2275c02d020602d42f786b10c4a18642f2804d0132022c03f8581026206b403c815f08c6073c281817d02e23d8c275811b18252fde081808b0b022ec409881ad00f2057c74b84630a062fda7bbc02d02063ddc05a85eb0daa17242f786b10c320264081808b005a1604007803d035206b40d88005004a2ec40ad8f5d08c6140c5f24f7781323c6c081800f035206b45c28f5d17053dd65e8811b178d3c6e0418f1a9ee7069c5f54f71843608427b7c32118353db6191832705f6305a726c0871c993b1e23181649d5b022c01685810a06118c5b882bf1d593aae04185811cbe055c736cec71731003e0168baf0d36186c0ab800f000a39b25d7c02d0ba217c45d74e55865639520aeceab02b92e565cc8f5517293dae1288f6982fa073a7b3cf5d16853d961938b709ec706b4098804f0b02179430c807902be118c27585031caa30a2741c69b0c4d2ec62c08bb11d062f4a7b0c1ff1e6d3d5609a8f549ebf17a415386658c9a19927aec0530b0206540bb4f5b8bc201e2708c079068a38442ef4e49820639247734f5980ae3a527abc0f31e7e2d3a7aac58100ae064c0bc49af826626ba7a9c02d0122017c01f8f519de6176205ac0b101693d3e089824a9e9b13dc7a5c5430a7611d27a4c23904a93d1e0878e4504623d1637586438dba190a7a1c02d0132041c09180b51d6e18222eec6270d3617727a0c0a70332073a79fc053014e06640324f3d8d9a194a72bc0791cae00fa79dc0c904bd3ce628e84fe8b87170c3434f3784b2092279ac22503d93cce37586918dba1a42327ceb70c45190678c86410dd2193a366c6cf0d993cc62f380789e5f2e2478f8b6c9e5b3c7c5c346818dba1a02794cf291cd239cc5c34f2b844a097a794cf1d17113c9e17f8c0a9c5305ec5eb461f8c3e38a40df45c784aa171c3204f258a0a13ea791ceeb18153c86089824e9e3f04447244f1d80aa3c6e2c180ee9e33076c11846e78dd21b9c7224b3f967e2c9a78bc0e507fe2e42789cf13049639a42c481b304c53c5629684fe9e2739a42c1853b0a8a045c08d839f1802) (ReplayFast.packedGroup 6 0x2d8c09281f296c7178c36385ed0bbe1b5430281f10382003c78d8103005a04747498b9d16c6048c74680b496c707c4714800f0116021c04185830b022de41e48b7305fe39341388b6e83e338a45be8f1b001e3d647538103005a02cc08b81f117ae304c0d780790bc21b5c3348eab16c6302a755cf1b001e3d647538e29020600b45be8c1317ae06bc03c808b010e020c2c18581180f0bfc7268271180d3a5e07080dd09d6046c5be84eb180a045c0078f590b0614ec2c08545073e39d4748c1af16ce2f8c1c484ef15c939d627581170382003c7498e291e363d647538103005a01e42f186c70bda2dac7378389180113ae7148b7d03823c6c0078f591d4e040c0168bd718262e7c0d780f300f22d4c2f08f3f1e121b5c5da817d0b6618842754e6f805a02da736c38916e5396624f82ee9c9b178c363865f04ca007c01682b31d8e0a92714cb7d06522fde6028c1296fb070404580830b06160427f851d16fa0c8418d82fb183d2df60e0800f1e362df45c48e93170d2df65be8b9f0382003c5c6ce9317392df615f81c10116160427f851d0a0a140c231802d16fa0fe408d81f1181a2e341528bb38cb62ebe36a8b958cea0d125c6c00700263a5a5bec1c1001e2df46088b859d2630025bec2bf0382022c2c084ff0a3a14142818463020600b45c68117170a02c45be4b8d8116020c2c18581181a0d1433c86c70cbe0a94132826b1e4d2e160e0800f1e3604745c0ce9316d52df60168b7c8383003c78d8103011600b42c081c1170a2fac08b811b0b6a2da45fa85030162118c5f682bf064e2df61c480b71c4e0a9a2f8c2bf0be1198e7758c168be300b476641c18be2003c04585810a06118c0e08f1b1eb23a9c081802d03e62e645cf8ba11752069c08b82bf064e2d8403c83891ebd17c60e0800f0b6a2e7a275c00f1eb22f5c78d8ea70116020c01685830b020094097801502e2099424f8f268383003c0458581038213fc2da84eb0a16304a275c00f011616040e084ff0b6a13ac7ac85811d762f5a275c00f1eb2022c2c081c109fe16d4129808b182613ac1928f2289d73c6c0078f591d4e040c0168e5a842f3b4c60e8321184907c6608811916d907060f88f1b001e3d647538103005a16242c5852d038205f410b81a7030217c408d8b5b09d63b0c2e48c230daa3dbc2fec5df00f117c60e08217030205f427581c1042e06040d385890b16003c2968f1b1eb23a9c081802d0b921b542ef807918120c845a985979d86302a275c07f010600b402282bf00d22d5210bc00f03e23d645f1811b17ad07062c4858b001e14b40f885051e363d647538103005a085c0d08ec303822f8c5ed8bdf02360c841298e5a838316242c5800f0a5a3d6410b81a11d8607c428281a709d6046c0e044eb801e3c6c7ac8ea7020600b460d8c230642396a10bc00f0a0a3d647898253038300b460482bf038218dc022869b0ba107c604580830b0616047b685050b12162c29283f91e36003c7ac8ea7020600b40f8811d04a6085c5fc82011c99094e7b98bd6842f396c5eb817f176907c60078f1b1eb23a9c081802d042e3a441288253034e07c403c4253801e3a4412881171eb2040c01d8b6700ca3c3210bc00f022e3d642c48263049207bc10b81a717a9085e78d800f1eb23a9c081802d00f2177c2f186d50d8e172432f85ed1d5a02d45c3400f842e045c0078bc683e339640e1400f89d6022c2c082530a06118c10b811703e2003c081802d1e5e2e7c7148c11009a02642f58327181113ae045858104a613fc10b811703e2003c2c685890b2e06a40d68f2f173e2f5c5f58f5d0a3a2d4c21584ea8b2f085c08b8bc689d703cc4204253842e045c12982ed982606c45e34253842e045c6098217022e07c460885f1042e045c176825309d62f1c2cb81171c51165e1958103005a013403c85df0daa18bc08b85eb010616045eb8beb02ee05f427181c089d7085c08b8f1b1711094e10b81171e36094c5c442ed9e520cac2f88103005a013403c85df0daa172412982ed17062e52176c32b0be2040c016804d00f2094c2ef86d50baa085c08b804d010616045eb81771eba05f42758b5284a70cac2f88103005a013403c85e10dae19a431085f7042e045c04580830b06160417d804d0656040c2c18581173e2f1c7148b2318160f2424f8a2102e20bb4177822b045a165c12945f1842e045c2ddc099173d085e0f8800f1e36040c0168b5f16ca2de4026815b1eca085c5b385bb16f606c423485eb013602447b38b688b77003c78d8b5f03e22de4041808b0b06160410b8b6702f6007c17f8b7307922d947b2815b009a040c016858d0b12140c27f84630b7617ac0d48b690a3a10ac4a845eb9cc2056210bc00f03e22de47b28b6502b63c6c5af804d0206022c0168581035a085c5bd850309fe118c0ac861b0d36179c03c85bb813602745b4851d16e9085e0078b65035a07c45bc8f6502b63c6c5af804d1642040c01685830b02085c5b983c9093e28842cb822b045a2d8404c80790bc21b5c2fb86210cd205c417682ef04a7133c008826d04de380c07a80ea842f3c6c5af804d0206022c041802d0b06160417f8b7104ca09c42378b6f05660a9432f86c70bc601e404c8b6083e3003c08c811b16d9056e0418581025604c40bd8b66801f056c0078b9e82b7003c0f98ba903e2))) (q (q (ReplayFast.packedGroup 6 0x4742d88099175118de2338a248c3711bc51245b181c604746148c23064a30442cb8be3093e16c42f3cbd1170a16d22d8c0e3023a30a42cb8be3009a03642c085e717ea16c478b88fc8bcf003c5ad824a8b2f0134007802d0b02015c74a8bd102f6093c0d8812b03de055c30d869b0bce38a403c42e79cea017c17380df81be005208ec0e3001e2d3408e86370132024404e85971d2216d231bc63701c62d3408e8bf7035e016472a810d009a00b42c1858100f2178c363865f1d5a16d46048a191d823032756c0e31caa01340868637169a04745fb81af005a01e42f186c70cbe003c5ac8ead17cb30347498bfe823b2d340078be50132026c04e811d1d232d645d34be58c6e038c5fb81af169a3954086804d005a01e42f186c71d223afc30b865f00b2160c2c08a1917ca3b0619682fa9d7f2fdc6048bc90b622fb2748c0e31caa0134086863717ee06bc01680790bc61b1c30b865f169a003c5ac8e911d5b003c50c8eab98123a9e1258e9784b22fea748cbe518313a360078b7d978e2df41254bf183de093a5acc0590b0616045ac4be5835e003c0168bcd181a04c4237824f03de057a5acc32d015e3a4417f4a19805a0ae402c85830b020fec151826505f918de2c08b4d01c63954086804d001e14ec2a28bf70c6e3d645ed8bd7049e092c00b81ef040a09445b3839f173202c41c48f431dea03842778a188c6f18dc5ac8b4c96fb09645e24b598b06160402c8b7c916b160427084e31daa038445a4637969a038c72a810d009a00b45f28bbf17ae06c400b8ed10bda003c12781ef1d322d9c77c8bd4823b18dc7618bf0802f01640078581011e026c048809d023a05ec00b808d065a2fc47ae8b589ceb008c0314b7d82f6007c17e4b4d81c60f246128b7d17be06bc72a810d009a00b45a6807901322e925a6c0e3079230945be8bdf035e0434007802d0bc61b1c2f686171816093c0f78b63169a2f2a5bec0e30792309472a810d009a2df404d809117de3d745ab4b7d805a160402b8e9502f62f2c09581b11dca17aa5b1c02d1cbd038e2c1858116c6038a2f7cef30c45070e19a8eea81c7038c19881c318460134007858109fe14745fa8b7d17c638a40d385810a06118c60d817381360c842f840e38386308c613831901c605cc5f185ef1c5304145d445ef8b02140c23181c31846003c608824f0bde306c5c6c319005a09ac5c64bbb805a2e3615c82a482e7160427f85050386309c04e8b8d009a003c01680571d2a05dc0bd8bd102fa005c04681cb17ea06a472d80db1069038e0e18c23184e02140408c1b04d60ae460880e317c605cc73a8eae8c27397c30985bd0c5f1b54231862f1d2e13ea0b9c00f0496093c15c81c3184609ac18c809d171a013401685810bde0a9423184fb0a0a05cc0d38bf516b709646004173863201e42ef85e10daa1b5c33a862102e517be0f78c2306320274026802d0cbe198436386b10bc617bc03c81ad17a22d3610280b50381038e007824f03de309c04e804d005a160474a817b17a204ac09a8bbb004a01042e486d50b5e005407180df1c5105ce1a182e9060a05cc5ad8a1782fa01a231bc09b01222d320e1c3c9021a0134007802d0b02285c19884ff0a0a14745be8eeb18162f7c5f7824b0136069c12881c30c6e1a6c2f38079064e305a50bc5830b02285c7748581142e13fc5c683c9001e16342c48c0b04963a345c0842b0f513a362c4858b0a592e0635b82591ca5285e5c683c90b1a14ec2c48545066a305c5c0839f03820e242158a1696fb160402b817b002e162c2c0805702ee05ec046813516f92e3607080e7171a3a345bc800f1822093c12581ef04a23d0c5d44e978a0a070a748c01901193a362c1858116c60f245c680e701c2003c0e08c0b049e092c0f782511e862e925c6cb8d182239d677c8c009c53309c02683191c522f8c0d68efe9c53309c18c804d1d1e2fd47ae8b5b060a20ea609cee918152f6619885430a7616041278503040a11ea5c6c3c90b0616045b18b8198163be45fe4b7d815206925b7c3310a8614ec2c080571d2a18d25b1c059066a0bea50fc58109fe2fb428e8c188b772d6c7618c268b2f30446068b530792165a08ecbe316962f841e48ec317bd003e08e809b0132003c5cd8b8d0b760472303c007007d17de7498bd489d73d645ea41f38bd201e20e0cb7907922dca08ec11d023607020f8cf5917ad07060f88c08823b07cc0e0800f1e36047474981f117f507ce0f88117181107c67948b7d001e3d642c185810bee07cc51081f102362f5c6098eab093e302a0f8c5830bee16040f98a2103e22df478d85430a76047460284e908ea287a0f9c5f703e2040c2758b63023607cc3038b6c96c707c47148b7d1e36003c7ac8ea7020600b408e8c0516c601e40d78bd901622d9a5b1cb6309d707c47148b7d01be13ac08d8bd91ce917de74b81f11c522df478d800f1eb23a9c081802d16de17dc03c8e8d0b0614ec2c08545073e04747488c048bef07c40e08f1b001e3d6475381030bc21b5c2fb80eb01622e045b64b6f9d2e07c47148b7d1e36003c7ac8ea7020600b40738b6f00f22f64746c11b1c9b2f5c0d78c1297b3003c7ac8f1b0206022c041802d0b06160408e8c05035e2d9c5f18389079239bc5ef85ef05fe1ac413282710cc20a8c1598bd896df040c2ef86d50c0a) (ReplayFast.packedGroup 6 0x1b1c2f18079020a03945cb846f11f517a6606841d181d165e06f863485eb01e42ef85e30daa1b1c2e4865f05cf181c15142a981b6160c00b800f01be105c1bc804d005a0c6c15c82a91eb216c45fb85b517ae2fac0d7850d068a19e433e86c70c9a197c2f482a700f203942cb42a985720c6c06d8583002e003c06f841706f2013401682a917ee175c2fb80e500f20b9c17a45f78a76150c23f860d0bed0aa615c802d0b61036e2c18017001e037c2098417009a00b429d854501b63bac30d886717ee085c50381af143201e41548c0b1406307a50cc0d9020a3b9c5cf8a09840a093a154c26b00720de4007802d0bc61b1c32f82a305520aac159846302ca006c00f8b5b015e0a4460a4a079eb2160c20984170a7615145f08bd71407107412782050735219e2c084ff0a3a2f9230dc0db001e160c00b80df1dd63d6420b8379009a00b418d82b90b622fdc30d8c0b17be093c0d78ba503de08140828f1116e5186e01680df002e160c007841706f2104c15c85b117ee0c6c19c804d0b1a16242c0826b0546196c32f86d50d8e19d42f1834506820ba4273807901ca280c1d6842e8b630c6c2c084ff0a061414073c4630b61036e06f8017009a003c016863517ee0ca40738a0708da197c36385e300f2041406d8e911749036e06f863517ee0ca4026800f01ce281c016801708da197c36385e300f2036c07281050cb61b542ea858105ca186c5a6802300c20ba4433446d8652160c007841706f2104c016846d04ca09ac17f8ee514320a9a17fc5830b02016417f4a07835e06c4176824b177e2f3412c8057015e16ee729808c88db0ca42c1800f082e0de4209802d05460aa415e846f0b75039e06f863517ee0ca42c18017001e105c1bc804d005a0ae407382f508da11bc50381af00f204145cb446d805a037c00b8583001e105c1bc863517ee0ae407382f5065214ec2a1847f009a11b42fb4a078b061604772846f00b20bfc5df801f02f517de1948ed50b632ecc15342f58652160c2c085e30d8e197c15182a704ca0bd477240e78572037c31a8bf7065214ec2a1847f0b06005c007841706f20134016826b0546196c32f86d50d8e19d42f1834501ce11b6072807903623a32073c50509c617da06fc0170a8614ec2c4858b0b020cbc19b8bf701be30245c280e717da14a42da83038a1a11fc115c97109d225d2073c00f1d56037e00b833717ee0cbc2a1853b0b12162c2c080df181a039c29485b5179a11fc237896f09c225c2073c00f002e0cbc06f8c0d049609645ff40df802e0cdc5fb8333065e0c5c1fc804d005a16242c585810572037c0d780e70a5216c42da8c0b16462fac1e2849f0a1a28a4072822b00f2177c2f186d50d8e19d432f8343171a0c0c2368ee08b63005c19b832f0b12162c073852917ee037c0d782b906660c5c02680d9005a150c29d858108fe16c424f82e700f2039431bc5f709c628a22d8c00f005a2fbc7728ec885cf178c363865f0bbe1b5433a82b9171a11bc5e0811d8a1a0d12073c017066604740738c0b1d262ff2073c0e7002e0cdc5fb80df0b02127c7a5863681cf047400b8333001e038407382e71816093c12581ef040a09445d28f4316e50b9e18b804d002e0cdc5fb80df035e00b407280790bc61b1c32f85df0daa19d415c85b0823b005c06f8333001e04741738c0b049609645fe42e7802e0cdc29d854308fe2fdc0078581093e28942378b7c823b005c19b8bf701be06bc1998317009a003c01680e500f2178c363865f0c2e3a34098846f171a057c5f88c0a81bf005c19b80df023a3d642da8bd6823b005c19b832f0b12162c06f852905722fdc18b80d90a8614ec23f811d05ce03942fb860d88de165c5e045f79daa289a173c2e70baf06ac0d88bc0823b00b401d8bd3177e11bc75240df81be3d642fb8bd681bf005c19b8bf706660c5c042804d001e00b42a1853b08fe175c503860d01be3d745df81b1023a3c1c2df40df81be04145a2460d860a1832503c58117be3b9460581771daa092c0e48a268c1b160450484e9140d175e18b804d001e0394070860d0bae037c7ae8bd7049609645ea40df802e0cdc5fb8333062e2d2c06f8b488c1b005c19b8bf706660c5c5ef8bcb01bf06c406f45d780460c1403085d70dae19dc3064b85865e30625adc0390119186e2a1853b0b0218d423f8ba517562e5c24f861a969b2e647ae8b448c6b150c29d85810c692d1e161834094330af415c8c21083a307a47ec6eb0b31183615c834085f7016419982fa8b632e34271834485cf0134016807905ce16c22ddcbcf083a2f322d8c0570bbe1b54306858102ee05ec0be812b026a2eb4012814685cf015c016858108de05ec09585ea81bf015c026802d00f216047aa8f5d02ee05ec0be812b01be305c2f086d70b66177c36a85d5009a00b45db8b55004a0b9a06fc04d005a01e42f086d70b66177c36a85d50b6200942dd8bcb169209ac06f45bb805a23f22d8c5e10dae16cc2ef86d50baa01340168bb9168e09ac01180df81be017a08ec00f005a160c135846f05522e341bc8be101c70cbc20b401781c604742d88c1b002e16ec6088e290bcf30a42f381af06520134016813111fb11bc2f545bb812202742dd45978b12162c2c083390a1a14a42748a28802f038c08e8c2918360ca45f180170b2e304200bc0170b63)) (q (ReplayFast.packedGroup 6 0x3a4c2d88c00854f08042758013001e093c10281ef04963a4c03483391eb2005c2c685830b1216041fc82a708562fdc33584ff1702072440a816d0ed90806604806900263d6400b804d005a08045128e4d00f2178436b866917ae2fdc4338f22944b30442d8c2b9001e00b42c1841706f216c2100c06900263d6401c8017009a00b42c185810402393403c85e10dae19a45eb8bf710ce302c02c8c0684030ae403480131eb2005c026802d0b0213fc28283f9144a3842034c01304023a4c0348bfa943b02d45b841c3805a070a153c04d005a2f540d780790bc61b1c2f680b516d501a61008013001e093c102824b04a228647498f59002e01340168069180a0a9c181833309d606bc03c85df0bc21b5436b86050cd2219c0948ba490cf09ac72c40bb8546004413580bb16e513ae0098e9309d50c0e2f38be2854f0ae400b804d005a14ec2a283f906060e7c0d780790bc61b1c32f8eb50b06160415340698402004c749833718020804009800f049e081419b83390b1216342158a191eb2005c026802d0b061604181806900f219ac0b78af68cd7160c50e4069866a0804009800f049e081450c802d0bc61b1c2f6806916e602c41c480b680d3178c363865f0bc21b5c33482b90402004c007824f040a092c0408085002e0134016858104d62e3415182eb08c60e2418284fb1686072403443038a8a14ec1cf83390b121634215858316ce0e2457142019812219c0098017009a003c01682b91452042c5138bf716da0ccc605826b060619ac363865f040128a60098f5910ce393400b804d005a01e451485e10dae19a46088bf70666302c135830294530ae44338013002e0134007802d00f2178c363865f17ee28a4100c20117f128a61fc85830a7616042a2839f16da0e24153cae509d20a9a100c039040205a423180c506f20a9a433c337144e219c6044a27821a3042512c3390b1a16242158a2490cf0cd419b833900263d6400b804d005a16342c4842b10ce01e4512c5830b02287457b816f17ad219e15c85811023177c36a867503620aa623184fb0a0a0d120e1c0b516f106c62f186c70cbe2e346054013801e070c0098317036218d4602832918322d6410b41b1862e0ce418d82a90c0d004e0e1800f0496096472980170b06160400981b110222f340578b590b7602345e58c0500ae205424f8bbe9023070c007824b04b220445fd48138b762ffa408c1b10026070c007824b04b2394c00b85830a8614ec31a8c0508fe11bc5ff8813015e02320d8c0130386003c12580170b1a160c2c4858106720aa42158af7101a2e0427f8af909c23012009c0130386003c753415d801e092c12c8b9c8027070c007824b04b2004c0828b9c8027004c0e18c05001e092c12c8bc5001e070c12781ef009a00b40d8846f02b9004e00781c304960964198801317fd05760ae80788027070c19b8811001e092c12c801317f520460868e288027070c007824b04b2004c5e242e7835a397a009c1c3066a003c1258259009a004c0d6846b17fa09ac5c6800f0496096400b804d0cba1b5c33482eb060a2f547ae8b4e8027003c12781ef005a01e42f186c70cbe185c2358bbb0026057a0e1c017001e070c60680af05ce0c5c40842e7838630340578017001e0b9c608832f10210b9e0e18c0d015e005c007810d05ce20462dd8c0917ee2f1c2c185430a7611bc23f8811102602322ddc5811e710b9e0e18c0d178e0134016832d0662302c60482ed17ee09ac23780790bc61b1c32f82bf0549070e0e1831706360c7c31a8c1c83872f1c0e18017001e160c43384170c6a0de45fb8c090b06150c29d8581057216ec237847f0cb60b9c57f4a0389c22e52433c017009a0cdc1998c0917ee302c237826b171a0c0c30dc65d0c1b1b5c33445bb805a0ae42dd4607863a306a002c02d00f2177c36a85c9008200142f545f7839602320e1c1c318110c0e72c82eb17ae0c147ae8b528387005c026802d0b06150c29d858106360ae40e1863505da11fc6088bc717ee043418145bb85460a9c132826b05fe3b9461241c385720c6c00b804d005a160c2a1853b0b0230445e3810d03862fdc176847f060711bc03c8aff0bbe0b9e2708bae83870c6c00b804d005a0cd4605826b038611ac5c641c38cba197c36b86c70cd2178c1758079060a06b406fcb531eba2f5a06dc02d05cd005e007801701b6023c04c809b012202745cf8b9b168a092c0298ba704b20cbc2dd40db8606036c2c18017001e037c20984170386306420e853b0a8a0e6c77c8bfa8bd3003c12585891e06098a181c0df002e160c007841701b60c0c2368bf7063e3d641bc804d0386093c0f782051432165e5ed8b71035e3c42236c339001e16242c5858109fe30241258e970a590c0e19c80db002e003c06f859717ee070c15482f5867216242c585290a8614ec2c0830317d90aa62c18413082e16342a3853b0b12092c127842f04b20e3c10941c381b630220b9c0791d6602da072c5890b16160478a40db802e160c00780df082e0de4209804d005a036c15480e502e62fdc2da832917d617a45cf81ab057a041417a41738b06005c0078413082e013429d85890b1616042a284ff0a06281c231852d0386107450c839b17b22fac7b981731815039615480db01be005c026802d0a8614ec2cb8bf708fe0ca423685d70cbe) (ReplayFast.packedGroup 6 0x2ec73980bb01be003c12781fd000a2e1a08ecf4f1e42096410940df81be17a405d40df8176001400785470a76092c12782591e5a084a05dc005001e160c0788b8880eb01d45bd40b5869a14b203ac49f16cd010674085c8802f0cc42dd4013805a01442df8b8c800b001404c809b1736004c002809902b9004e0208017000a024404e8013181a160c2c08b5317ee3b0c7548c0a8083001404d8beb000a024406f4013800a026c00983310b762faa009c005013a3032002c0130bd2302400283170b0616041908c12800b001400985e8800b302405d80b5000a01d4026802d002601047ac825300f2178436b8669002e160c2c08c0d17ee219c60580e780b23b0205dc1f1008102d60028075009a004c0208f5904a6160460683310a06118c2f88c088083010460440698a8614ec23b404180ea0134016806905da01e42f186c70c2e01045e38bf708de3b12020c53b00d2150c23f82ed00ea010400b804d005a160c2c08bc717ae2fdc02b846f15fe17ac09584e102f205f472d406980ea01a46044075820a2e7a034c06900263dcc026802d00f22f1c2f186c70c2e00b42358ec480d301a45b78bd680d300146064041802601047348be6800b02d4002801300ea01a42da82f5180901d60028339001e01a4127807503fa2fea03ac01317da0394007824f03de013401683371792306c0d4810d1d1e01e477e8bda80d33024002c3390026005c2c185430a7616242c5858100ea14a400285b5180a11fc05d8177178211bc2708afe800b0ce400985890b1601d429480050572005c007802d0b062fac0348a2717ee105c28680bb06f2039a034c075023a3d64726801300d22faa08ec339002616242c580750a52005c2a1853b08fe2fdc5f580bb8a1a05da03ac01306720014072404180262faa002c3390026005c2c185890b1616040028f59008216d42948beb00ea289c5fb8bd706661434605849f160501d600980051eb201042da8beb1c9a01a615c804d005a01e42ef86d50cea04745fb4041800a003c19b8041144e28247574041866a0cdc0028f590572004c00b800f005a160c29d85810a8a01a412781ef03fa08141cf80750082069c0d88ae502de2852020c2b9009a00b403c85e30d8e197c2f680bb1802010473641b197ea0e245b4407597c62f7c5b3826b1d320e242f98665054501a619a82b900260134016858100d23dcc408807880d307c4002c2b90672004c00b85430a7616242c580050a5211fc0348bf702ee143403a8bea82ef160c2c08b0309d22c0203ac02d178206c423785bc80d30bb42eb8c04800b0ae4009800f005a160419b800500ea04345138bd117ea092c127825103de01a43098be280d302142c0817b02ee04ac0be8e2a800b0cdc009804d001e00b4034824f03de00145e88bf5035201e477e81c2800b004c002816b038a3a6c0d68bc0838b00140078069049e07bc19a804d005a01e42f186c70c2e01045b18bca8083013401680790bc61b1c32f85df0daa19d415c858105522e32002c00f00d2092c1288335010a0ae4009804d005a1604002817b02ee04d40be81c3040206a45e58bad004a01042e485cd0daa1b1c32d8633171a07142318f248403004c0168bef176209ac01280410b921b5432d82a307120df45b480cb17e5070e2c080850572003c1258251000a05dc0be802d00f2178c36386171cba06c6007824f03de021475e8bc0800b00b42c08bd3177e06a403c80050c5e177a034c0850572004c026802d0b0201a45eb817b026a2f1c5f58bb50352009472b4069866a020404282b90026013401685811ee601e42ef81b10daa118c33a84fb0a0a0d0c6058beb060a396c50b8b528027005c00785830b0206cc009803900d20c5c05a8201143e2fdc19281c3015e02342768814840302d418b832103862d642dd821683873bac60f40b5862e0c6c18c866280d3004c0078a1900d2004c7ac80390366005c026800f005a160c2c081c3054e092c127825103de08141008a1f180a0c0c0d780790bc61b1c2f680b5015e2d640468053102a127c3858ba501e62d5a181c00f17c22e645b380af016202347a1805301e62d2a100c04d005a2f6c10081af00f2178c36385ed143902d601680b516e90a9e0e18c08840330741988c18838701a40098f59002e013400785830386093c74981ef040a08044098c0509d602c41538303082e281c1bc81af1de908060e18013001e093c10281ef00d23d6400b804d005a080460284eb054e0c0c197833317c2307c0d7846c854f14ec2a283f9073e0a9a275c1c30026003c127820500d23d6400b804d005a2dd45b38b59035e2dcc236c07910ce18342f042a7809a160c2c080b107122b942778ef4840301342c685830a7616242c08545066e0cc4153842b073e2f845ba866b01620e24572816f1de9070e03480131eb2005c026800f005a070c10085bb18190a9e19b8331184d070e03480131eb2005c026800f005a070c100ce4d00f2178436b866917ae30345fb8b5910ce302a0e1c331181901a6009800f143201a40098f59009a003c2c18201049e07bc10284eb054e11b460281c3082e0de42cb41c3809a00b45f181c3035e3ae2275c2010026003c127820500d2005c026802d0b0614ec2c08545057213ac15385b1180a179c0d78417082601e41cd85df075a1b545018a828b63)))) (q (q (ReplayFast.packedGroup 6 0xc40d3804f0b72033418b813102fe185415484630a0a13942808c728b733cc4741817102fe033217ac31b18d10b6608286250bce16e409141ff83de07fc10a8c2e837b3ac478080f8829300f40118c9c81f304c474380f782ae07bc123406d80da344c344867c819b07ac61b406d819a02540368c8680df099c152406d819a028c037806d011e01d40d3804500a630d468e803501ee185476c81bd0c321874712860f09e2348c198808d0236045c6908cad016202dc1bf804905b2347a07bc46b1a31033603a8131034e013c0668ba3190e060417a82a901ee340c0f58d1281ef05c431186110d1a00a407b80f90292131434546318c96161a066c075008a033461a42a9834e18c40b840cd814a3b5c09880a5006a014c01881a7009e05f40b88edb1d060334018804f0206046c7ad8d21064e3462066c2a91e62042c65680cd1a251a7626285de8d370294027825100f20bd234cc675068101d66838695187e01d46a445ef9de62dfa03ac5ef02fe01d22f7c1a7013e01d4097c12f004a05c42f7803c8d2b033c6a445db80be176c2f381248d1b00a409785dd80be17740b8468b8b0e192c12b427584ea09cc2a74689834e00940bf812f02e2188c30881468d0f168c2bf467d83d6340a10ac2e70c3238942da420d841a150410a4673821a3a8217ac1a705e917ae01885ea80270c84009467182163d1a2dec0330b7919b60838e9e8cd702745a34669863a0d12333c04b1ea5198e0838e6e8cbf041c5de465b809639d230ac1ad0c2900f6016803c808700b4021403f805a00fa22ac55308a903a602680e882af00c40ab40638096018a0b8c04f02e103ae02680ea854b00cc152405f8096017a151c033054505660188158816f00bc05b40b9805e02e2175c05105d50186025806086ef15541bb43758aaa0dd21b9c55506e50bbe02882ee86e315541b846598d9e1b0231ec6cf0c79195e36786a08bbf1b742ef462b8dba18aa00ac6c700291956363868a8c231b1c30845fd8daa17f22d7c6d50b5d193636a86668c97195c32a46378cae192a301c6570c0518ce34f86948c5f1a7c344462d8d3e1a1a313c69f0ce5180634f86008c431aec356461f8d7619c230bc6bb0d4516de37485b68c271ba4354460f8c9a1ad2305c64d0d4d181e326869c8beb193433e45f18d361aca2f6c6b10d3117a6358868c8bcf1ac430545b38dae16ca2f2c6d70cb1178e36b860e8b0f1b942c345e18dc6161a2efc6db0b0d175e36c85868b9b1b842c345bf8dbe161a29cc6c50a7116ee36185388b6f1af429c40158b6e00522d9c5b3002916be2d7801485cf00c417345b5816200bc74442f780b20bda035c05300d5058e01c816285f3016417c42fd80b20bf2259c5810965059e01c816682cb00e40b24169807205a20bdc05702f505d602b81748b63015c700417980ae05e21efc58307bd12de2c084b687c3160c1f043e38b060f8a1eec58307b9031601b80c480cf014c03344b58b0212d225cc581097112c62c084b081db015407640ef80aa03ba1f2c58307c9003e172800e8b2f0c6c30344ef8aca390a276c005167913ae0028b3888db00145984325800a2cba185c00516490c261948d5a808b0114181c0c91b350bd630f817084df17343638609024909b60f58c88845b111c010421783d634b20bbc6bb0c59057e0f58cda808b011408ec0cf1b3501e60298a16808b35546c08cf91aee316c6628d9b0216026c098804d035200c408e861502e2188c31086c70dae17342f0804500f20a6c6e2411d82fe02ee0f58d3280eb07ac6944069882610541b483e2801f094c2a3853b001e3c7c08e400f84a6160403a824f0492022c05d8e67039213fc6028069001e05dc794400f84a601d4127808b0b02092405d8e67039213fc0348c05001e085a05dc15f0176003e794825300ea003a0afc25300ea3cdc5c380750b1a094c0af8f37049e046c04582490b1216045ea849f180a005c27f842b0392160c335816d1359057e129800f849e046c79b800e80eb057c29d854700ea031c10941778b0616040bb822d0b02038445a88b6845b160431b417782ee138c57f421789c205da0afc2a700eb033c0f7807504a60964125811b000a2cfc05dc5830b02255a03ac07504a60964125811b1ec23b9c02880bb1eaa3d74733817d019e00145938b29167e2cac59280b1005203cc049805f01d617540adc6d50be902ee129825904963d847738083019e00145968b2f035a127c05d8b4080eb094c12c824b0236022c03f8f611dce085c0d980510b0616045b28b5f16c22c840ad8b7903820c8c0e7817d05ea2d9c03a81ad149a05c451082390c46189c11682550d8e1a6c32886170cda1b740af82ef0d7e157c136826f0a710bd61298f6104b2092c08d8b5f03822c845b081b30b063d745a180f310da218c442823906160c24704407580a216045b38075035a005c2818b7508c60284730815e85db012c04a81890052017a154c31701190a9e0028b3284a72fe400280cf1669085e017803116c902ee0288031000a160400b8b3b01760c6403c85e30d8e185c10b815f025604c40bd8b2e842f00142358b36840304cc0a941fd817e0e6a0f8c0ad009300d402441c585560d120e1c5e500f106c6057816f865e02320aec3891561037e0028b348177001459480a11675003e1e48c00800b) (q (ReplayFast.packedGroup 6 0x3b20a4c44109fd051e1dd812f885a164421340f986d20fd420183dc81d3025c015830d00c501d6269807480ef046c20a4045889208b201ec03d008a01dc62180991a1101de0978045807a01dc04c8cd9007a01dc04c826f008a03a46898259019203e4656411d84ea0a42074c03d00ee026468b407785ea00f41378045023a051c07480cf00ed051e0a38c4f04b207fc1244147819e344c05082a91b6903e6745821481d330ac0498c3480ef32740498d12807b09bc0228077029203e46b98ce517ba06cc0648cb1021602c40a38c91004600f42e485cb02b63b8c0cc805f00c203a4075823b099e09b4684419981e634220a3c259014e3d04696812d004a2e0c2e585e3028d057e0968b831cd6055a0a3ced702fa051a0a4c077188604be0678d72821b07840f640f980ee35da07bc1d3017716ac12f407784de011407b80bb00ee04346418023007a17246788131035a3c140b8817d04b239e407c410d80ee33c405381ad04b23d0466d8b83021a172408180f8821b06b40278031025e2e0c0be85c903aa17f407c815f023633fa03bc149020a040c03b8c87004600f42e48e8717e20b9a03bc149014e014c086810500ee040c0d6868d1a4200dc70f81b11a46347468c846f057216f476c41498332052214dc31d0bf9052614d81490b9e179c64e80791a250a6e09881ad053e05c40be82591ec2073c03f80f9048e17240f7803d042a008c63d4199835a06642e481311e0a05c40be80a71dad06665c180a716fe0a6c0cc8d308537029c0d68131009e00c412c8f41039e05f40b886151db63d6c14d8d34817702ec67c430980460b0c1868303807e3d44030429f835a013c01886231db63bcc77d8f5b007a2dfc76c80230536329205dc26f01ee0c0c66283091b3602c405d81ad0262013c01880251706172475185fd0b5e02dc14f8dc481ef09bc022811d01ee0bd62ea8c3282bf0cac18e8d010a3a33f207bc0f700fe02ac1258259189d03de07b815f185e3d84627415f989e06b4098825905ea30ac61a80f302be1a2217ac10b035a04c402780311dae05f40b88edb1eb60bd41548c708d131a240e740f78d2a031c06786a701ed0c5e21d845881ef1a340d68131009e00c437d869f01ee32b408d8cd3062e17f47ad86051db61a8207bc68d006a03dc34f8cac8d4f03cc68946a182463dac0b8469580ce033c64e4317864e332a07bc1ad009e00c404683170d2a03da34fc68d006a06b40278031042a344c0f7869f023636dc33983271b551a7e0468e7d048d1a561288e7a8d1b04140858cac81ef06b4098804f00623b3c77d80f68d1305f40b845d5819e33c208ec11d18b50c260858cc484df011466f8d3d0d2a30fc3448c8d004602446aa868d1a0e041435383090baa06bc6b281050122008c13786a08613011466f8695187e1a246468d07020a1a340488023061217560578d63059e09bc01f4309808a337c34a8c3f0d1232346aa868d0122341c35380230d3e1a9c082868d0122008c016804d0d4235940e7817d00be175418485fc8d4f09646a446a38a42147c2ca46a1807e075c28e82cf1ac51a7e2e58ee31ed2017a34dc1af1d9d1a360798d068d130114312c0a700cd06c608d81b08333066476b461d8236387a30cc50109fe184622084b68bbb099c15140cd89ea0232022c0cd008a35fa2dcc60f0c39011606680451ae50a8613a8294842f0fbc2c341bd866e14020c2c2090406153a0bfc1a908d2142c2784075887612da036c4d1096d01160668cf100ea04c40d48045030205c431285e7012a01b4082807981e60492022c0cd19e2033464e806d00ea0334022817f189e01e405481bd1b6901e608280790b7105fe052817e819b033410b8d4119ce35bc64a81ad030909b604985cb0b9e3b8c2f3806102460fac70441859a1603cc04982a1030a1a3210bc0cd008a01d40d48217013e09b46728c83026206040b886231de6033c308426d8c3209b4648802301e6041404f826f007909b60d4813104da008c2ee426d8d1209b233ec30d00c1186630c80cf1885186630c80cf019230ba30cc1310352033c04f8c2b030203cc0af81708bbb027c07981810bb9085e10b8cd88c2330cc19dc0230079085e0368d0880eb01d469e40cd819e03346a08ce71ade311468582171b1a0264082804d0675139601b811701190cee05481ad026200c476b817d02e218543118edb1de63d6c5bf829b1b0d085e04c8105009a085c01282a183d634ba10bc1ad006200f42e485fd0636361a066c0cf019a34f46728c430352013404d80c91962042c0588217006204b45c180250b92172c2d98ea31d0e02dc0ac82a11af90b6603f824a855302a4033415f8c460b6475b81ef0b690336067815f0676139403a80cd020a02a403cc079013e02a40988031034e013c0b882a90c463b6c2828ef31eb62dfc18b82ab06b10cee022833b00fe3c0a0dec08f00fe069c167851116fe17240de85d0867701d40988031019e139404f8611186633f40648cab020e01e419d461189ca01d406685b980f2041404f81310062069c02781710c2a0cec3118edb1de63d6c5bf829b1bb913960368cd882bf30cc344815e8677069c02781710552188c76d8ef31eb60cec5bf417f80da027c03a8131008a1a6c03c8131034e05c43118efb1d16055a066c07500da033c04f81050262) (ReplayFast.packedGroup 6 0x93c3a88759010a016402b848d0e8a01d43a584ff09c23682388c03d15c61d4401e8711091a2c043a24711844a18bc3ac46ff8aca18be2d38578807b00f438f460388b6152c0f6449f8312323a01ec03d0eb208942d3849e8b8315942bc43cb810a020c02c80550a7e10541f2438d875e15ea01ec05900aa15443ae823b007a1e5437f878d0f060fc41e5878907ea03e41f083e30f0e0fe41b0853f0a92156c1d287630bae18bc6f9838d0b32119c26e84750f250f2e3c183f10f2a08ec2a880e10b0e180c3c0805d020100f63ae803d079615442e0871116721c5e1f987e08e23076c1f885510e0517063ae8225007a0f2c2e087e70fea016402b881f00ea206c029801d00ba2d1a2e0c5ad044a127e041824f04bd0f2e38b8b3b0e121c1c0ed855107de2cfc02c805700ea1c3c2ca84d1091a1c4a01ec75d007a076c2a883e70e0500f63ae8225101a0fd41f3859303b6157411d8551079600f424f87ed0b822cc224fc22500b2015c00d8075096e152c0a981ec8797016402b8b3d0e121c2c3888365096e10c4701403d83b608ec0298055104615742a8805900a6015c00d805500ea12dc218844102ce00f424f84cf00ba380c64083cb102e1234407449f893e1f8470183650fc92036112870d0fce01743fa805900a6007402b8055191e32040b6880d00ea206c5a3c297050e32622ddc5bb0c5a0dc25a2c3ef0f352d0626b8594967f1c0c3884b3d80b2015c26184cd0e2201d43874b3b810a020c02c80570b1e16ac12786190e2612d443387109673076c38148238b82208c6404b2f899e127a595c4dd0b351d8e11d85510da217846f587948ebb1d7437e8767047a0fc42a88763165e177c3658b2a96630164029801d00aa32046788307060a33b4679834d05212cae1f8823d0aba2cc42ba80e1074a2cac3b44b37965e1d8a598c551164b2c942c34b2f80b2015c26584c10eea01d43bd4b2d87e60fb43f24b0180a6015c26d8b3095c7014c02b81c916692ac62b5839a8be317c4798482380ba1fb240cc74509061d22406c5c107ea207a3cdc42d0b7d1c5e041824f04a517065968710893f016402b84c3099a2cba1e6c2e90799032624f80830b82093c04180c501922b8c5588716893f170438f8083018a091c3cd80c9093e1c5c11e81db00b2203431b823101c2206407c8822901b0154378880d10320384675480d80b201541b483e507f238ea24fc08500b2015c1db857b0b1e16442d285a31602186425a849f0e1a0384406449f80b2015c02a8ce319f233ec24f881e8f37020c062879b076e03242bd85a50f192cd626c81a0966718843234b3182a2068a593cedd0b351c0e11d8a268b831c0c2e08083049e2c9a597c7ed00ea1faa596c0e110292cae02c876d01f21dc2594cb29105a13243bd4b29897a130c3be4b278b223cea541c48d0ea120a641484c5097e20b2414c827097a20a2381c083048e1c0c54186fe8e0717041f385930aa21c7c059805300ae076c2ae8b270e0608e40fb863b0c7a190c2ef86531bce09540d9818303421bf2593c083048e2a0e02980c91505170606585c0964315745904b258c6e3c62590c1f70aea17143694b039c26098a2e0c083049e170257fc62d0da237aa3cac05900ae130c2668aff0f2917062e0858f1605170612980c90b2a097c25d8083018a2c0459080c90aa21c7c2e086ff0f0608f41f680e106ca178431983cf07f210a43c645c18aa202cc0ed855d15621c2438183e9047217042df4b2387f23b7a590c0c915621c2a581c0c9010a016402b8ab10e1a16a430c8713096a368427087109603016402a836907c5196e011803f1ea2196a57fc0750f212bde11c855d03b638e22bdc5670af52b9603d81d28d431a842df46c58d8a0dc2571c567076e169c2bd4ab180a62a0e5418c9701e63432541c05519d5293649e892b05062462514c4c309d2177c3758a1c944f130c0b685d71de208ba0a0c1410286153a512c04f034e3cc2510c13302c9065605381951dad287e08980ec943b157c2cd4a198326285e09a81748dcf1b9c36447e9847e095a3ebc0370739115621a84548f8f1f5c3e382850fd11f5e14382810fad285611f81bb1c11085610a82a294133ccc1e74a0780460c140304a0387920baa307c60f0c5116ce2d985ca82e700bc0b949ad888622de2b6854e916b020427f486d8652119c152486782da13846bd48639bd637d42ce4813885210ac1dd83589023204411e82290dd223da408c22910821ba61de8e2e8dcb08a412f46e38b4e1b86113857e8dbf0da41ef46dd89c2166a36dc23904651b6626885948daf168c2ca46d589ae14b2360c5a30d8119be33783128d9f09c414846c78a96117a362c62d0bc11b0e2d285948d8316042ca44a5897a129235fc15108b51af606086bb8ade0e7a35ac56f04211ace2d4834d085d129e2e68621094d1ac62a4845904e60a42356c56f01820842252c4e109491aa621d84b08d4f16b412f466f8c2619ba350c68306e51a7e2ac85748d2b10fc21e8020853f0fa414f468d9e7a095a344c22504c5178e1f385948bab072429645bd8c06161a2d7c43b08b513f609a8178885b1b342ba42f5865e0d4c04642e78b5a165211bc1db046d0a7e1b283d084df1104258426d812a0c1c0158062845b009c15982a5042b010401f41ff8a3a0cc427e41998222))) (q (q (ReplayFast.packedGroup 6 0x1f5a06dc09d01b5004e04e801284b712fc5c040ff847a03fa014c02904b513ae01884ea859b0afc166465f857e197a04bc0970cf902d62d480b48613025c1844669814219a2333c0230ccd1f8e18c87e28f2b04543ca4b99822a19b2412c5ab16990f2e2b383ca88ab12fc22a475d897a1d722d7c4d70b5d1de62d28e168d53134c354438d8b4a0e320bcc08102f2007c17c4773904a1dcc2698778904b136c26a8824972f0ed41ce4b898266059a5c2c43b09a6116a5c1c54d0425104e19b811b082522161f4888497030a1c22a4b7b96f62e0426384c515752e065bd8b1309962b125bdc4bd098212fc55e488587e20fbc4424b6f815e04ba402c48f10092dae2b6843908e92d9e494848712452cf659e8e2c967f02ac0eb4b3d857e2e02405c921100b124c4b64803850e0a1448b47ff814a019a07fc3ed01fd1fce2a782750fe3111401047e384d20c0417547d7895a0be23cac33316cd1e162d186f5845215e2379c5a917291b4608b824c8cdb0f6c07845eb883a105223ec107013e05ca211c36f0a9d0b3e21184210b29055e0878389016d006616482cf1ba5001600280d302ae006401a847c8b870b3463182c118d513ae02581a9012a07ca23ecb891899109e01c841f8ad611ea166c2b716f5055e164815684b706240314157857e006400280d31b4501f60b68de680330aac5ac400585560064002807d052200d4096c12d189a0b1c6d1412d857a0abc625407d800a0aac01a8c531b5e2d641598da6800b01f41f3800507f21f5c09683f502ae08a410d825b059a0fec3f942cd800a0fe43eb807d07ce04b41fa81570452086c12d836306e618b436887550527156c2ba425b8fe2200c40587850fc60d946f582810b860dc20abc229083e1fc41d4880a825b2dac00283f9025e1cf203ec00507f21f5c01c8037006a01f4149825b059a13ac1938427188e31d46188c41014606a41c486f303d61e5461c8e63025a055c0f78c5f08fa1ffc212442789d60fe43eb837d084d13ae01a83f90fae00dc6368c2d06fe109e2138804859b096c1fc87d7006e17ac33682cd09d63332336cb3f07f200dc6ef8d8b199e0c740d481eb1706109c68d86f50cd917ae1fc87d7006e0af415c85eb19a91ffe04385ad049917ae1c4873289d70dfc399429396d60a4c00242ff85760b14631429387f213ac2d4842880fb00dc01a807d01ad096e5c2825b057a0ae46dc425b9b5e0b346d6407d806a01f42f58b811c5901f6002829304b60bfc03e86a303ad197e16482d11ba90a4e1fc82ab08522cf414985eb857e00d4716447d87f21f5c01b803518620e24402429397020fe43eb8037006a31b4616837f100900165b782bf0009057e09885ea800b11f45b782ab000a057c16382cd16b2374a0afc2ab1bbe0b0c5ac8dd4800b1cf423e8b6f0cbe057c00282ab08361ffc16482931ba92e1e0d68ed88fff0b445b742938b2a022403e829306b113ae155808900fa0d6220fc3a707461ffa0afc5ad0b52057c15f84eb083e197e1688de089d713ac6c482cd1b15057e2d482ab011201f401c815f05720af45c3865f06b2378a32fc5ad010e00dc20f8d2519aa197c0f7824d1b9d2e1e6b4841f1acd057e01c8b8702be358420f8b3e970f36bc6d882cd083e36b20afc15f05a207ac69c415f8352026c16785ad010e2e1c12681ef02bd2e1e6e3841f1b952dbe23e803516de38b25c2c035189a314c15a8c5096df1cf423e8b6f170a0aac044807d006a0d645c382bb058a318c1498e0a970f01f4155808906b22e1420d841f006a31b4155859505262e1a5cac4d90b292e160448087006e151429d85830736105a094c10702512dbe01a8c6f057631da23ec73d006a2dbc23e841d01a63152275c07d03ad11f65b78b85055600d423e82ad01a62d6462542ff811200e401a801905fe003e00784ea88fb2dbc01a847c970b2e145b7c73d172e0acc161827d16de10745ca4b978e7a0aac5cb841d01a62d645a58da4972f0afc5cac0d31b612e261588c4a96df034c5b74b878562319a5c2c03501a6313259fc0391abe2cfc6ae4b839a720b3469b4b81859e0b446ef4b7d8d020dda004c6611d9638947678009016d2dee1588c6496eb10e422d4b738a9214f41cd447d81a6314223cc47d0a7a11e25b7cdad16db0acc6d24b6b85562cf25b4c2cf18992d9e1ed84128527006426b829296cb186c1754b6384d60baa5acc01905212d5e26882f896a72d2c6264b4f89ae11625a6c1c904c52d2e15c82c31b4508862b482210c5d2d2626d8594968f0d8c1b8422d84ce08b259fc039006a0ad41668c3c967b022403e8356967736c42378dc0967338ec598c2551047192c37848178326073a363c4db02a21b1c0f6480f89b61182406c43908f5036e2e786610572036a257c4ad095e11d23fac267055e0a8a27cc4f9088211d23f6c0810a051f8613882f6827f04fc0b14795805e043c798452b84f2153a293c5270b1e14aa3c9c0a5009117c62f884f089570cd4255827905f11a4e31086928f0f15bc2a7478184861e023c1c43908b11b3e36784588f03133c02e87638b9a187c18a475d89be10dc2504749851e0082308c05900ae1842394cc3b1a8a0acc6a34711807a2b8c3a887110e521d0624387488e531c4411287590e92169c24487291c2e1d02388c03d15c6089404187110aca) (ReplayFast.packedGroup 6 0xbcc1ee4d25847a177a691c219021934860e485ab04c1325e10d8c96879f38cc1e74ce5874a339434f4d1f897a130449a419d80ae014c0ce87188feb0c9c3fa4d1d86360e0c3fa416f815a00d408d816e9a370c8413582a286070b1c18383029a3310ec2594d179b4211bc6cc41238132048c77b803e8b6716cc01f4d0d83b607d2685c4d90b5607242924ce58d961a045a341498aca052423d4141828205ea372c5a70dc90ebe2b383ae8ce713446724029812a00a2236c3f508d9053626d814c8cc715a46f842c3809a19ca004c02f001108561618027007d036e06d82b91c4a198c008800304292fce2a98bf29a130ed41714d078aa6177a1d7c3af0aed30361f78c0c9a07140c2914d019a022c7c2638ac69a0312f42608ac898db022c27f4c678cbe31b46334c6f98de118267fc3e917dd33f61b2837499f70fe42144cf98236092a679ca6d07de297a4f6c32d06ad276e4ed89ec829b10fc0a6845a97f713cc0bd4afb97f62bea0a1c1a308b6050c21d8cea99db10fc667427b86d609ea60bc56f182d33ae0bd81a299cf04cc6324cc583c226b20c5c16d0315315662a83a5075228c2236c4030dbd0c2e2368cc50615339627984b2893f35ac24f8d2a995701646554cdf865e105266dc2f9087a1b3a354c6cf0d5132b60b6822e983b01fc60e4c758fda31d22d7ccad0b5d336616c81ce99ab1fb40e74ccf89ae116a666c081039d33167338f1303020c9204bc02b012d32c60b68dfc995b135c21d86cf191932ae1388020979709c45e582f6941f27fc1d48a0e994b14941a58502993b09dc17b4c1b98361e1a61ec07f18790f1e3218b5d078e08c264bc16518c9325611c8256991b10ec26b84b7026a3202644c2391e311e1e0f08786990f05b40c74c6d856231b263ac52d18ea149209fc13f08f5320e0a88b7496d30adc5b44c8182ea12da63dc1e30041218e2a8886283cb07940104c778232035a63ac33106ad31ce1978356983f156460f4c71800a1c9a637c291087a116a634c151034931962b78e468d7b1af41e04c5f84722e041194a5394a629141d48a3498b718f43764c418ab231025b3c929128a0e8c4a74b4596ce249a35fc43b09aa1afa061c40b01860e7a567c551074a2d1253dcacf07520e9453d4acf94e20e9c5674c55945e0e9c5204c4f8ad611da626c491091a249a5ecc5590dd62f6261cc2871871311e1dd86b28d1f1a3c2eb4c458d020dca621c4e103762cc2620c5610ac6279a61fc8230b350ee62b285a5077215da504c56107f60d9c5048598987b020420b4ad39dba287255acab507d20fac5574ab595a60fbc55a4c39850a299a349c6931bf130de2d586b704c530d61d08dea980b0fac6024c338ad6153c3f8c4430fe1111622280209863007c0a945378a6e0f3a373c5590dcd2fd61b5844317e930be1b589ac985b120c4af4abb8aa62aea532c287050a2992352c6a504b530ae143828514bd30a60e185ed0801309e2b0836707f628242ce4c2587f23b82611c5a30fd315a47254631847e18c43f443b3876615f2207c333081d2f5600f836e95772aec2df49b597aa26d2610c0810829307e6fb8574983b022c1ab4c1b86d6381a60cc1bb1215305e1b5854e8d1f1a3c1e74c15877e1b8a609c1b9036a070a608c58f04c5303e19982f8981b0a047184c0b88722f1a5d4c43908b92bb62ad8ba8956f135c5ba4aab89ae11824d3caab099e13044d34aab9556130c4c949b1803e0a4245bc439116d265e4d884c10986265a4d8cab7099e26c256cc93f091624624edc9db0752273a565cacb18162bb2565cacb15b20e9c5364c0b874a0ea453b4aed951e0e8c5764c0986663002603c43709be128a3cdc5510f3530162eb868f1bf1300613882f89337266c26084c3097a26724ddc9bb098612f44df4b319662166a5fec5610b352c4e27084a10a66166a562c3bf1c352a6e13c845893772c7c26489bc9337266c56284cf1375266e26384c913352a4e54d848d09262a4a54dcb1309222a6a457c4dd0a49216645784cd10b111162b684450a9d2fee1fd8aec97f3124448142bb85960b1415d8dd295cf0fec5734bf789ae1e0a5fac56b0a9d215e25f84c310ad2f7612b88231c752ed626b8bdc872b2ed41ca4bf3899a177a227c44f1c052fc626582870d892fbe1b286c497db0cd42914beb869a051a5f3c3bf0afd2f961f785cc97c72cc45d74be18ada084a362c5550d892f7e19c81b30a4d14ae13b852a97b717343108bda97bb168c2914bd5897e2f525edc43709d212825eccb2b0a452f5e1a685229577195c12d49b5936a1334265899a936b26d42678aba97ab130c260899897a737ec0c74aa580ba17843138312910f221c44983f31549221e1f783f1110d2f4644d83f3155d2f3e0d9819e979b0cb42124bcb865a0cd42944bc9865a0be25e3c56b08e92f0619a8502913f0e9444f4bbf8916259a5dec0e110fd2eee045824c977312342478a9c976f38cc11a4bb58a9211d25d9c36b00412ec60608b96975f158c2cd4bad8ad60e52352c62d0d492eae13c827108b1050e0a1813508b52ea61d2879a974f18b41ba4ba589c213a45854ba387f6367a5cfc4bf149d2e762d4842a9737031406b46e78dce15d2346c68d1bd528762718a1c97033d142cd48638ab21e6a3c0c3f30f011f5e2b188628bb7024c2ed467d866a)) (q (ReplayFast.packedGroup 6 0x20ac1b28bf7165e178413e8ba6846705b41238ae3007a087c0ea805900ae01546b98ce105d20384383419d80a60874123819d15c61fdc38c844b103e075439582e9098210dc3848551094e1c7a0cec0530e4a067411f8dfc833b0874029844b103e075439582e909821c242a88bda80a7014c1f0872480a70754123821d04b61c242418053078e154403d80570036094440c871902a6073c339823f0bae3bc438f819d0466038437d43c780ae12fc266877b0ce61dda029c3c7048e13640298057034206cc384825b043a015c12388190ce61d2c25f871f047212762a88e08878f37e4123425b848e07541e1821d0aa2015c40c8673104e0f843e0825b0f22157438b87ad03b608e451387750b4a06cc70482550b8e2ce424e83c70ca1096e3d683c304360784387871701c2096a1f0c01b1035096e041824b0d5a309c4034247950607546d58b01048e2cb4389424783aa08746d58b0116521cac1f58551048e175c309873700f61c7c0e9825b02da1c6212dc1d505d2016402b8dff0a1635ba123cb010fed0756029805703aa091c58084d91bf216940d1872b103206cc0a286730e12208412d879d04721c0212dc057103219cc10e85510b7e195c6c387a30f62096c3d6424780f6091c3fb81cf048e2cbc10e805900aa1c2438685cd0e22127c1f0870a8e23016402a83e10ed9173602a87bd0f721edc2368acf0f75127e3868709165e087402c8055093e0f861fa8b2307c1127e3f2805d0f4e0754384821d0aa217340bb85d71de2014c02b87111ba6379c0c78789028a127a386c70d028a07543848b2f043a154412385d71de2014c02b87190f7e20743d4816d1bce1e3424fc21b093d1c363b881d50e122cbc10e85510b9a05dc38647119b5631fa386c7e7103a1ea4386805d190d091e0ea82250b56098c38887f70e12348c0a28b2f043a006c0d981530e621ce4123876d0ece1fac41487688e731e8c3d387eb10521e92398cdab102a1fec3f588291011091e10e85511961075639c821d0aa2020c03d87411b562c0439881d5116e091c3be87370e3e1c9438c816d00ae06ec6b6477d8ffa1fbc3e187b50f3220b43be83ef0472076c51348b780f62c040ea8dab00a6015c10d88b70fde1c4c6e0877d00ba323a45bc21b00ae1c9439b8dfd03761c7c0b68d6a8e6f36ac3a547318e822c046d5899b043a1c4469187eb0e6e1fdc39888298aa20d8c1d286a107e22cda3fbc79d0e0208ec37e47eb83c2160c1b488b719cd1d0600d87f70fd61d0440dc7111af6371a3a0c3ef1be2206c3a08829043a154402c805507ea0f842ac8c249be337dc11c8df09037206c10e4acf8ab62b3a410c4cb0982209a40dc821091a206a3fcc0570ff619cc3fc4e0186c60e941b94dfd96021c62596c77d1b822cb43f747f7843a1ff424687f68e831d0410e4df995c61c92253c16d094d32460b68b2c98ff015c3398818965b0164029805700aa01746488c7f05d203843d8479d8482090c11e879d1af61d7a38bcb2d0e160fac38347098e120fc438b47098e122cde1f78706903f1d2c6d58744903b087402b881f1b5619cc40d8483103920a625d861110511fae10e87ef091a1faa40cc81904392cbe5978b369bef08743e0848d0f8537c610e87ad091a1ed26bdcae316022a0e3a28a8304392ff611483b29747160c1fa8594966b37cc5fe4a1582da35ea24bc023092e14c430585d290cf132450a45a580a6015c59a43cb857e006210ec7591be237746f883cb0ad208742d28578879708a40418df1049a16942bc85670796020c0428417049a1ce45d187368b4b021403d805900a6015c2c785a50b4618640eb84b503421c7c38c88670ea137c611087109bbb020c1254dd38f4e05b440a4dcf8872159423d8e4f16e9219e02b8867103d0f2e02c80550a7e0f2c1f1c3f507c535ee2748d7a9b8f054c6914b6584d60c84158830716ca0a926e2c64b1e9106763a5819d02da1c7a6e0c77d105a05b43da4db786d20f926dac54103d911fe21c847e9b6313041f985de9b57015c02c8074992b18940d14c3f987e3252212c4251b47164c2914da1875a100c21240418082346a021c0410085366e6cd8066842b027410a476389961d8a6cdc0a9014a0b8a6c6c563047a2c9a0f3c45908b6079c0a78d8984ea00825e7c2391bce09540b58bce9b0f08e4704413d827a07b223fc13b08fd062e11d818a9b03078c0f64c8389b6320a6bfc4db08b532761b48c9c9afb15bc7204d6983b608ba1e6c3670799359e19b84fe8ce71104339426f89e609ba377cd9908d6350a298c091007d14be25e852f0c42128458985311db914be37785cd0a5e166a2e3c5c71bcd35962aa83f10bbd358e6b0896d12f212044b94d619ac225ac24389669ac3120c24689708e831d043a84d5f83d6098a6aec02300bd356e05880b69aab02c40754d4186660f6c3f04d3d86661f8269cc26b06420a9269bc07f01160d62600c32d1801346626c899100ba299a604c0a1024904ee09d8162979b0ad41a0440584f20f8c1ef8c0908b907e62698d18805f00bc01881f887bb10145e683dc9a6b030406b4d338d920a4a0f2cd2d03ca3192698c31906850ebe2d283ae8767159c1d9482390462eba697c22917cf168c5f34d2d888611ea673c21b03c2339c64b42798a920f7c1f18279181d34ae22084769a53) (ReplayFast.packedGroup 6 0x2f441f883ef11191fee692824312f91fe66f2850b1b2103de03f811701ee39e2013c2b3004d1fde15f8dac8feb013c0d38ece808702bc1ae40278bba009c021461b8e1e186c68d47cf89b61f3c0a687488fdf0df41bf8cc28fd71fac55f84cf13711fae26684cb133d1f9e26684cb11891a4e1b380e10d251da63b482568fcb0a142dd47d986620d723e8c33505ed1f3e34a84588f9b282c2658a228f8f2fe448743cf87e203841b283ce8f871f0c30443cf879e3c6229bc0e107da14da3e1ceb70f390cee048833a8f8329141f8886e8f7f24c426289348f7b126c0b846df973e29421cbc3690dbe06641cb47bb880610a2117cf19045e1e747388b86828315042a3854d028101e608280788e3315ac38c43cd82360f32004c0a10011096e050825a8317130c0c5409b81362dfa1eec3f507b91c3e1908b62869f0d3c0a3422384461c3a278c31b09e11ee62b587008f6f065c71e430b9d0a0c2a298c0230a611ed62b58d2c8f630df43fa431789a60c5a137c4d104dd1ebe08880f08f5b155457645bb8aaa16ea3d4c4d119011e9e2658aba8f4b12f458947a3847208c2061c56f01851e862488bbe881f0f6c2074079812601e23cec10b1ab51e660c08d5c8f2312b427e478d8a7e2e0a3c4cb531b591df621c8d6708e91a862aa86a08d1f0fb4070868e872b15ac1ca435f8b360d7c289477b866e340a3bbc777163a13a458f477789c2138c58d4775897e13344c04191848601741f98dfb03211dc60278e7e8edb39440e9469385d21a4c25047699c6e07d23b3c1db16b91d7e0a28f348a67339c6914431886214cc59584b28e972994539828315591d061f78ee08e7316ac36c40db8636036a092c1070249146e28d85170b2914de72286eb0c861a4429b82308e6f1cdc426823910951cde11f823b10bd1cc6121823d12fd1cae526872b05022482395c80314991c961918a028b7b16a41128b4c8947128c599822e888b0784662844481ff08f42de80fe8e3f16a436c4719876a0e6a38bc3350fc11c4e389848109122482389c923091e259a388c23d0f3512be268826f095e19ca36cc5810db11c3e1df85690af917562d584d90ba91ab60f0821b0d591c361f985868e1703041d886fd02c20084384c36b07351c1e10d810c8e03110c23a46fd83c2086c63241fb83f605844d782531b111bee21c8c1b156d1b0e10c825e8d830fc443d465b8ada0842207c115081d195e29f854d0421057e0d6815e8c27090c2678aa48c1f090c267805d07e62f4a2f5c4bd180d10165c284048b9b07dc1bf8e3a8b8f05b40ed823b045d0dc61d28363050e0fbc1b8400d813e00320aec3c902b90a6e050829a8b7305b447743c58276393c0d140d585720f12006c1ab1d9d002618d8107056a0e0c004800d01a9002615a810707060022037c31b055a01ba2ccc0af1e1d15fe19983db05ed0f8608483e08af3026401f400980120a8a24fc49f085d155e2fa834089e30ab42ee44ef8472171a253c4ad02f5127e2c9852c8843064c0e94419822e03121f0c31d1c210f4e01a80ab01190f3619885ea878f020428043c5813a00fa051c0a30a220d121d7c1af02e2183c278415f809e057a0acc5b902b10b365218a3d079a2902160c107070602e212dc31b056a0d12123c0910cb5079e1808d3082e713cc69540d582e6002401cc0110545006626885810b46006470580d50aee0cbc1db803881ab159c1978039983a105200cc5a3007215fc11385a30b0213442ca83e70a5a148c01c85770ace15a42ab801909ba06cc1fc81e707ea204406a8a3113e621ac51980e11411079e2d1858109a2165401c85770aae14f400c852309ba14b41fc8e2307a612dc50c8b8503ce28d410ec241047221820f3c8fd19e6079a06ac59901aa371437840d593822ce44f9403989a2160416084d100720c5c00c85a30a4613cc26e83f9076e03520f3ca5f150e132c68340d5874233cc544855f0b321bac3408a6d14ee2d1c6158a86807313442d1852309ea14b41de83b7082a01fc08d821d0dca0a645c2881700e900662d184d10a5a384c00c803902360afc15b8c5c8073168c26880d5048e00e412d856703cd096e2d184d10a4613d4296825b0b020b320f3c1e70af10b3620a82c188321b5a06ac019059a168c268852d0032096c06a82b1056e369212dce131679079e2c082990876079a123c01d1b560a5200cc4d10b4614b4709801881130b046ef401989a2168c2968581003231ac1608c6301121b5a10ec4ab03ab1b3c14c401989a2168c296858100321654044c08705322e1450c8074810f0f4c69e4039800a13442d1821d0a4613cc0ea873d075e022404380390b021f643618b5907ea0c5c20b82470f99087639e84d10b02382c002821d0e7a075401c84d116b2108418b84ef0f9a1f64123c7c71ab211ac6eb421d89a21b020eac73d075e075400287cf07f61f420eac73d09a216041fa86d6833b0fc41f98aa880a71c7c0ce8247043a014c0ea823b0896020c02c805700aa207c261816d049635dc67183c507923b7a123cdfd00a5067612380531b56075410e855115c61fdc0ce877b0dfa1d7c3b388c501c20d94119c4c1180906761238ae300a61c243fb819d03aa08742a8825b098608cc3d7870117ee1e8413e82e91549096e1238ae300a61c243fb819d1b56075410e85510ff2))))) (q (q (q (ReplayFast.packedGroup 6 0x87422889f28a43220c1d28878800b0014290482d800a20b2415c005105522860028e3e8f9f00143e7470b800a1c2a37dc0050df507ee00281fa913b00145d947f1800a1fc2446c0051865079600281e4888b001422240cd800a033242ac00510a921ee0028d8890bf00146554599800a166234ac0050d2920a60028c1a903f001463d4813800a30da3f9c0050fe51d2600287488bef00142fb42f5800a0bd230ec0050c3906c600281b08d6f001435b480b800a3882404c0051c1d20160028e06811b00140464347800a0d1a010c00500411ede0028dee8f27219c461442d8ab60e942164451847208f4435444f87e20fbc43a444d8ab60d8c0ed844f089a11442dd47638aba1e6a137c2e504dd1b061f486c08e9708e40ed855d1a1a1eb411781f68e7b08ec65647338906248a396ca7518722a522cbc0050b2e34a40104045800a0112393c5a917ad1c860578b5a8517099c145471b86c61a8237bc15109b6180a353c2250d4d001639e800518e1196e2d586d488df36bc6a6846f1b7d18662d682628bb708f434743cf847a0f3a002c5db044a0012213c3f50e3d066e35886ba806b355c2358dcc800b186410d8005006a1c9a01bc19b199100d6396865b006a1c6c30c87210dee09043a583f103d600dc1d28aff1c0100de3998037172e2dcc1fc84271dbe35843aac4bb08b5196e32d8754806b00d43a5c3bb0e7900d601a834d0e7900d601a82e28cb708a430c444f889e1b1230ccc71006e00d439e83bb01ad176e1dd8035006e035a2a6c3f119c915160cd8cc689f308ec11e885a88e3140425942d7925225b42428972856308ec11e8830827f152c2a085470a9a04fa13bc23b047a213a136c8ef092223e20b7c43f0266116a0aec3b1025d040e28485111b2903965498b1517722c7a05cc4b119d501be0378c4d101625aa037c979100a24a200bc133002e058c51080c700de09da044c2b1011101be00b8049006a04cc70980ad010205bc072807b02c6288423881e104da15b441680c7187a01fc078821b0206118c0478793044203444048e190172357c61b812f0b1e057422c820102fa01bc4028b090e960a966ec82b71ba901be1528de31bc2376c288806e854b2bec53f8c4d15cd09de02482d910dd05760ae8cb883cf378415b8de28207005c7098049015a02040b780e5144211c40998163074215b4056807b006a078410d882d04da386c081416f8266005c0b18049144201ec01a88288207079c56540b980b2153c13b8808802f04cc0b280d1017204cc01a85450402005c26c81030106393c41482db0a3a2fec3ff81a08207151410080cf002e20940f48e4f0496196a00bc0b901a2011c00b80b3006a393c2b6886f02060914029876309f20232081c017016604cc05c8e4f10de15b40f78545040205f40f48463019e034440f8047055600d46ee882b0fe220b43b1858109f2135416d847505ae02340b786190206044c3db85db1026217c6898d111a1e32141528cd690bf217c2da80f30be6326464f8c9b0cca1ec242fccf519de33c469c8e270581204e68a8ca101e633da2edc8131a2a32846d4802b0bb5204e42f8813114e0fec451485f91420fec4524813891a210a3b1c7f105b611d42d2c33109fd1516099854502c514be270852e8a8b02e402380d10f06164c2c784d317ee0b6c5b5833106b6359c40941e7987a04ba0aecd8b1b0a364c6c78d9119d20c040ae406f80de19747658ee30cf203a40f38ca68a4315bc1cd8b730a8a153413644738aa6155456e44218a12027c1f043c9837620c2191c4d901690bbe1f782870ec509b660b80208337066c1c4837f1b91066e6e583831ba1005e063813302ca005c01a8e4f00a620a200bc0d101721484023803505b6393c19880170f060c5c2c7859306b6359c214401788e6213416d8331026608041368421002e066c16b861884db05f410d82db0662118c15580530c3a00840468265022613fc24c858109aa0b5c30c87b705de09b465442ef85de332c1918cd085df0c9c1908cd284db09b465a8cb318f232ec65b82a587922d92136c2a5197a19746608ee30c1a09b417783c918f9148606880b9026600d442f852116e62d3c10085a519ce2e222d2c82b178e14742d245218172217c1a4834d026600d45108bf70402136443d8e4f040e01dc154888d0a3a14847a5882908ea165416b80550a920f941fb488d89b204cc2d281a117f620a243dc1331442058c437c56d1099217e05c82da909b07847b8484b86fa32fa16bc05905ae0082416c58310590a961528cbe905b165c2a7482b97661c622cbc36d00410b5e13b8cc4842302d42c98b9c817304cc05c816483830e944a340b9806a014c72788290ada07bc23180c7008e0b5c70682ab026607a410d80211b120844132827104e6160c78e8e490c3a019c5588bff0b2e20ac05c8b5f16ee2de45b08b71168607041be80f3113920ae2f98eb70cca18241528ba116aa2e2c0798c08817316d405c8b8f06fe2e42414c56d026611d42218020904f089412e482184821a2a40fce1b04462e2240ec97911aa06ec48a465b9442031c32d4171826206b40b843998732313a40dc37f0f3920664e789eb053a27821aec07f01160d7240bcdeb1bea2eba40ac84909062112408c3a91315202601a8020900f0fcc1f7887690070e9c1d489a08ffb) (q (ReplayFast.packedGroup 6 0x164c2c8852486db13dc23c42c38236023205ec5731ac60db405e857305850db605e857300de15bc0608315876a1c645d88b7306d211d420986ac817b02f424683150ae601bc4a6836d0b5a123402983bb04ee211c47f893512b208f41f9836712860e945f8436d817a1234489894d12860d8c246884707e20e941208bf112690c5605e848d12c502f62b9895d017a0b0e037804780a62ec42058409011a0d1c0238d08817b15cc05e8d628323133c0c840bd858602f44ae8a2315de22c42b9805300de16b41dd827715fa0fec11e8536858735844a480bd12ba15cc2a8806f108616b402983bb1262131c13b895306ce0fec2ed88f884ef0fd42178429080e0d1a05ec949121e210c05e895307f623e41208536817b014c2c181e1017a0584010836d135902f610d81e10ada083c10980bd049509be26e8c1e84af133c55e421d83c2086c40481ec835f12f44b441a9848235920c1c36b111905c622782c28217143c2838be281bb01bc01789d701ba2a3c54a8a05110629d40b88a8507ea160c1f8823d0b56076c08582e7172a1c7c68c8c3914ce264454e816d086a35a4251864709ba05dc30f818d17be0c520b8c23d03b6154c2b180e106ca3c6432286490cb218cc2198435053e2a641378a9c81bb00bc547802f152a01bc2d4810b1476281411c855313ae158c06e83a1110625fc54283f502e20fc453a417199f63b8206ec02f152a042c51d8a0513ae1f743ef888301ba29d2085c4cb14cd03761f882390aa6158c4bf88211c1236342df8ee1023e04840d5832b0d0630a461c8b46805f042c037802f01ba05c44778183150e33cc0ed855d0aa206a431d86eb03ea120c2cd81551512137423c41a990f234920c1c17111de060c0d4880707e229620d4c1db074215742a881a9043a29ac1fa81af0c761bac2e68e3b14d20fe41cb41af835e349210ec23d0aa225fc0d7c4cb14b106a611e8551074a087469281a9035d08ce2c183f505cd08760ed855d0aa218ec37581f703ea120c2cd84dd045e342c31b87e70b0d06be11e86431a4a3c6426580e114b9060e11e855114de0fc41d28a79035e3c6453086370b0e133c2de898c82e30e842a8887710fe2184290887d03b621d422784cb0906220445285bd04ed0376085855d005e01bc282869f0d961b243218639030623bc0ed87d7047a307c59081f51e3235a406e821d150e33cc098832b021e15742a88711134212fc0b883af0c4610cc75b8767070a02da10ec69f0d96190c11e8d6902d63c6407080d903b61b2431c855d03ea05543eb8c1f06562c8408783f91be6154410e823307ea0f7c1b0853f0a921d9c23d8433086a2a5c2688430846708f42ae855108a229ac38889a1089a12fc0b884010c0e18a210ec23d14de1b046b281a98b060fd425d82e683071a7c365887f10c2307c26e8d0b10ee09dc427844f17e5042e03789d110ba27241f885591382260442e89c9116e27042a883a511fa272c4e689c706ca0384119848313aa274c059c56b095d00be10e806f005e0e8446b80b3141e2b2c543887d14da0fc443c85511a4a3b7c1fc881681670e8410e810b03b6060c05981a9145e31541f88257099628b212bc5510906229451c41a9874206a452c84cb100e03d20d4c3a104ae048408f855d0a0a0e941f880f5099613343e487c514b60e6478c86450c6e190c31e86f10ca234345d78e4504aa06a41958e5a87330364070846d14b9095e0ed855d04ae2f7461f8af70c821da4328848306560dfc33880e10c8610046b486971df62e1a059c1830aba0e842828a6f146e0e941f88a790166047c0d78f190c8a192431b86430c7a180437886511a1a2ebc7228255020211a424a832b0c1613aa0d7c0d908da1b02059c1db0aba2f7461f8af70ed211a41fc84dd016605541cc8a9083070e8443b887f10d621d422784cb01e9042e10e8a0113f627cc43083f1139e03d62d485510bbe382476f86eb03660fe45d7842909ba164c292402f843a26e42ae849b0aea1b2c36486d30c861a0431c864b0dce307c19589ff03b63c646b48b21005e07d4026810b016204c40d681830c9e1a340d7825501ea11f47008a6c8c9f15742ba86cb0aa221ac3e08a2f0e222fcc22687bd0c9e1e7224dc9b90aba087434f86e7183e1b2c36486d30656190c31c864b13b6076c78c8d69164200bc0fa810b026206b40c1849b0d1a06bc12a812101ea28943888bf31d061ef224dc0d90aa221ac51780e107e228cc226846d1461060e34f86d30c961b9c60f832b0d9629bc43f8a371aca1a3412a849b030604843b849db843a28044fd88611aca273e26589f8937327444e0885d139215641f8898193021c424d0c23b17e5262e53f83fb14ed21e62658a5e902f076c2ae863b0dd634340fb84830b3605540598879151106be0ed8deb0fae06bc40b49818996271a4bfc0e107da2c924bec13b08f123f61d089db13960fd420183968587201c52c415f83b6156440b8deb0d1a1b2c36486d30fae042432186390c960cac6b481f51e92027c0af41af8d1a1b2c369832b1642190c3258f191ad209540d7809f058522de4e0823d10b9229e62286ea8d832ef454044518d82114443b48a58ac6177c770863b0dd60fe40fa81f70b360554059887989ba0e62290c52110ed11461f883ed14d50f460b682e906ce03845db83d0843b) (ReplayFast.packedGroup 6 0x234a002c0470ada0c2c06180050b1e164c2698b6b0efa13fc198842a800b011c383814f0c92011c21c845904fa15b4383814f03c2014c4168c83061600141f1849308a224644618839123a10c4264824317dd0016383814f00a60ec4060800487c7011c21c845904fa15b4383814f03c2014c4168c830186234c4238959124e250c1f8824306ca14dc3628de90b0221ea115c3e309c208aa349c93f090e250a346c6dd0456166a338c64f090e24fc1d2894a8c9f250c1d2894c8363097c21481b1085d0f761d680f907ba0be230fcba90c3e0b4c5ba85930b1e2e143be842a8c8b24ac1f9883c8c730fbc41d4633920a241c56789088c3f2dd42c9858f170a1df4214453789260ea44a1450789b631a21d7c50712250c2e18580c3075d141e243891087c725d4243896e875f258c243895e86d70dac2b98b4486d7124c24589708617011c185836b051e0e6e02988050e0d0dae023836b087211742b6862886d70e6c16f830b808e320c023856d018615cc18584d3075e0dac04080490436203456583c107c6081406b43e3843636721d7c04706161c1c2c5850686d713fc5b5430b808e10e42b680c300a62dd422c836b0102074c02481e1100a09d476b830b04a50dae0238b750872116406185730a6e014c148836b0f7211142c084fe8737011c19880c30736134c1ad88b516d50cc61988b6a87370d5421c805316ea11641a5c28f1009079645a87d88187011c02980c30f9e011c26b80c3075e079439380b50696073c3f68b8507360c5a1d7c04709ae18e4061439b851e18ca1bbc3ad05c50d2e02384d70186348c139c14f0c91067621b8692833705c4245819c8187030c0238151008e135c63740c3808e16bc061416596fa2f62061c04709ae07942d4819b04e6011c327843d169e09f400f84d70d9e07942d4819b02ca187c35885510186086c10686a7199a340c19c8199094607ec1f183ae83f7154424588d1108a1e0449940c3808e030c0f2819b09ae193c1cd843d169e09f430f85a903f616a402384d70aa2014c12286b706962f64340864506ee16143fd883c8c9f0a440238053100a2aaa30fc17109160674422447586a60d2c272439b8862122c1d3894a84e7329436a41fb839e33341a98d028337014c2b68bf7156e187c139806b101a2dac222801709ee094c1858e9319b2091440940c38182011c0f280530186066c2c085bd1709066e0fd85a909ae340c204819a83f715bc26b86b10736107435d40c38ade16a426b805317ee2adc21c84750c9e14b430f87b506d607ec061839f03c21ad435b8cf88c3f10e430f464f887215bc23a84d700a60d4c35880c301190796023864f03c9192602986488c9f135c029864f0cb7053c32086598e922d3a327c64108b519263a4869508b1191e27a87e08c8b1a042ef8377134d190602986948c7b135c31cc783051e2adc319c053100918a600b880c8c47227c449439b89ae1ac41cd461f85222d3a0f2c1e50c1714fc48f41a180ce0682303c8c31072183c48b45db8b5609644578c1e875f245c4918925075e24722e6c0530d2a21ec5a745bd900a10f441445b19c1a384c32d453f8916257a0f2c573008e2fdc55b81e50a6f15b414883c11596203400b84ed1c3107960608573008e079426b86b115621af467c86ac8a0f10e4029882883cb079455b856d09ae014c35883c11596203400b84ed0889079655b821f0ada014c5fb81e5002e0a441538e1889d70d8c5f844bf87de2222226c281099e1b121d7c4c105d22f6a0c6c01705c102f602984ea808f011c05e84bf093e0eec1d7818d09ba11342ac834d11f2243c11c859b0de2192c1cc444d8ab215cc2a88483102a113447d8933047a0fcc59344eb89b217dc296418d808e127c1d780bd097e0d3439385270976134426c8e65036633640c688f912ce25a450a88ce831b1544241893311f624444b788d11e9208e4704816d0ca235e4315830f031912fe02384af985a2572251c7370827104c11e824312f512561f282f9186207b2226c483099624ca216c3f3154d0ebe2578245075e02f4023849f04320d346238495028e0cdc22643af843e12fc02380bd00a6348c29984eb094609141d7849509ea17542ac814509ba16ac616859b0dd61bb43158949085a145c131442d8a5a06cc21689411422062c4d244eb808e127a25fc0bd1a1612bc0298047093e0ebc6918153003e0a5c16d80d105bd12be05e84a38b561b0a24fc7a10e661e84490449b83e2035a24ac5ab00a61adc131447d839a14b20b9c67309e605cc68585b088ef01fc610447589ee11d2236c4d109e6148a1d7c24508f90c56007830a808f0ebc05e8047062a125408d805308da13dc23b446d892a046c24d846d06d9126e0298476892b086c0f0856d00a62134107811908ee13dc2364477882a105c2d483bb04ed0c5605e83af008e0c5424a80bd075e011c18a826f0ada014c3f88476892b09bc236c1610ada11b223ec34906a2023218acbeb0383070449d40478ada0304023831488db1c04227c053004111362d485930836148a1d7c3af089a09bc2b6847908ea05840298443004111361cb8430886729e41d28a6e8863246c1d289188827090439b43af875e09bc3dc80530dfa058401043af875e15b4029870a875f0e5c48f43998b5209540d9849e872f12441d4893c870b))) (q (q (ReplayFast.packedGroup 6 0x2ea42c5827d0fe60d842df868306ea2b5a0e5c0050276072c6f685b11906266c443879a8b630d2409d89628a4314843cd455b827625d2290c13b16f5101e423848710890f162d6842e864b0c9441d83eb107d0c961f983ed1259068e19281a286db1694605436b847a25fa1a8c00511d10d26246895c859b04ec6b0426f95b60e9457741fd8ab615744f141cb8ab615744f241a3955a0fcc44c413b818604ec1a8827303960c8c040807f017a16242938503034609bc1d08005038215ac1b5413b84e6030c09d81a380a61f3a09dc00504e61364061813b0346022c1a4805303fa0e8425785a9101604ba0fec273018604ec00281a3069217541cb85590aea1b4c32581fd03663d2420941fd864612ba0d1c4d906da019c1e2413b84e6030c02987cf0346156413980c300a611f409d8323077617dc5f5840707f212fc061827309b21c9c26e832303660d342cd86eb0dda1bc434886cd0c961a7c0fe8909074a0b320fec3991e92130a09dc4af034609cc23e81c1000a09cc26c81fd0366307c26e8479027606820fec84103fa08f412088ec8987090441a447d844a20920fec1c10ab215d4369864b0a42095436f84c2834709cc06180530f9e030c13984d9000a068c23e84ae83470ed426c80530ad6068c0fe808c834715243db847b029604ec6cd81a288fb0d342d48d0288a30d4423e42cd859a29221cfc451073d148612a87c0885b152c0f18658882723e424188fa87a73004170427381ea09cc06185a9069a311c2c981470ef61c9a1cfc42d11290e5e4878483122109ce13980f5094615642a88887132e177c375859b12be13a44b0427381860e5c11284d704e6180a1cbc0f5095d0b1607b825f02360e7a08bc11b022e0e720fec56b03f903d625f80f50c7a030a0cdc2870f0103d60cd83d3058a0e5c41b841310c60e8407a8840882708fc41843d381860f4c20980b50b26311a209c19b082626d4261c53f10c63b7c26e83a103820fe41ca43d38336128c290819b094639e466681b30186130c1e981c110c61a7c369864b04aa1dd4527453f8aa21564593452181862fac1fc89b51dbd0f4e02983d31a11130e029851d0e4211e20cdc22503350b1642b8858833716ac131819b0b620b14061819b072e26d429042c589fa00140cd80530986393c1b686b701ee0b1429f85b1856220d229fc19b072e26d43b14397800a20ca0cdc19b048608f445f419b936a066c06185510bbe1b2c1cb8521016a164c61a86b28a430d342a885df0d9616ac0028053044a130c727836d0d6e097c08d8c35025d0e5e1cb84fd844a10c62d58262872f066c2ae8005044a130c727805306da1adc07b879b058b0e840e0856b16e611ea0cdc19b072e13f412182c5000a154421887a70c1e05b44e14431828a10c227ec00511b1130e00283d0897f19141f8863887c715ac4064397800a22f21b5c13f05b60b2e13a8296858b001446d419b800a239a061c0c306d6030c0cd8839058a230c121891707e624941e582cb072e0b1446185510b0e18dc481807d11dd0b2e0cd892501860b141f185511186135c1128603028a16e4303419b8186066c162c053093e05440a68d7f03f710f4010419b8916030c0fd819b097e225a0fdc2cb0916030c2a88ad911a2211449981fb058a0a04267861319fe1b14172895506c603e44a542cb818614fa162c8d1048621120fdc2cb058a07ea1f1c0c3093d0f2e1e589850982263a1e5c4c3099e298a017c0050ae600ba1d3c3cb0b8505965b487f718a1030e0618c83074e24641d381650926250a1d3c165074e0f8c493883907e215443c9890287c70e9c2188551028a05941f186068863001418543a78926059446988ff04760c940b280050926030c474855d074e0ea43cd43d1827e07b21d3c4bb1bd22dd21cbc00511ad0c961f883ef111505960618c8302ca030c5fb827d000a0c941e88397086215441d388030596223c3c08aa087a30594192883d0ab215d436584130aa225046d8892a864b059406180050ae60e5c1e88a7b18aa2b2c1d483a506490e5e55b814f17ee014c2b5813f0492094c43d43259312130c1cb416581862adc5fb84d7000a15442d581650bb614844e485b1130e29c44fd84fd03b605b438183250bc5176e64180c28a4305940618ab70ae600142a8814f02c60f441d285db0a4229ec23c89cb131227f41f884dd098636322edc00501862adc0a7816300a61ed401043d1800a030c55b814f02c609bc23c426183b60f420b2c0c3190605940618ab717ee001427e85ab0aa216c446d8941118e23c40b681db064a1c0c1f38b4082cb0ea42d580c3156e2fdc13e84d7000a053c0b1880d0a7616541f3847902ca16ac28e82610bb6098a29bc3a707522b321cbc3a1074a272c4c4853714b5030e06180050ae60e5a136c5a90a49030e2b9806f0186118c13684d9104a07242d585db04c114de11f83ef01e90e5e1cb802e818715cc002802f0aa21244061893d12d2233c47c81db0e0611461f78930861704fc79a426d8f8e00142b9802f072e09b4061815f8472057a061c00511ae12444714047808e121c68f8974808f011c58c84c11585011e25e84c715810016061800506d60c2c023870704360eec673845109a613ec338822b1b7d114600280470e0e053c061864906d50f8e1f18493118616e449243e39d76) (ReplayFast.packedGroup 6 0x11e20d8c1cd03d2393c5108201040e09145fb811d05223d3400e8b5a83170f0448f80430b56089437f822104be20941278eed0a0630741d38bb50529040e09b854f114210f40a940e58fb61f2c3cf87610e0a32443e9404381ca08940218e130c31010e07281410086156c1e081411c2601240238081015a2c7c27f8102828308940c540e5874603940a082250b5a186435385b1048a074c03d808116de06c41fa841682830e8c0218355167a2492072c3a300861b8c28980e51e6a078c2a08547044a0504363451387461b8c021815101c90e8e021822507463cd42a0862f08ab011c4bb43a38086249411283a308aa0f0429b8618852b30c414a43a38746054414c44558086144a1d1c047074506be11e81ae885708940bb43a38742010c1d1842b11722bcc56f89bb137a0d8c12185b88857010c1de8355074e2a2a1d1c04302a203940a8822500860ef437f8a8b0a422c32109c22503c2080406582128283136c6758625028204721b9c2250c32209c1e0858a856734dc1274043808e010a07bc58b01ee0972156c10d053b012403f80ab049e209a07bc0d701ee2e6a0ecc85f04e2053c14a418b8b4e2c0a0bbc789055a2db462840b9926e0ba44ad40918566369a021c04303ca062c0488a7d11062a7c53a856107e212f42aa86dd0dd634945024091844a18642d081e50366024405c81770b320e8c45184e10c4a2acc65185db00ba26aa0bbc225012216842f140b9853a11541d1842a812308942d081e511762bd4570836307460fc42b0809106e61a1433f861702ee3bc40ec80b9162d16866b385a5025d062e02181e50742062c2d08a7d110629d4270856106c60fc4453859a8b43010c0c583a103ca115442483a103ca089430c81b30ffa16642aa85db0b422acc2d989aa8bb7189411286c709b605444d88cea8b430d8c25e87310d41166625e8ad1155e13842b0833d06bd115614e8455091e22ca22ac3f108aa123c1b98af10cfe138459a445586c610ae2478af0853b123c56e41c782da26a20c5c3a103ca089430c85ad153e22ec4178af515c20d8c1f883730d0a19fc30b81771be63bc42b0829d03b22c5c05c84dd18da16646b385a108560fec1fa8b04817320bc3f882250c3206cc05c89bf038e348c0a2818b1455071e4df89f10b8e28aa05cc2250d8e136c0a881c7052209c403389b10171076614285db08aa07643af429d95ea2a7c3bb84fb163a0a746d941e5844a186433183bd1c2616c2021c22500862a3c58783c1159613846df81e5157236e22f1c4e11b7d176e21a87e48087089470e85a70fd2089437f804310fa22a424488aa8087089437f80428bab2bac1fd8af880871b9427d8225174a300c7768db31032175425e804319e636344ff40438b4e0894131804301a236ec15c8c568bab2c2c575829d15190ab65a582ad1895170e6d9846b1aa102463bb80908b732b7c1f886a08b670cf414087808ab7156c54545b1844a162c353455b95aa0e8c57445138b4e089470e83bd01a2098c5868a8b0a261bdc29bc1d3015e0592290c48f09122c42289c2250dfe1c4a159cc53056636ba24fc2630eda097a239c85307e6264a219ca47074a292a212c537086510660a88b010d8e07b4147881e869f0d3c13b8c3c880f160c1fa86f2875f207c0f641418282067a048c4fb1b7d00ae048802a85af127c16b43ad81221e62149c0a10525036e04c80da82bb102c0ae43678aa211ca101c20308310d262b5870a868f00b474e4303805a16ca166c3f30c2500ae01583028537042414d42b18b521092149c31b179904ee0f08c96818726cc40889a2808f030c09d80470457089437b4047808e068e1588835048622fa09dc0c3008e04ec0d18c83075e090420341a38946011a081c1030ff1037e1d68bac8187030c023813b108e08f447f40c3808e1234421823d11f102fe05f8865048227d205fc239047a21c2023c0050526121c02381a311c9011e023829306920b3411580470526123409d80c3000a24f44b480bf074a037c48742cd808e0a4c166848d073d0b36023855d0a4108ae1668047808e04ec0d184070d263594375822b175d0a4e09d85590ae6068c6b181a30276011c349840707e215442ad85d71be604ec34641cb8236093a023c13b008e320c4cd41af86ce0fec34741a388c604ec06180050aa2072c0d18c83133602fc0d784bf0b0e18dc319829311b62504463807d11e10a4e2a885870c6e17143d688dd0e9623ca0d7c56b07c6058c099861e83470014061813b039602fc0d1848d12d224f442188e3035e243c1f887ad01bf25241a388cf0526037a1a3c55d1885068e00280c30276072c05f81a30a2502fe1dd8053044a1a9c2d880d70b1602fc1a383768b6304fc79a801708f2359c2d281468b17106406b451382760d44231855112262dec2c385c50c6e250c3a588fe81bf0014061813f0776014c06f81ed0296031c415429381860eec06780df800a030c09f856b05c2092406f82ca839704ec06180050aa2014c44385b11906266c0e5813f052615ac60583e309ba058c0a7816f06162ea42c5827d0fe607b41b080cf1a120ce42df85df0d061ae41ba8513118e06ec4834293827616c40e08c831336221c2a885bf000a1b341498deb11b9072e2d88c830276266c44380050aa2014c0e5856b07c604fc0b1814f02de)) (q (ReplayFast.packedGroup 6 0x9243fe806d033a3b8426e83f90596034c1dd834d0561034e14c81b11b2e034c067829901ba06c46e182d118b1097612487fd00da2adc5c281d1103a097c5f485870c6e38241104057808a12fc79a8047170a011c07b85510946015c2df86830ab21e6c2a8864f05721234433890e82eb05d40fc405d80ba21ca022c04504ba0982165c7fd09460a52130c1ed0ae2160c16580d3019e0b8416b425d9e6a15c40228249170a011c12e8ced05fd09760e884fb103a1ddc6c1404584ba15c46b182610b0201141aa425d8ae20974130c04704c109762c0825c86ab153c1b78bd50a561ea212ec4d30876097217fc69510590b9e26a80e484f3164413c42c589ae02d215dc849126e017446a42a591aa25144bc82a512290ae64648e01118d0a962aa8866853b0a74152896a8567210411e88f6855b08e426142a5898e1efa14ac1c10529059e0b38b891b010a7626587be84e709cc46984cf12690986036826111a907060e08964852b25b44a7893709d62512130c95b10920fb44ad89771092253c475890104c224da0f3c2db05c20cb40f34285862e011a12fc25f133e131c4df42738992131c462426384c621cc11e89f684bb097422f40ff87da03fa0d8c1b10e5901f61398c0d15e6279c4d5807d14350a0e4d48aaf00ba226a139c9df15be26a403e8a1284c7090411c886884bf133c2648ac881ab009406a425d84ea108a12bc1b3115d07362208bc68317062c0e68982849f2a742748a98839b062c0e642458ac62e02110c04714ae27144c185c713ed079600f81e4842731dc5cd4207941a28fc4ec899f00fa2b1a102cdcd057e31820e3cadf038e284a0ffc46908ce354a0f3c0ad06b5079622387a883b316a45938ee109ba0fe41c28428839b090442d408985760224152419f992a067a0d8c1b115ba0a041428abe83630a0c1428aae833b3104593418d87be0f942c98bc917da0be20c5c243047e21ca0b8c4c515a5045e13a818d08f5040e14382cc80af015c26484c7098a266202bc05704ae26da02bc4cb099a2672007c057001e040c69180170df9040e14e80578206015c112800f076234d2081c057044a186408181c9007a073402b85ad044a003c12f83b101ae11d42728409025d040e112800f00ae0e34081818b02a216b414c825f01ba0acc0bb410380ae003c0b883b1022e040a0c5c22500ae060e2d6849e82e31a9c02bc225054e015a072c61102e101b627c873110d1015e02b8d23001e339c007805703c2348c61786fd0266113a02bc00f1c6a015c03680e480af015c036800f03060c2c0f4814f02a22b94096418381ba0a6403683550855015e036805701cb08941aa81651689015e112800f07a207a4072805700f600f460881a081cb15ac3f8812d026611ea036c00f1c6a089400784fd039201b469181e10ade0474072856f1a4634d429986fb0425039600d815317ee04ea036c5ab044a097c77684fd039a072401e808d030616ac112800f0176046c089806d1b6e0fdc5a080e501b901b6112800f0b56072401e81cd011a3274162854103da14f408d811303b201b47748b4f092901b61d3806c830713f40e6800f183a060c1ab8c73065a0fdc0768db683071a8c1aa417398ce197c17f41718b0204b20a0c4d10a5904b60c180208207348c12740f789e625f433940f584a63a1472880668123062c61d4075825a0242021c04308d211ac6d940439a8e119c6a8400f808603d4021800f044a0ab40a08225160601242c885ad00f602b423b83c1159601bc0a785970206079c2ea849315f501b62d780dc808703dc007806d1e6a010c5c2854102e60b5a036c0f7044a16ac00784d1104a098c12f81cd033a05c428e8a1900da01640ec80cd062e0e9c12280dc80db01b403a844902a505c60b880571c7a0114354419d81ee16ac1128263039a003c0f2862f0a7a067428e8a1900da07641d3891e833b134429189ed096103de07b800f033a2e14037419d81ee010a0c5cd470572352a081c98b1b7903de112818b01ee003c2c080d703d20674131837304ba163c104806f1b561bdc3588102833b03dc0078a19033a01ba0c5c0f7001e0f0430c8a190316067621d84d30d9e01d20c5c0f700dd05c625984b500b2011207bc00f044e18bc37f82210a7a169c11386e501ee127c7768a1909aa11c207bc2270b4e098a021c2271b6a18ba007c043001e03d611285ab1605003e021800f044a07b4691854b199e15043c2813f05ad039614c83a6801f07a411280430b5620946af825f001e1a1c06b80f701ca03d4565817103fe140c19b812e82e31a1c56581710b56368c1e241719596014c23a40f584121a1c27682d7029e1732072c205039a03d423c84f70a3a13941e28b3d07ea039207ac205040e11e427b84e5167a1f52007c0430b56357c112825f104a062c0d880f5052a137428b81711782010c0f28225104a003c17383cb07ea09cc5028a99153a29f44418a67033a2a120b8c0430b56357c112825f104a062c0d8817102c90a5602185ab1abe062c112882504be06c40b880f503ca148c26b82d682e3147c167858301ce003a07ac043044a20942d58d5f04be062c0d881e508f213dc28b8635052a0b9c0b883f501ca1adc12280f513ae281454e8a7d110626445338a85047a098214ac0430b56357c112825f104a06c40b282078a3a) (ReplayFast.packedGroup 6 0x57e129859482ab12cc17c410b84820fc44b588f90ae60014471804703b6121c4b3815f08820e941d48949124215ac23d815503260fe41d8896d0216127429f850b17d625aa085c96d0ab212ec0858b3109ba1c9c1ca8d62821712ec0d980b5021625aa15ccd9f1b320df46ce42b39de614c201bc0370a890ab61be82af0f6219842f483aa854b0cbc1614295809e1a6a140c509068509e60078248825b007409f812c83f311fc0fc40e5970a134c0a7813f01c909761de81cf845238ba0e5c567076e15f20c9c56303ea316c71d418d82a20172066c05909ae09145d5818d05fa0bdc18b8b850102022c19a81cb019a149c0c985ab039d0636122818d0a4e135c5d584ab00b2135c402845a831b135c5d5825d1432160c0c683d50a3607e417c85950b560544666425d848a135c66784ab0a4616ac5d58b8505f210fc5c2808100ce33ac666418d89ae063412e845a84c3188c456418d89ae2eac2a4843b181e09e40c6425d89ae2eac02c880484af135c035424589ae091418b8b85029e217a0eac31708760752122cbc918022a6a117cb4f087a10ec5e482de840f00cc02883211d9d07f62aa874083ef15545f241e38492094a04ac0950fe9055e18c83010cd500e67518e8107120c9c01c8156806f1fbc01b41d99a8e0c9c6a741ad96ce24a449b8945129e23541b1844c826304c40d6877083a339e4666841682c3003c0b08532839b212411e8900819b1344066852283630efc00741a38d4a0ac20b0c0c10e3220ac0b0878c82bb022c28140df8496195a05fc0f705ad02ce326869880af112c02b892f00ae132c2468483092202cc15980be8167015c01080b3029615cc0238581091a014c06f869f0d961a0423e8d63128609841b8812d1299037e0238573095e070413082e68167068c0078491008e123424182cb004230c402b8887052e123402384cb0ae6218c1d084af038202cc16d88d312860ce40cd405780ae011c2468483092224d448b81d91265015e2658057091a120c24880bf008e15cc06f825d03b2244c120884681bf0e5c1208844817f011c15282b90529015e0108145001e1234117848d0906015c423855103ee06440d9822080af011c00785ad0aa20d34103846d0282078c42281b30321008602e82ad12620ab402e80570042257202bc1d300ba0ab405f4021800a0ab402e839f00ba0ab402b802105a2037c3d6893c81bf15442ef86eb0ca2278c0d88255175e142c57740218e0e008205ec2e502d612da010c4c700ae02f406f82ad00ba00840fe81cd0aea074413783a1097616140ae41d193c60e944ee41cd89761b2c36486d30c8637cc325859d03a22f3c51185a9039907464f189ef07f6101c4f441cd8976161436486d31be6192c2cd825704a90576212834d0e4e0e6426e8822817b074c02e82ad098e295402b8a4b10e212ec52384330a9a307c1408a4f09ba1c9c51b4057808e02f4383805d055a0e7c0e9805d055a02fc02b40bd817a037e156805d12b902f638384c7097615cc16882ad00ba0bbc06f8021017a2bf44f787cd1ac603840e68c8909ba091205ec5a901ee0b5c1a6872702ba13d405e402180a6008206fc3690806074406f825c83a3358c0e882d685df0ab402e884285a3074c02e82ad121d0ac61438374855b1c1c15882ad03a60ac441b823d11d90ac602382b1091a120c24889351266245c0ec892e8563132c24684830922074c02382b900ba0a5415842b987e60b2a14ac49905720b2c16881b10e761cfc14a42d18e9e1d3414a41b18aba1e6c1d085510bbe19440d882548597211c422883903b2210215cc35111ae23940ec88e08563011c152c3971226240c0ec890c852b15444108e09023e048429f8edf03560cac2f8428388e60fbc1f8885084c3078409f41d18b5207420cdc5550335097e1b483dc84b31554177424f81420f82085c585021508461a6821083a7074c02e85731a46089418588251ac508be02384d50aa2081c1198351053a211c47f836b12b108861128618840f072419141d39a46074a0fbc8cf091a234a0f1c8cf090623420e9c03d004107461a683f51b41072e21d84d3096e191c0fc419d95ca0d3c0e9418384a609641534175882a337c19b852881a705ec0cf407d844a1062035c5a9174500862b98020808b36ac0234021804201740d184bf008e067402b8483091a01ac02288e501660d42022c5510b0e18dc2e28559008a2c9a035c047082602cc47f40578aa2161c31b85c50ab223e447188431b1a01161bc81db03ea07dc234822e8043008402280d300da1ff40c18294808b01140f1854b00ae003c3a4845c80af00843fe80450a961d5402b842d04921ff402b806b03962adc620806d0b0e178459386370c5a05d4103822100fa093a0bac1e302e9072e2aa828316a105d60368b2709ba05d202bc24900da01ac02b4183844a003c35381830177072c5f5402183a201140f1802100ba152c09f8225001e011c6b185ab0f521b6417982f108620fdc05d86b7069a046c0a341d1808a017409f81d084bb03dc03741d989a213cc39341d1833a011c25185591ac20e5c0e883e70e3e221a0e8cd610aa2218c24e83a1095e06c60d981d8833b1f9c46784cf126101765c2804680af074440e825f17d23824649898300ba28fa022c04500ae3cd412e80d38ffa0a9462087eb06ce)))) (q (q (ReplayFast.packedGroup 6 0x2b2a020c0190066017c6a28d4d18760b1c4438bc3001e1b1c52980c31a86219c6ee89270d2a2d3a019c0191a8a00040208033012a352c024840d078630ec10a85c90c9a1f8c6a4833318ee1052019c0410032351400083790af6168c70a8d4b00be00ca020cd4f0ae6353400c8d45055a351a00cc0011a8e020400c8d4d012e353c1be8040812f00640408d4d1a8e09f444383f9012a352c15a891b07020dec53683750cfe37cc2ce409599be046424d401981a230ec0408d05019632bc1e08d47053202546a5809101b60e246a78019124e14246a88337029206f200cc4d7176a00642d183370b82340a04ac00118e6353c047c389057e246a040cd4700020de404080d118760a441388d4900ce322c15f803881030de46a6805f1876351c000829104e2352401f806580ce322a020c91b057a010202fc001009101060248c3a807f0af401cc0410a61007e18283408003000400f8c8a806730ec10a85c91d0213c46a3400780ca15e2000cd05000e30ec0118001012a00e46a585790b96173c2e98ee30bce17d403c8cdd0066351401f8305010100fe04a80391a96023c03f806106820c640544033800e30ec01180950af2174c2fa85cb1dc600e46a5800100fe025c0ab80a8805335241e1831901661f8a003cd47014a322c0258d05015634fc0148d4d000200e46a5808f015a351400383051a9209c469e857f078633740798105006603ac058803e80670c6c01985ff0bf6056c2fa81c30c0a096c0db8126800f00e46a5831b1a0a00a46a68001012a0a4c33c86771d961834771805f000e0a8c06ac383007d017e0528c8b1a0a023c03f806100be031607983c3015f03c466e40ad9a0a029464580391a960c3414986791d96347401fc0c7195d00a6068801f1a8e00046828c8b187600e46a5831b07420254047803f0bb2182433c80291a8a0d0403c830501373374040cd411a91017e047807f00c21c3c05440298a62172c2f285c91d02008c18d830d061203a42788343051603ec07e84c90e35007e04a80a5014e30ec69f809b0072352c6a3831b012a023c2e985f5068a029c69f80390a22352a009c31f050100066a78d470002322c682804b006600e46a5831d012a023c0848013049e3b3c01f8c3b0156144469f4013802600e46a5831d012a007c61d80ab1a7e069c69d80ad0cf219dc765860d1dc600a46a4826b060a346c39282eb071233741e187af195d00a601c8d4b00be00a46938135094d017e186867d04e2351200fc1090026137401c8d4b063a025404780811786008c01f85d90cf21a5c1a08305061e0c441868d491a8a09c43f0867d078634ec2008561164e061c07d805e802735440098d3f015630ec6828033012a00e46a5801f09ce19a433c803f812a0aca00fcc3b1a0a012c01c8d4b012a0a6c2e485308027012c01980391a9602540d5850d049e3412000cd470066353c04a80391a96029c69f8d050002352402880131aa206ac21040139a9e35240288d050212029c69f80a5187600cc01c8d4b012a00fc69d81a70026007c127403f9a92029461d80391a9600fc0578197142d02be61d80d51a4d00fe01c8d4b063a025404785c90ba63a042fa8b8d068a007e2318505078d00060538d3f0072352c18e8095014634140528c3b0072352c04a808f0002029c69f80810356069c6a88d3b095a0be400f84a6800300b433c86751de60a6c000803e815b025401c80a31a9502a60c48d48812b00e46a582b71a8d00e605480ad191630ec19d80ad007230ec15f8d468073341401c8105020e33740cc8cae807300e40628d51015a02a46458d05015e34fc047809502ea05ba0c4c0f30cda33720bac5cb1dc63bcc61d802d05c20f4c20884ad1a761fd41d681d901e60f6c66e416f815e34fc0548c8b015a30ec0628d510b963b8c04a816f1de600b4682808f02ea34ec3fa83ad03b203cc0bccb9919b905d60628d51010212b460081791a8a1cac26d8cda82df091c014817d0302349c3c88d3a812b35246a380391a9a17247408ef3018a35440568c3b005a02a464580af1a7e01fc1908d1b1a7202541bc837d08c634ec6a787ed037a12a428c835302e900e60628d511a0a05bc01c40ed81da33720b7c109020e353c6a18caf071e0f3201ccd470b923a8c0628d51015a30ec01680a9191602bc69f8039064207646a4841d026e0de41c78caf0f3a1e5466e4137879a350a01cc5c91d023bcc04a8d431a7604dc1bc83cd1a9e00e40658cae826f0a8c68d82650cfa3522062c0ad187602a46458023011e0314394803f1a8e0ca40578d3f035602b461d802d0152322c0258d05011e172409b85fd020a337209bca1f1a8503160578d3f035602b461d802d0152322c011804b1a0a023c5e28d47065205bc6a682bd0af217242e585d11d0217f47718eb11a86042408281071a9e337465780c51a4e0bb40c4811f037d031603d80c506f20e4c1c882a304ca2282062c07f00f60314101820910f604dc1ec8bd482df351c19480af1a7e06ac0568c3b0152322c011804b011e05bc1a38d050212353c20e847682df34140b78109020e353c1c78cae82df351c19480af1a7e06ac0568c3b0152322c011804b011e0d1a0b1c16f02c50bbe2a984c50bad0ba62d185c085cf001402b42d182a235fa165c253062a26bc15342c385d214ba0c9c15118dd) (q (ReplayFast.packedGroup 6 0x1d22006c69508b900260038641199d001e00b83e30012001c0428dab0a05001e32d80068013001c32d8007076a135c39380090a4638345a7854916e635f40644009876a0214041805900aa16242c88069073a2ec4064400797fa00241a58bfd000e00260228758800f0c5c1da869508b2163c2c98007100a09ec0f387bb01cd001e1da82da800711a42e140019a8e008c6a680031a8a0abc00080671916001c6a48307001232bc0638c3b005614c401f85c906fa19346a7870f1a0a04640624009800e3524190800100ce322c0018d45060e008c6a682af0706177430d8661078638943ce8010800f00040338c8b004635340038caf070600240ec8d0502f21f0c03c4007804635340018d45055e031c61d85310b923a043d88d4f1732001a004c0231a9a000c6a282af070617743308e250bda1e7466e8b991a9e043c20083c301dd000e011800300120fd46a38013001a35242088087025d004e6a380231a9a0ad415e801f1a950036000800900ce322c00183f500463534190800d1876031c6578d0501260064079801181023372006c321000200240338c8b004635340018531007e174c1be85f51a9e009420d8d4a8013008c6a68d470012352c1548c8b001a35240088013187614c401f85cf06fa0e0c2f38d4f195e0464682807901d9004e0088d47001a352419080091a960aa464580231a9a000c16a80c7195e34141c180930032246c07980f9073a102c05740119a8e00246a580231a9a0af400f400d8012352c1388c0100b20a5c4028b848013351c0118d4d00020c6c15a80090cf219d47798067191614c461d80c7195e34141c18107002100266a3800d00460ce400482e3052100266a380231a9a0ad418d83390006031c65783c51a0a10bc1c18009020e028412d85a90022181409481b7002500360118d4d000209c46a480270cf23414033800d0525009604e8025001a0d02013c0231a9a0ad47658ef31a36035461d853100c1008e0688c3b1a8e008c0138d4b01220c6c0198d45013a00040338291191609c42988d490ba60c142ab40278046351c00180d1187610746a780cb0762023c65740238776000a00fce0d18750066083812507060044302400799ba0b1c29885cf0bce01e468240038002019c000800700060cb41ad8019003e30ec6a380d11a9a00040638caf0706008c6a2826700060164155868703820e743ca8cdd0f3a17cc332886d0081007e645800700060cb40118d4500320aac000801f004e112c014824702fa30c471e81531a7604e40c08d3f06b60cb45ab851d02a900a6143893a804f00ec196800106b608bc4ae401f8556322c0008d2708a60d6c0108505092d000e001801f0196353200fc003018e008c1d082e10031000e6578d49003e000c6a6401f804635140688c3b1a8e0c8401380071a8e0c840688c3b004635141bc83891a9e34146a38099045a04dc0214003995e007c6578d49005200641558d471a36198471280231a8a341408382c1016e07bc001802d060e1ffc645402d80320aac68d86610bd219742f280231a8a09a41468057075500a61d080d68047001c00c82d305aa035c0038001004609c4196835b048a0a5a011c019000e351c16a8c3b05a635341558d49004604441548c8b00720de41be8cdf1a9d008e6a48019000e34146a382d518760b4c6a682ab19ba0aa4645803901e60de41be82611a9e088c109401f8706351a006c3051915001e0068d4d1a9600641558d050142001c0638d47195e0e0c18d81070022181433a812904b6028c128850500272cfc69f40119d023a8c1518011016d001e6a58d050142001c6a780131a8a003400c82ab1876009464585310046035c2e981190bea06246a48319003d008e05085310b96173c77185e7140e01e404d40079a0a00340038d4d195e0dfc1fc839d128d001e0848d4b014200641558001018e30ec01680290cd214140338c8b0096008c29880070b92094402f829a805302842f78678802700346a68d4b00320aac0098d4f063a34140148caf018e30ec019c2150ba617d4019866a80530424050831d06fe019420083c30102337440d85f30bea00a2040c0f10226350a032c0a10bda19ec014c0330681004e682827d001a00640098caf018e0b72009cd4b0142006415580330026337408a8b99005203c2009c01300f2018664580258002019a009cd4b001a35343048ecb1a3a351a006cd471a0a032c657810701a230ec0168d4b014200641da82ab110e2f0c18d80db07120e1c6a780530026337402680650bb217e40068d3f004a322c01180f30cce018418881231aaa281c11f8e04801b000400680419aa218746a1402581a230ec68280cb195e041c6a580a100320ed406d83891a9e01040098cdd009a0aac058827d070e0e2c1df83a117862e4c2e48e811d4616d479f8d27004a02046a48271010e34f41eb8405052d0206443826b1a720c0c23281dd0b7616dc699894480cb17bc61d4013987600b400c82ab081e04546a485ef00a60c6c0008679040e023419b8d5100260a540d583051a7634fc0ca8c8a8083034416f8018806700041868064803300cc0688c3b0032351402082c914bd010600c8d450002019c645830d0082352a02fc1b703ae34fa020c001060e307442a8d488067353401980191a8a017c61d82c7008203740198d4d0dfa) (ReplayFast.packedGroup 6 0x446118067002600a401b8cd51a5e384c0b48e79049a001c011806f040900de0668072806b00dc4a581ff006901ce5c28013191901c60668c8c80cf004c2d184d70a4a1fa4014800704522f9c2d78c748027168c00982d0807706840bd8067007501be0ff895e80d7087c0b0400b8016304a02dc00b03e500560058014802f2b1c4cf816d14190036011821b001a005c02d807502ee0434065800f00d6377416c82a504960d7461186bd07821e34099889c80d708344378a20801b005c02d807502ee198c153810d059e003400384d90a2a080423c82d6801b198c00b805b00ea032c038817700d601bc198800c80e3016c153800f00f601fc03580df0889016e00b81f101a2022200bc05b0436005c0f080c7054e0a842b4856d05ad016e00b80c7002e030410d81e1054e01c41cd82750ad2082c00080cb000a01ac4b98acb00b501c60f0856d04ea0e6a00bc00f0436005c16c863f0092059414c800d801a0d5a00bc21b041a01c42b685690ade07840f680170436035c1e0806b800a01ac4b94071909a086c0f0800f05b20124153811c80d7122416b8007003d015602a800e80d320241d74065977601da02ac3bb00a9013e2428954809b3064465404b8aaa085a005c06b000a1c74005804d009e012c035855918be1374034865100f23d240d9850b0f2e1e2c268826c80170134027804b00d6156462f80690c7601e424c800b00e601c4686806509dd01a638e864300d2012a028c4bd0bbd012e03582e70e86012c00f80070e7d012e035804b00a200142ba84870e8e01ac02380570e86039439a83a50e5d01462ac806a80971b2c028804b01020b9c03540818c8601ac3d58083000a1e3a025c06b0d960014035818d0c8618ac02587b3000e23da025c06b00ba051402580830eb5012e026804b009e08ec11a818f03b6133c3bf40518e460204365806b00ae190c028878f0f56020e026804f046d0146035818d0d961aac028804f094a01ac02b80850ee6020c3b58051009a1b2c348829f0ec90216365862b0096013c2648085028a063c12186f8810b074c035408384661dba040c00500d501e6023806b8e7e09743ab4069809a013c36d406582fe11a40ac40619bce1854686405f83c2348c10c820118c9016e2358dae80b312cc3e884b680ab16b40ce822080a708e43454043918a06ec48240418aca07e201fc5530d3900ee0a581a4803f007c4b1403987de0ac2019c3e919f900be2218116805b1644344401f908e250c1f88555005a244c017824104ba25e402b896b00ba0544469801f04e63822017c663000a25e2016c8470ea208944a186190aaa06cc49a802d12f200840a2819111a606344b58057050e05842a6894c805b003c1dd87510b5a09dc4ac8943108e38d4331894d11d20fec1e788fe8047008c12e891e8047008c4948005125200b40a2805d01b900b6494802f1252245c2a8818d0876134c461828504fa009c41c402b817e01ba014c4d71b9d002600480278c1e02f41664025851e1e0a00fc17d04e606ec474817d103a06e40da893507de15743a6874f047e15440fe86310a7e218c084832b0752258c1278e770336042c0048780803b05345c280d28033155470440118b4e06c4370400d86b2001e26b806b000e0ef400683b10032135c0088047156a064c0c581ac802300640074007801a073c02384d7004a116413e8007003204bc19c8193002229d44418a67132215543c040118032135c00f8c6f001e00740f582490021007626b85a9000e10a400c802508b216346378193001e062c148801d07ce20a40d640258032007c2d484d718de14f42bb845702e60034011c0471251007e00c84d70b52384c2968353009100665f58007800e014c26b85a90046006400684d70b52022c012801f1906340a00fc11b04a60064690801e804b006400684d70b521494641815c8033001c61e801903a2014c26b85a90a4a14b430e841b02bd006600c800700a630f430e85a91e55008e61e80e31015001e26b85a9001a0bec02980070812340c26b80230a86382a011c35300a6008c1a68ed7001a0bec26b845b00920b2c705400788160bd45fb840b09ae16a4405852d014e02ac003837708720a4435889b10f0e04b2011c4090816135c2d485f700460d4c29640238812102c046401f883616a45a48e788033003c26b8726802714f437a40119b3a366415e8c48801b003426b85a90a5a0d4c21d8459058a1c7c1fa806717960a4428381e4801b003421d84d708b2004439382570e2d004600684d703a9003621d84d7096e28645c2400984fa0a12003cab70a7618a41654003800e000c15380530b79001e5fe805d000e333c3ac8694800f01745c28bfd1a02001c4bb8979126e23540068973128a002405c875d0c42240411d81f6801301745fe800908c2163c22e843d170a097c4b2400997fa01745c2800d12e6001c46a893704fa25142aa801110920b341728008802324dc1f7827d12ee10dc15d8010801b2ff402e8b8500060db41bb8964800f2ff402e8b85101e35fc26d827d087225cc003800d033d0046680897712f224dc05c84df0cde1282006c05b1a0205ac4bb8979126e25142f583ef0d5e189c18982e50172002607c8964800f136c0a1400380a6033c5fe800700ba00341f18973000200245c284fb00050036003800d027a))) (q (q (ReplayFast.packedGroup 6 0x540238087010205b41438d70802b115400f8007000a0d8c01d8363003e001c0028455086a0d9c004800f069a002c0168297181e020c00b80711ae235cc2b08d75051209fc18c80b30cf200540ef80210a710046004800f069a001c016808d002201e469180271c7a054c0558139009e025c6ba8085052e303c6b883011ae50046004802d001e07bc009400b844a0026005801f006a01fc02082410aaa002424c8091001602dc0d485870c761bac31b8011001a078404882410b02382403b8075012a28740518707077608742b6802e8023219c0338037143a158c030400980ba00d40338455016e1554048809900a2012c0fb86eb0c6e188400484e10dba1e94054859f0a6a158417283f90462016448440098122115404c80510dd6138436e87a50152167c29a856105ca0fe43d180d9001202bc022400b80ce00ac006800b00520d9c26c80b7012202642ef8651002201bc7a481b3016a01ea008c00b00520d9c029802b013202dc04881af0066023449d8011011100ce0d780e10bc218b4300800d005200140be836501fe00cc01c81010d42024c14480630bb21954045402b801600a4029809906ce02dc002817d00b601e41b5802a80b70d9401b809103b60dac2b1806f011e380c21a809e805313640144053801601dc05685a901622e52005c0350aaa02dc0208043047e01741f785df0dd601cc28280a100fe019c0298d8700ee048408f81b5000e00141438259059a0c64005805b0bda17d40e2800d013a00dc1bc8e3b06d6100205bc0b700ba133c02140b7816e0172014c075005102de26584c1016e001205cc555006902de35f845481670aac19f408b8556022a011c2bf004500261f2800881630fd400440af86d20022056c583001102ae0a3800e80af015c00640a987d60b0a053cd23061502962b5870880770fbc0d1402d801e00ec22a802d0e7100ee2d584d908a2072424c803a813f076c2b182390bbe175c7708d8700a618ec77883ff07fa027c0fa81311bcd0016002896c802f001400b40a3800a25ca050c0050575027600281ac813700140e64099800a098a04bc005038d01b6002806c812b001440e4091800a1ff2047c0050e2902360028800811700141d54089800a2b42043c005143502160028aae810700144cf4081800a2aca03fc005109101ee00288ac80f300144ef4077800a259203ac0050eb101ce002875280e30014506406f800a21ca033c005120101760028936808f00144d54045800a253a021c00511a901060028914806f00144754035800a2512015c0051135009e32d8c30802716b411286a70176127a008c7070692339a002c2e7000a004c008890f006e238a008c00500260104003801f008e134c0c680271182121c01a80110f060a0c13e802a804f001c00f8285099201740a280470876134c0c6855104fa12fc25185df0ca2010c013883707920952021c551120a010c70440418026011c0c68551121a233444388670082007a009c01300ce01740a780450e920a12033c00500260b9c2a8874512ba238c2d682210776210c0e989310366051413b81910012233c0e4829d06d623e202cc0d91b6e002202bc13b018220aa027c4d1084e0162026c1451a4501060388b8480571544433803507c600ac0c68ce5118d00d60c688d080571544433818d1191008631b873c80270034009401d849200d200cc1e11a4608641008be08027011c00c80230926004c00f4019808e15cc015401189a6058a004c0190012305400c8009003a00444a985530042002400c806f12160c944aa88cb009a13342d18a291c12255c4a881b3069a0502010c01112a60084020801f09022552026c553003e05c44aa404180120064026804104521de2026c2271049010600483f709b2308c0f186d68043002400c801d87722542004c00912b50066004895b0452008c00c848f003e0ba4027401992a6004600884db02a20072008c00912b600840088c15003e242c026804100de015c4ca84c90031015e026806f098e006600c89388083221455183f3112100860088009003e256c007804d002200340118273125a237c19e856306be137427084e312ae01044aa4011801200444ad4009864a01bc00280570012254c41f801f00ce01ca004c021028a01d42a88005008e015c2688953107e232c496843b001101d6002818d00ae254a039c18d119601740a28551032224b2037c83f047a23d2016c1c9005900de03781ef008e015c2b98075048200dc0d980770dce01ec03c8073017d01e607b8b0680ef07bc023805700de00dc0d9807700f2134429285a912b901e60f7804700de00dc03a82410ae6358c220801f0a1601e460f407783de011c02b806f00ea0fe401b81b3048215cc26e8c1f00ee01ee6b1844100f315cc6b181ef00ae0084727841f04de0e7c033407789e60b5c1088b06806f07bc03a82410aba095459c8b3109ba194c3668deb03de01d402b8573006e01dc268807905ae1c9c583407983de03da03bc3f9074215cc6b1839504dd00de32582410aa200dc498407580ae210a037c4630ae6358c0f7806f008e134423181ef00ae15cc16b88430e4e1374120848b0046118c2ae8573166206cc6b1807389a202d2037c05712b9019e285850f0a7d004e00680f7002500de263870c805305340a881fb08b5004e003860a8023) (ReplayFast.packedGroup 4 0x6007800d00061b8c23181690002001c68b86d100ca002a007c007128d00361df8002801700042378b3b06fe212a004c2230019001e3748002800b001400181cb0dd2003c00680c701a201243438e1b08ee0f1c0b3801c800b08a4001c0110012003c10c80050016001c282800300aa01da002c0090022348c0f08219001601b400380910a0a02dc002820102a6120400d813900d6028c02a80190ada031c10782a7030a0d8401a81c10d41004601b800700ce002c0368091002600141778ef1007e1bac00880a30ac62ebc6b486dd09ba05ac22a844109720b941b380050016010c01a807f02060172009c0110146002400580070a0a003c01e813f044a07b440280250b1e127a008c00709c6157c0338091001602dc021803504761554593400b8012003c005807d0009002e00384810146002c00880750012003c11283b500d2029406380a703d22fd40c180f4801701140058005006a0d8c02e8091017202dc009401180ba00d404880b9001202dc6918151000a00440228363002700e4316809b0bc100460048d23029601d402b400b84560022003c0770012003c00f802d000e002c02f80128017007c004800f005a004c004801f005a001c6918c311c7a054c09c804f08aa002c1008001006204ac007834d015601340088005052e)) (q (ReplayFast.packedGroup 1 0x14000895e800b000c56282791b3209e4002802318910006000827908c605a4377400180060ecc0018463001e00343718687000214045dd83370571) (ReplayFast.packedGroup 0 0x608a40018009000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26238 : (runProg 6 (evenMask 217) (s26238,get4 s26238 0) p26238).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h48 h52 h63 h64 h74 h76 h80 h84 h87 h90 h93 h94 h99 h102 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u73 := (R u90 (R u76 (R u74 Z469 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z478 74) 76) 90)
  have u66 := (R u90 (R u76 (R u74 Z480 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z482 74) 76) 90)
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s26238 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4584 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1375,(R Z5526 u93 93),Z1375,Z1375⟩,⟨(R Z2423 u48 48),(R Z6560 u28 28),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3456⟩,⟨⟨(R u71 Z322 71),(R Z4997 u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1723,Z5681,Z1723,Z1723⟩,⟨(R u52 Z2667 52),(R Z6922 u28 28),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3708⟩,⟨⟨(R Z677 u10 10),(R (R (R Z5113 u20 20) u84 84) u93 93),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1925,Z5829,Z1925,Z1925⟩,⟨(R (R Z2876 u87 87) u127 127),Z7387,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,(R (R Z4068 u78 78) u93 93)⟩,⟨⟨Z1079,Z5243,Z1079,Z1079⟩,⟨Z2197,Z6244,Z2197,Z2197⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7699 u31 31),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R Z4328 u102 102)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R Z4664 u48 48),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1427,(R Z5562 u93 93),Z1427,Z1427⟩,⟨Z2491,Z6660,Z2491,Z2491⟩,Z3519⟩,⟨⟨(R u7 Z343 7),(R Z5026 u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1779,(R (R Z5708 u102 102) u106 106),Z1779,Z1779⟩,⟨(R Z2740 u61 61),(R Z6998 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3778⟩,⟨⟨Z772,(R (R Z5132 u20 20) u84 84),Z772,Z772⟩,⟨(R u7 Z1990 7),Z5886,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2924,(R Z7476 u80 80),Z2924,Z2924⟩,(R (R Z4138 u20 20) u84 84)⟩,⟨⟨(R Z1126 u94 94),(R Z5268 u106 106),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2242,(R (R Z6324 u80 80) u99 99),Z2242,Z2242⟩,⟨(R u63 (R (R Z3237 u31 31) u61 61) 63),(R (R Z7740 u28 28) u31 31),(R u63 (R (R Z3237 u31 31) u61 61) 63),(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩,(R (R Z4380 u93 93) u102 102)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R (R Z4914 u20 20) u48 48) u78 78) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u62 Z1516 62),(R Z5608 u106 106),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u121 Z2544 121),Z6814,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3589⟩,⟨⟨(R u76 Z529 76),(R (R Z5060 u20 20) u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u52 Z1830 52),(R Z5743 u102 102),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u62 Z2780 62),(R Z7251 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3837⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5153 u20 20) u84 84) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2052 u48 48),Z6028,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2957 121),Z7582,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4164 u20 20) u48 48) u84 84)⟩,⟨⟨(R Z1205 u20 20),(R Z5419 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2289 u106 106),Z6408,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3333,(R Z7767 u28 28),Z3333,Z3333⟩,Z4448⟩⟩,⟨⟨⟨Z269,(R (R Z4967 u78 78) u93 93),Z269,Z269⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5657 u102 102),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6855 u31 31),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3647⟩,⟨⟨Z609,(R (R (R Z5095 u20 20) u48 48) u84 84),Z609,Z609⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z5786 u106 106),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u63 Z2827 63),(R Z7333 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3877⟩,⟨⟨Z958,(R (R (R Z5174 u20 20) u48 48) u84 84),Z958,Z958⟩,⟨Z2083,(R Z6176 u80 80),Z2083,Z2083⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7615 u99 99),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,Z4208⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),(R Z5474 u48 48),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2345,Z6476,Z2345,Z2345⟩,⟨Z3384,(R Z7827 u99 99),Z3384,Z3384⟩,(R (R Z4516 u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4608,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1386,(R (R Z5538 u93 93) u102 102),Z1386,Z1386⟩,⟨Z2432,(R (R Z6576 u31 31) u99 99),Z2432,Z2432⟩,Z3471⟩,⟨⟨(R u71 Z329 71),(R (R Z5007 u78 78) u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1732,(R Z5688 u48 48),Z1732,Z1732⟩,⟨(R u52 Z2672 52),Z6953,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3722⟩,⟨⟨(R u7 Z714 7),(R (R Z5118 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1933,(R Z5840 u48 48),Z1933,Z1933⟩,⟨(R u52 Z2884 52),(R Z7428 u80 80),(R u52 Z2884 52),(R u52 Z2884 52)⟩,(R (R Z4084 u78 78) u106 106)⟩,⟨⟨Z1088,Z5249,Z1088,Z1088⟩,⟨Z2207,(R Z6260 u31 31),Z2207,Z2207⟩,⟨(R u126 Z3195 126),(R Z7713 u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4340⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4684,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5581 u93 93),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R Z2503 u80 80),Z6708,(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3525⟩,⟨⟨(R u71 Z364 71),(R (R Z5037 u48 48) u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1791,(R (R Z5712 u102 102) u106 106),Z1791,Z1791⟩,⟨Z2749,(R Z7178 u28 28),Z2749,Z2749⟩,Z3801⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R Z5136 u20 20) u84 84),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u7 Z1996 7),(R Z5972 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2928,Z7495,Z2928,Z2928⟩,(R (R Z4144 u20 20) u84 84)⟩,⟨⟨(R u7 Z1135 7),(R Z5275 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2256,(R Z6340 u80 80),Z2256,Z2256⟩,⟨(R u126 Z3304 126),(R Z7745 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩,(R (R Z4396 u48 48) u93 93)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R (R (R Z4919 u20 20) u78 78) u84 84),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5613 u106 106),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u121 Z2551 121),(R (R Z6839 u28 28) u31 31),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3595⟩,⟨⟨(R u76 (R u74 Z575 74) 76),(R (R Z5064 u20 20) u84 84),(R u76 (R u74 Z575 74) 76),(R u76 (R u74 Z575 74) 76)⟩,⟨(R u52 Z1834 52),(R Z5750 u102 102),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u62 Z2787 62),(R Z7262 u31 31),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3858⟩,⟨⟨(R Z887 u20 20),(R (R Z5159 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2062,Z6052,Z2062,Z2062⟩,⟨(R u121 Z2961 121),(R Z7591 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4172 u20 20) u84 84)⟩,⟨⟨Z1223,(R Z5444 u106 106),Z1223,Z1223⟩,⟨Z2310,(R Z6424 u99 99),Z2310,Z2310⟩,⟨Z3351,(R (R Z7778 u31 31) u99 99),Z3351,Z3351⟩,(R Z4471 u102 102)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u102 102),(R (R Z4977 u78 78) u93 93),(R (R Z296 u66 66) u102 102),(R (R Z296 u66 66) u102 102)⟩,⟨(R u1 Z1666 1),(R Z5663 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 Z2620 52),(R Z6863 u99 99),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3663⟩,⟨⟨Z620,(R (R Z5099 u20 20) u84 84),Z620,Z620⟩,⟨Z1879,(R Z5798 u48 48),Z1879,Z1879⟩,⟨(R u63 Z2836 63),Z7349,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3881⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R Z5179 u20 20) u84 84),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u121 Z2121 121),Z6192,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3048 121),Z7627,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4220⟩,⟨⟨(R u90 (R u74 Z1322 74) 90),Z5482,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u62 Z2354 62),(R Z6497 u31 31),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3390,(R Z4530 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4630,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1390,(R (R Z5545 u93 93) u106 106),Z1390,Z1390⟩,⟨(R Z2450 u127 127),(R Z6592 u31 31),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3491⟩,⟨⟨(R u7 Z335 7),(R (R Z5013 u78 78) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1760 u66 66) u102 102) u106 106),Z5693,(R (R (R Z1760 u66 66) u102 102) u106 106),(R (R (R Z1760 u66 66) u102 102) u106 106)⟩,⟨(R u52 Z2680 52),Z6976,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3735⟩,⟨⟨(R u71 Z742 71),(R (R Z5122 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1940,Z5853,Z1940,Z1940⟩,⟨(R u52 Z2897 52),(R (R (R Z7446 u28 28) u80 80) u99 99),(R u52 Z2897 52),(R u52 Z2897 52)⟩,(R Z4108 u78 78)⟩,⟨⟨Z1102,Z5256,Z1102,Z1102⟩,⟨Z2228,Z6284,Z2228,Z2228⟩,⟨(R u126 Z3202 126),Z7723,(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4348⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4904 u20 20) u78 78) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5589,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2507,Z6760,Z2507,Z2507⟩,Z3546⟩,⟨⟨(R u1 Z398 1),(R Z5044 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u52 Z1821 52),(R Z5717 u102 102),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2766,Z7232,Z2766,Z2766⟩,Z3823⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5142 u20 20) u84 84) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2013 71),Z5988,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2935 57),(R Z7525 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R (R Z4152 u20 20) u84 84) u106 106)⟩,⟨⟨(R u7 Z1148 7),(R Z5294 u48 48),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u76 Z2275 76),Z6360,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3318,(R (R Z7751 u28 28) u99 99),Z3318,Z3318⟩,(R Z4408 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4926 u78 78) u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1606,(R Z5634 u48 48),Z1606,Z1606⟩,⟨(R u52 Z2572 52),(R Z6843 u28 28),(R u52 Z2572 52),(R u52 Z2572 52)⟩,Z3615⟩,⟨⟨(R u76 (R u74 Z587 74) 76),(R (R Z5068 u20 20) u84 84),(R u76 (R u74 Z587 74) 76),(R u76 (R u74 Z587 74) 76)⟩,⟨(R u52 Z1838 52),(R Z5759 u106 106),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u126 Z2800 126),(R Z7275 u99 99),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3863⟩,⟨⟨(R u90 Z908 90),(R (R (R Z5165 u20 20) u48 48) u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2075,(R Z6065 u31 31),Z2075,Z2075⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7596 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4180 u20 20) u84 84)⟩,⟨⟨(R (R Z1230 u84 84) u87 87),Z5448,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨(R Z2320 u61 61),Z6440,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3357,(R Z7791 u31 31),Z3357,Z3357⟩,Z4482⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z4985 u78 78),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u65 Z1692 65),(R Z5668 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2652,Z6869,Z2652,Z2652⟩,Z3675⟩,⟨⟨(R (R Z651 u73 73) u93 93),(R (R (R (R Z5105 u20 20) u84 84) u93 93) u106 106),(R (R Z651 u73 73) u93 93),(R (R Z651 u73 73) u93 93)⟩,⟨Z1909,Z5805,Z1909,Z1909⟩,⟨Z2848,(R Z7356 u28 28),Z2848,Z2848⟩,Z3886⟩,⟨⟨Z1046,(R (R Z5184 u20 20) u84 84),Z1046,Z1046⟩,⟨Z2157,(R Z6208 u99 99),Z2157,Z2157⟩,⟨(R Z3069 u127 127),(R Z7644 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R Z4228 u48 48)⟩,⟨⟨Z1355,Z5506,Z1355,Z1355⟩,⟨(R u62 Z2367 62),Z6516,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3428,(R Z4554 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4644,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z1421 90),(R Z5555 u93 93),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2481,(R Z6636 u99 99),Z2481,Z2481⟩,Z3503⟩,⟨⟨(R u7 Z339 7),(R (R Z5018 u78 78) u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1764 u66 66) u102 102) u106 106),Z5700,(R (R (R Z1764 u66 66) u102 102) u106 106),(R (R (R Z1764 u66 66) u102 102) u106 106)⟩,⟨Z2719,(R Z6993 u28 28),Z2719,Z2719⟩,Z3754⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5128 u20 20) u84 84) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1981 7),Z5863,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2912,(R (R Z7468 u80 80) u99 99),Z2912,Z2912⟩,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨Z1114,(R Z5262 u102 102),Z1114,Z1114⟩,⟨Z2238,(R Z6304 u80 80),Z2238,Z2238⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z7734 u28 28) u31 31) u99 99),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,Z4360⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4909 u20 20) u78 78) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u62 Z1504 62),Z5593,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u121 Z2535 121),Z6802,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3572⟩,⟨⟨(R Z518 u12 12),(R Z5052 u78 78),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1825,(R (R Z5736 u48 48) u102 102),Z1825,Z1825⟩,⟨Z2771,Z7244,Z2771,Z2771⟩,Z3827⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5149 u20 20) u84 84) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2030,Z6008,Z2030,Z2030⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7548 u99 99),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R (R Z4160 u20 20) u84 84)⟩,⟨⟨Z1196,Z5301,Z1196,Z1196⟩,⟨Z2285,Z6380,Z2285,Z2285⟩,⟨Z3322,(R Z7759 u28 28),Z3322,Z3322⟩,(R Z4432 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4933 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1637,(R (R Z5653 u102 102) u106 106),Z1637,Z1637⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6848 u31 31),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3633⟩,⟨⟨Z599,(R (R (R Z5091 u20 20) u84 84) u102 102),Z599,Z599⟩,⟨Z1862,(R (R Z5772 u48 48) u106 106),Z1862,Z1862⟩,⟨(R u126 Z2813 126),(R Z7301 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3873⟩,⟨⟨(R Z940 u20 20),(R (R Z5169 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2079 u102 102),Z6084,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7609,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R (R Z4184 u20 20) u84 84)⟩,⟨⟨Z1235,(R Z5462 u102 102),Z1235,Z1235⟩,⟨Z2334,Z6464,Z2334,Z2334⟩,⟨Z3375,Z7808,Z3375,Z3375⟩,Z4494⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4993 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u65 Z1704 65),Z5674,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2662 u99 99) u116 116),Z6906,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3691⟩,⟨⟨Z661,(R (R (R Z5109 u20 20) u84 84) u93 93),Z661,Z661⟩,⟨(R Z1920 u102 102),(R Z5820 u48 48),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2863,(R Z7364 u31 31),Z2863,Z2863⟩,(R (R (R Z4051 u20 20) u78 78) u84 84)⟩,⟨⟨(R Z1074 u93 93),(R (R Z5190 u20 20) u84 84),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2189,Z6224,Z2189,Z2189⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7655 u31 31),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩,Z4239⟩,⟨⟨(R Z1365 u28 28),(R (R Z5521 u93 93) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2401,(R (R Z6536 u28 28) u31 31),Z2401,Z2401⟩,Z3445,(R Z4572 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4590,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1379,(R Z5528 u93 93),Z1379,Z1379⟩,⟨Z2428,(R Z6565 u28 28),Z2428,Z2428⟩,Z3458⟩,⟨⟨(R u71 Z324 71),(R Z5000 u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1724,Z5683,Z1724,Z1724⟩,⟨(R u52 Z2668 52),Z6926,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3710⟩,⟨⟨Z705,(R (R Z5115 u20 20) u84 84),Z705,Z705⟩,⟨Z1927,Z5832,Z1927,Z1927⟩,⟨(R (R Z2877 u87 87) u127 127),(R Z7405 u80 80),(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩,(R Z4072 u78 78)⟩,⟨⟨Z1080,Z5245,Z1080,Z1080⟩,⟨Z2198,Z6248,Z2198,Z2198⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7704 u31 31),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4332 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4668 u48 48),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u76 Z1430 76),(R Z5574 u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2497,Z6664,Z2497,Z2497⟩,Z3521⟩,⟨⟨(R u7 Z344 7),(R Z5027 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1787,(R (R Z5709 u102 102) u106 106),Z1787,Z1787⟩,⟨(R Z2741 u61 61),(R Z7000 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3780⟩,⟨⟨(R Z779 u12 12),(R (R Z5133 u20 20) u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u7 Z1992 7),(R Z5918 u31 31),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2925 u116 116),(R Z7478 u80 80),(R Z2925 u116 116),(R Z2925 u116 116)⟩,(R (R Z4139 u20 20) u84 84)⟩,⟨⟨(R Z1127 u94 94),(R (R Z5270 u48 48) u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2244,(R Z6325 u80 80),Z2244,Z2244⟩,⟨(R u126 Z3301 126),(R (R Z7741 u28 28) u99 99),(R u126 Z3301 126),(R u126 Z3301 126)⟩,(R (R Z4384 u93 93) u106 106)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R (R Z4915 u20 20) u78 78) u84 84),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u62 Z1520 62),(R Z5609 u106 106),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u121 Z2547 121),Z6823,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3591⟩,⟨⟨Z538,(R (R Z5061 u20 20) u84 84),Z538,Z538⟩,⟨Z1831,(R Z5744 u102 102),Z1831,Z1831⟩,⟨(R u62 Z2781 62),(R (R Z7258 u31 31) u99 99),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3840⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5154 u20 20) u84 84) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2053,Z6036,Z2053,Z2053⟩,⟨(R u121 Z2958 121),(R (R Z7588 u28 28) u31 31),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4167 u20 20) u84 84)⟩,⟨⟨(R Z1207 u20 20),(R Z5425 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2295,(R Z6409 u28 28),Z2295,Z2295⟩,⟨Z3337,(R Z7772 u31 31),Z3337,Z3337⟩,Z4460⟩⟩,⟨⟨⟨Z270,(R (R Z4971 u78 78) u93 93),Z270,Z270⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5659 u102 102),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2613,(R Z6856 u99 99),Z2613,Z2613⟩,Z3649⟩,⟨⟨Z612,(R (R Z5096 u20 20) u84 84),Z612,Z612⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z5789 u48 48),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u63 Z2830 63),(R Z7334 u31 31),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3878⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R (R Z5175 u20 20) u48 48) u84 84),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u57 Z2086 57),Z6180,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7618,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4212 u102 102)⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),Z5475,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2346,Z6484,Z2346,Z2346⟩,⟨Z3385,Z7843,Z3385,Z3385⟩,(R Z4518 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4614,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1387,(R (R Z5539 u93 93) u102 102),Z1387,Z1387⟩,⟨Z2434,(R Z6580 u31 31),Z2434,Z2434⟩,Z3472⟩,⟨⟨(R u71 Z331 71),(R (R Z5009 u78 78) u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1734,(R Z5689 u48 48),Z1734,Z1734⟩,⟨(R u52 Z2674 52),(R Z6961 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3727⟩,⟨⟨(R u7 Z716 7),(R (R Z5119 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1934,(R Z5844 u48 48),Z1934,Z1934⟩,⟨(R u52 Z2885 52),(R Z7438 u80 80),(R u52 Z2885 52),(R u52 Z2885 52)⟩,(R Z4092 u78 78)⟩,⟨⟨Z1098,(R Z5251 u48 48),Z1098,Z1098⟩,⟨Z2209,(R Z6268 u99 99),Z2209,Z2209⟩,⟨(R u126 Z3197 126),(R Z7714 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4343 u48 48)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4696,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1455,(R Z5584 u93 93),Z1455,Z1455⟩,⟨(R Z2504 u80 80),Z6725,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3528⟩,⟨⟨(R u71 Z366 71),(R (R Z5039 u48 48) u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1818,(R (R Z5713 u102 102) u106 106),Z1818,Z1818⟩,⟨Z2757,Z7182,Z2757,Z2757⟩,Z3803⟩,⟨⟨Z811,(R (R (R (R Z5138 u20 20) u84 84) u102 102) u106 106),Z811,Z811⟩,⟨(R u7 Z1997 7),Z5976,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2929 u116 116),(R Z7502 u28 28),(R Z2929 u116 116),(R Z2929 u116 116)⟩,(R (R (R Z4148 u20 20) u84 84) u102 102)⟩,⟨⟨(R u7 Z1139 7),Z5283,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z6348 u80 80),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨(R u126 Z3305 126),(R (R Z7748 u28 28) u99 99),(R u126 Z3305 126),(R u126 Z3305 126)⟩,(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4923 u78 78) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z5619,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2560,(R Z6840 u28 28),Z2560,Z2560⟩,Z3596⟩,⟨⟨(R u76 (R u74 Z576 74) 76),(R (R Z5065 u20 20) u84 84),(R u76 (R u74 Z576 74) 76),(R u76 (R u74 Z576 74) 76)⟩,⟨(R u52 Z1835 52),(R (R Z5754 u48 48) u106 106),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u62 Z2789 62),(R Z7272 u99 99),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3859⟩,⟨⟨(R u90 Z895 90),(R (R Z5160 u20 20) u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z2064,Z6056,Z2064,Z2064⟩,⟨(R u121 Z2962 121),(R Z7592 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4176 u20 20) u84 84)⟩,⟨⟨Z1224,Z5445,Z1224,Z1224⟩,⟨Z2313,Z6428,Z2313,Z2313⟩,⟨Z3352,(R (R Z7779 u31 31) u99 99),Z3352,Z3352⟩,(R Z4472 u102 102)⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u78 78) u102 102),(R Z4979 u78 78),(R (R (R Z298 u66 66) u78 78) u102 102),(R (R (R Z298 u66 66) u78 78) u102 102)⟩,⟨(R u1 Z1672 1),(R Z5664 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2623 52),(R Z6864 u99 99),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3665⟩,⟨⟨Z621,(R (R Z5100 u20 20) u84 84),Z621,Z621⟩,⟨Z1893,(R Z5799 u48 48),Z1893,Z1893⟩,⟨Z2837,(R (R Z7353 u28 28) u31 31),Z2837,Z2837⟩,Z3882⟩,⟨⟨Z1023,(R (R Z5180 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u121 Z2123 121),(R Z6196 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3058 121),(R Z7633 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4223⟩,⟨⟨(R u90 (R u74 Z1328 74) 90),(R Z5489 u48 48),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R u62 Z2356 62),(R Z6500 u31 31),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3422,(R Z4532 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4632,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1391,(R (R Z5549 u93 93) u106 106),Z1391,Z1391⟩,⟨(R Z2451 u127 127),(R Z6600 u31 31),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3498⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5014 u48 48) u78 78) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1761 u66 66) u102 102),Z5694,(R (R Z1761 u66 66) u102 102),(R (R Z1761 u66 66) u102 102)⟩,⟨(R u52 Z2683 52),(R Z6983 u31 31),(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3738⟩,⟨⟨(R u71 Z745 71),(R (R Z5124 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1949,Z5857,Z1949,Z1949⟩,⟨(R Z2902 u64 64),(R (R Z7447 u28 28) u80 80),(R Z2902 u64 64),(R Z2902 u64 64)⟩,(R Z4112 u78 78)⟩,⟨⟨Z1103,(R (R Z5258 u102 102) u106 106),Z1103,Z1103⟩,⟨Z2234,Z6292,Z2234,Z2234⟩,⟨(R u126 Z3207 126),Z7727,(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4352⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4906 u20 20) u78 78) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1471 u31 31) u61 61),Z5590,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u57 Z2509 57),Z6773,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3547⟩,⟨⟨Z493,(R Z5045 u78 78),Z493,Z493⟩,⟨Z1822,(R Z5723 u102 102),Z1822,Z1822⟩,⟨Z2767,Z7240,Z2767,Z2767⟩,Z3824⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5143 u20 20) u84 84) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2018 71),(R Z5992 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2939 57),(R Z7533 u31 31),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4154 u20 20) u84 84)⟩,⟨⟨Z1182,(R Z5296 u48 48),Z1182,Z1182⟩,⟨Z2276,(R Z6364 u28 28),Z2276,Z2276⟩,⟨Z3319,(R (R Z7753 u28 28) u99 99),Z3319,Z3319⟩,(R Z4411 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4927 u78 78) u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1627 u28 28) u31 31),(R Z5636 u48 48),(R (R Z1627 u28 28) u31 31),(R (R Z1627 u28 28) u31 31)⟩,⟨(R u52 Z2576 52),(R Z6844 u28 28),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3616⟩,⟨⟨(R u76 (R u74 Z588 74) 76),(R (R Z5070 u20 20) u84 84),(R u76 (R u74 Z588 74) 76),(R u76 (R u74 Z588 74) 76)⟩,⟨Z1855,(R Z5766 u106 106),Z1855,Z1855⟩,⟨(R u126 Z2803 126),Z7280,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3864⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R (R Z5166 u20 20) u84 84),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨Z2076,(R Z6068 u31 31),Z2076,Z2076⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7598 u31 31) u99 99),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4181 u20 20) u84 84)⟩,⟨⟨(R (R Z1231 u84 84) u87 87),Z5449,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2323,Z6452,Z2323,Z2323⟩,⟨Z3359,(R Z7798 u99 99),Z3359,Z3359⟩,Z4484⟩⟩,⟨⟨⟨(R u7 Z310 7),(R Z4989 u78 78),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u65 Z1694 65),(R Z5669 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2657,Z6873,Z2657,Z2657⟩,Z3677⟩,⟨⟨Z654,(R (R (R Z5106 u20 20) u84 84) u93 93),Z654,Z654⟩,⟨Z1914,Z5812,Z1914,Z1914⟩,⟨Z2852,(R Z7357 u28 28),Z2852,Z2852⟩,Z3939⟩,⟨⟨Z1047,(R (R Z5185 u20 20) u84 84),Z1047,Z1047⟩,⟨(R Z2159 u10 10),Z6212,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3071,(R Z7646 u28 28),Z3071,Z3071⟩,Z4231⟩,⟨⟨Z1361,(R Z5509 u93 93),Z1361,Z1361⟩,⟨(R u62 Z2368 62),Z6520,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3430,(R Z4558 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4652 u48 48),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5557 u93 93),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2482,(R Z6644 u99 99),Z2482,Z2482⟩,Z3505⟩,⟨⟨(R u7 Z340 7),(R (R Z5019 u78 78) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1771,Z5702,Z1771,Z1771⟩,⟨Z2723,(R (R Z6994 u28 28) u99 99),Z2723,Z2723⟩,Z3756⟩,⟨⟨(R u71 Z751 71),(R (R Z5129 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1984 7),Z5864,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2913,(R (R Z7470 u80 80) u99 99),Z2913,Z2913⟩,(R (R Z4130 u20 20) u84 84)⟩,⟨⟨Z1115,(R Z5264 u102 102),Z1115,Z1115⟩,⟨(R Z2239 u99 99),(R Z6308 u80 80),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z7735 u28 28) u31 31),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,Z4364⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z4910 u20 20) u78 78) u84 84) u102 102),Z141,Z141⟩,⟨(R u62 Z1509 62),Z5596,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u121 Z2538 121),(R Z6808 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3574⟩,⟨⟨Z519,(R Z5054 u78 78),Z519,Z519⟩,⟨(R u52 Z1826 52),(R Z5739 u102 102),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2772,Z7245,Z2772,Z2772⟩,Z3830⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z5150 u20 20) u48 48) u84 84) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2036,Z6012,Z2036,Z2036⟩,⟨(R u121 Z2954 121),(R Z7568 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4161 u20 20) u48 48) u84 84)⟩,⟨⟨Z1197,Z5307,Z1197,Z1197⟩,⟨(R u76 Z2286 76),Z6392,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3325,(R Z7762 u28 28),Z3325,Z3325⟩,Z4436⟩⟩,⟨⟨⟨Z247,(R Z4935 u78 78),Z247,Z247⟩,⟨Z1650,(R Z5654 u102 102),Z1650,Z1650⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6850 u31 31),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3642⟩,⟨⟨Z603,(R (R (R Z5092 u20 20) u84 84) u106 106),Z603,Z603⟩,⟨(R (R Z1865 u99 99) u116 116),(R Z5776 u106 106),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u126 Z2816 126),Z7314,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3874⟩,⟨⟨(R Z941 u20 20),(R (R Z5170 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2080 u102 102),Z6092,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u57 Z3021 57),(R Z7612 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4195⟩,⟨⟨(R u57 Z1248 57),(R (R Z5466 u48 48) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2336,(R Z6468 u99 99),Z2336,Z2336⟩,⟨Z3376,Z7812,Z3376,Z3376⟩,Z4500⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z4994 u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1706 u99 99),Z5676,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2663 u99 99) u116 116),Z6911,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3692⟩,⟨⟨Z666,(R (R (R Z5110 u20 20) u84 84) u93 93),Z666,Z666⟩,⟨(R Z1921 u102 102),(R Z5821 u48 48),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R (R Z2873 u87 87) u127 127),(R Z7369 u31 31),(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,(R (R (R Z4052 u20 20) u78 78) u84 84)⟩,⟨⟨(R (R Z1075 u87 87) u93 93),(R Z5222 u93 93),(R (R Z1075 u87 87) u93 93),(R (R Z1075 u87 87) u93 93)⟩,⟨Z2191,Z6232,Z2191,Z2191⟩,⟨(R Z3120 u122 122),(R Z7659 u31 31),(R Z3120 u122 122),(R Z3120 u122 122)⟩,Z4240⟩,⟨⟨Z1369,(R (R Z5522 u93 93) u106 106),Z1369,Z1369⟩,⟨(R u63 Z2413 63),(R (R Z6544 u28 28) u99 99),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3446,(R Z4576 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4594 u48 48),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1384,(R Z5530 u93 93),Z1384,Z1384⟩,⟨Z2429,(R Z6568 u28 28),Z2429,Z2429⟩,Z3469⟩,⟨⟨(R u71 Z326 71),(R (R Z5004 u78 78) u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1726,Z5685,Z1726,Z1726⟩,⟨(R u52 Z2669 52),(R (R Z6936 u28 28) u80 80),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3712⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5116 u20 20) u84 84) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1928,Z5835,Z1928,Z1928⟩,⟨Z2878,(R (R Z7413 u28 28) u80 80),Z2878,Z2878⟩,(R Z4076 u78 78)⟩,⟨⟨Z1082,(R Z5247 u102 102),Z1082,Z1082⟩,⟨Z2202,Z6252,Z2202,Z2202⟩,⟨(R u62 Z3192 62),Z7708,(R u62 Z3192 62),(R u62 Z3192 62)⟩,Z4334⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4679,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5577 u93 93),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2501,Z6672,Z2501,Z2501⟩,Z3522⟩,⟨⟨(R u71 Z361 71),(R Z5033 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1788,(R (R (R Z5710 u48 48) u102 102) u106 106),Z1788,Z1788⟩,⟨(R Z2743 u61 61),(R Z7016 u99 99),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3782⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R (R Z5134 u20 20) u84 84),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u7 Z1993 7),Z5956,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2926 u116 116),(R Z7479 u80 80),(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R (R Z4140 u20 20) u84 84)⟩,⟨⟨(R Z1128 u94 94),(R Z5271 u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2245,(R Z6328 u80 80),Z2245,Z2245⟩,⟨(R u126 Z3302 126),(R Z7743 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R Z4388 u93 93)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R (R Z4916 u20 20) u78 78) u84 84),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1585,(R (R Z5610 u48 48) u106 106),Z1585,Z1585⟩,⟨(R u121 Z2548 121),Z6833,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3593⟩,⟨⟨(R Z545 u73 73),(R (R (R Z5062 u20 20) u84 84) u102 102),(R Z545 u73 73),(R Z545 u73 73)⟩,⟨(R u52 Z1832 52),(R Z5747 u102 102),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u62 Z2783 62),(R Z7259 u31 31),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3841⟩,⟨⟨Z864,(R (R (R Z5155 u20 20) u84 84) u106 106),Z864,Z864⟩,⟨(R Z2055 u48 48),(R Z6044 u80 80),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2959 121),(R Z7589 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4168 u20 20) u84 84)⟩,⟨⟨(R Z1208 u20 20),Z5441,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2304,(R Z6412 u28 28),Z2304,Z2304⟩,⟨Z3339,(R (R Z7776 u31 31) u99 99),Z3339,Z3339⟩,(R Z4469 u102 102)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u78 78),(R (R Z4973 u78 78) u93 93),(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,⟨Z1659,(R Z5660 u102 102),Z1659,Z1659⟩,⟨(R u52 Z2616 52),Z6858,(R u52 Z2616 52),(R u52 Z2616 52)⟩,Z3651⟩,⟨⟨Z615,(R (R Z5097 u20 20) u84 84),Z615,Z615⟩,⟨Z1871,Z5792,Z1871,Z1871⟩,⟨Z2831,Z7337,Z2831,Z2831⟩,Z3879⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R (R Z5176 u20 20) u48 48) u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u57 Z2089 57),Z6184,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),Z7622,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4215 u106 106)⟩,⟨⟨(R u121 Z1276 121),Z5478,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2347,Z6492,Z2347,Z2347⟩,⟨Z3386,Z7845,Z3386,Z3386⟩,(R Z4524 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4624 u48 48),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1388,(R (R Z5540 u93 93) u102 102),Z1388,Z1388⟩,⟨(R Z2448 u127 127),(R Z6584 u31 31),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3488⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z5010 u78 78) u102 102),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1735,(R Z5690 u48 48),Z1735,Z1735⟩,⟨(R u52 Z2677 52),Z6965,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3729⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5120 u20 20) u48 48) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1937,(R Z5847 u48 48),Z1937,Z1937⟩,⟨Z2888,(R (R (R Z7444 u28 28) u31 31) u80 80),Z2888,Z2888⟩,(R (R Z4096 u48 48) u78 78)⟩,⟨⟨Z1100,Z5252,Z1100,Z1100⟩,⟨Z2210,Z6272,Z2210,Z2210⟩,⟨(R u126 Z3198 126),Z7718,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4344 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4712,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1464,(R Z5587 u102 102),Z1464,Z1464⟩,⟨(R Z2505 u80 80),(R Z6757 u99 99),(R Z2505 u80 80),(R Z2505 u80 80)⟩,Z3531⟩,⟨⟨(R u71 Z367 71),(R (R Z5040 u48 48) u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1819,(R (R Z5714 u102 102) u106 106),Z1819,Z1819⟩,⟨Z2761,(R Z7196 u80 80),Z2761,Z2761⟩,Z3806⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5140 u20 20) u84 84) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2007 71),Z5980,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2930 u116 116),Z7506,(R Z2930 u116 116),(R Z2930 u116 116)⟩,(R (R (R Z4150 u20 20) u84 84) u106 106)⟩,⟨⟨(R u7 Z1141 7),(R Z5285 u48 48),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2273,Z6352,Z2273,Z2273⟩,⟨(R u126 Z3306 126),(R (R Z7749 u28 28) u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4400 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4924 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5628,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u52 Z2561 52),(R (R Z6841 u28 28) u99 99),(R u52 Z2561 52),(R u52 Z2561 52)⟩,Z3613⟩,⟨⟨(R u76 Z580 76),(R (R (R Z5066 u20 20) u48 48) u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1836,(R Z5755 u106 106),Z1836,Z1836⟩,⟨(R u62 Z2790 62),(R Z7273 u99 99),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3860⟩,⟨⟨Z897,(R (R Z5162 u20 20) u84 84),Z897,Z897⟩,⟨Z2073,Z6060,Z2073,Z2073⟩,⟨(R u121 Z2963 121),(R Z7593 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4177 u20 20) u84 84)⟩,⟨⟨Z1228,Z5446,Z1228,Z1228⟩,⟨(R Z2316 u61 61),Z6432,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3353,(R (R Z7781 u31 31) u99 99),Z3353,Z3353⟩,(R Z4474 u106 106)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4983 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u1 Z1677 1),(R (R Z5665 u48 48) u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2630,(R Z6865 u99 99),Z2630,Z2630⟩,Z3668⟩,⟨⟨(R (R (R Z646 u73 73) u78 78) u93 93),(R (R (R Z5102 u20 20) u84 84) u93 93),(R (R (R Z646 u73 73) u78 78) u93 93),(R (R (R Z646 u73 73) u78 78) u93 93)⟩,⟨Z1895,(R Z5800 u48 48),Z1895,Z1895⟩,⟨(R u63 Z2839 63),(R Z7354 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3883⟩,⟨⟨Z1032,(R (R Z5181 u20 20) u84 84),Z1032,Z1032⟩,⟨(R u121 Z2126 121),(R Z6200 u31 31),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3059 121),(R Z7634 u31 31),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4224⟩,⟨⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5492 u48 48),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u62 Z2358 62),(R Z6508 u99 99),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3425,(R Z4540 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4636,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1392,(R Z5551 u93 93),Z1392,Z1392⟩,⟨(R Z2452 u127 127),Z6612,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3500⟩,⟨⟨(R u7 Z337 7),(R (R Z5015 u78 78) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1762 u66 66) u106 106),Z5696,(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6986,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,Z3739⟩,⟨⟨(R u71 Z746 71),(R (R Z5125 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1950,Z5858,Z1950,Z1950⟩,⟨Z2907,(R (R Z7450 u28 28) u80 80),Z2907,Z2907⟩,(R Z4113 u78 78)⟩,⟨⟨Z1105,(R Z5260 u102 102),Z1105,Z1105⟩,⟨(R Z2236 u99 99),(R Z6296 u80 80),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7729,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,Z4356⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R Z4907 u20 20) u78 78) u84 84) u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1472 u61 61),(R Z5591 u48 48),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u57 Z2512 57),(R Z6787 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3548⟩,⟨⟨(R Z514 u12 12),(R Z5047 u78 78),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1823,(R Z5730 u102 102),Z1823,Z1823⟩,⟨Z2769,(R Z7241 u99 99),Z2769,Z2769⟩,Z3825⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5145 u20 20) u84 84) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2019 71),(R Z5996 u31 31),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2941 57),(R Z7546 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4155 u20 20) u84 84)⟩,⟨⟨Z1184,Z5299,Z1184,Z1184⟩,⟨(R u76 Z2277 76),(R Z6368 u31 31),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3320,(R Z7754 u28 28),Z3320,Z3320⟩,(R Z4412 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4929 u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5640,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2585,(R Z6845 u28 28),Z2585,Z2585⟩,Z3619⟩,⟨⟨(R u76 Z592 76),(R (R Z5071 u20 20) u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1857,(R (R Z5770 u48 48) u106 106),Z1857,Z1857⟩,⟨(R u126 Z2807 126),Z7283,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3866⟩,⟨⟨Z917,(R (R Z5167 u20 20) u84 84),Z917,Z917⟩,⟨(R Z2077 u102 102),(R Z6076 u99 99),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7599 u31 31),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4182 u20 20) u84 84)⟩,⟨⟨(R Z1232 u87 87),Z5450,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2330,(R Z6456 u28 28),Z2330,Z2330⟩,⟨Z3372,(R Z7799 u99 99),Z3372,Z3372⟩,(R Z4488 u48 48)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4991 u78 78) u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u65 Z1695 65),(R Z5670 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2660 u99 99) u116 116),Z6874,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3689⟩,⟨⟨Z656,(R (R (R Z5107 u20 20) u84 84) u93 93),Z656,Z656⟩,⟨(R Z1918 u102 102),Z5814,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2854,(R Z7358 u28 28),Z2854,Z2854⟩,(R Z3947 u48 48)⟩,⟨⟨(R (R Z1070 u87 87) u93 93),(R (R Z5187 u20 20) u84 84),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R Z2161 u10 10),Z6216,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7647 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4232⟩,⟨⟨(R (R Z1363 u28 28) u31 31),(R Z5515 u93 93),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u126 Z2377 126),Z6524,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3441,(R (R Z4564 u48 48) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4656 u48 48),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z1424 90),(R (R Z5559 u48 48) u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2485,(R Z6652 u99 99),Z2485,Z2485⟩,Z3506⟩,⟨⟨(R u7 Z341 7),(R Z5021 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1773,Z5703,Z1773,Z1773⟩,⟨Z2726,(R Z6995 u28 28),Z2726,Z2726⟩,Z3757⟩,⟨⟨(R Z754 u80 80),(R (R Z5130 u20 20) u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u7 Z1986 7),Z5866,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2914,(R Z7474 u80 80),Z2914,Z2914⟩,(R (R (R Z4135 u20 20) u84 84) u93 93)⟩,⟨⟨(R Z1123 u94 94),(R Z5265 u102 102),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2240 u99 99),(R (R Z6312 u28 28) u80 80),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z7737 u28 28) u31 31),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,(R Z4372 u93 93)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R (R Z4911 u20 20) u78 78) u84 84) u106 106),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u62 Z1510 62),(R (R Z5598 u102 102) u106 106),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u121 Z2541 121),(R Z6811 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3575⟩,⟨⟨(R u76 Z525 76),(R (R Z5058 u20 20) u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1827,(R Z5740 u102 102),Z1827,Z1827⟩,⟨(R u62 Z2774 62),(R Z7249 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3833⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5151 u20 20) u84 84) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2042,Z6016,Z2042,Z2042⟩,⟨(R u121 Z2955 121),Z7572,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4162 u20 20) u48 48) u84 84)⟩,⟨⟨Z1198,Z5308,Z1198,Z1198⟩,⟨(R u76 Z2287 76),Z6400,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3326,(R Z7763 u28 28),Z3326,Z3326⟩,Z4440⟩⟩,⟨⟨⟨Z267,(R Z4954 u78 78),Z267,Z267⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5655 u102 102),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6851 u31 31),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3644⟩,⟨⟨Z605,(R (R Z5093 u20 20) u84 84),Z605,Z605⟩,⟨(R Z1866 u99 99),(R Z5777 u106 106),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2825,(R Z7322 u28 28),Z2825,Z2825⟩,Z3875⟩,⟨⟨(R Z942 u20 20),(R (R (R Z5172 u20 20) u48 48) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2081,Z6100,Z2081,Z2081⟩,⟨(R u57 Z3022 57),(R Z7613 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4196⟩,⟨⟨(R u57 Z1250 57),(R Z5467 u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2342,Z6469,Z2342,Z2342⟩,⟨Z3378,(R Z7818 u99 99),Z3378,Z3378⟩,Z4505⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z4995 u48 48) u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1712,Z5678,Z1712,Z1712⟩,⟨(R (R Z2664 u99 99) u116 116),Z6914,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3696⟩,⟨⟨Z667,(R (R (R Z5111 u20 20) u84 84) u93 93),Z667,Z667⟩,⟨(R Z1922 u102 102),Z5825,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2874 u87 87),Z7383,(R Z2874 u87 87),(R Z2874 u87 87)⟩,(R Z4056 u78 78)⟩,⟨⟨Z1076,(R (R Z5225 u93 93) u106 106),Z1076,Z1076⟩,⟨Z2194,(R Z6236 u80 80),Z2194,Z2194⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7667 u99 99),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩,Z4244⟩,⟨⟨Z1372,(R Z5523 u93 93),Z1372,Z1372⟩,⟨(R u63 Z2415 63),(R Z6548 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3447,(R Z4580 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4600,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1385,(R (R Z5537 u93 93) u102 102),Z1385,Z1385⟩,⟨Z2431,(R Z6572 u31 31),Z2431,Z2431⟩,Z3470⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5005 u48 48) u78 78) u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1729,(R Z5687 u48 48),Z1729,Z1729⟩,⟨(R u52 Z2671 52),(R Z6940 u80 80),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3713⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5117 u20 20) u84 84) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1931,(R Z5838 u48 48),Z1931,Z1931⟩,⟨(R u52 Z2879 52),(R Z7417 u80 80),(R u52 Z2879 52),(R u52 Z2879 52)⟩,(R (R Z4080 u78 78) u102 102)⟩,⟨⟨Z1084,(R Z5248 u106 106),Z1084,Z1084⟩,⟨Z2204,(R Z6256 u28 28),Z2204,Z2204⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7712 u99 99),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,Z4336⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4680,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z1433 90),(R Z5578 u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2502 u80 80),Z6680,(R Z2502 u80 80),(R Z2502 u80 80)⟩,Z3524⟩,⟨⟨(R u71 Z363 71),(R Z5034 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1790,(R (R Z5711 u102 102) u106 106),Z1790,Z1790⟩,⟨(R Z2744 u61 61),Z7024,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3800⟩,⟨⟨(R Z782 u48 48),(R (R Z5135 u20 20) u84 84),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u7 Z1995 7),Z5968,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2927 u116 116),(R Z7491 u28 28),(R Z2927 u116 116),(R Z2927 u116 116)⟩,(R (R Z4142 u20 20) u84 84)⟩,⟨⟨(R u7 Z1132 7),(R Z5273 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2250,(R Z6332 u80 80),Z2250,Z2250⟩,⟨(R u126 Z3303 126),(R Z7744 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R (R Z4918 u20 20) u78 78) u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5611 u106 106),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u121 Z2550 121),Z6835,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3594⟩,⟨⟨(R u76 (R u74 Z574 74) 76),(R (R (R Z5063 u20 20) u84 84) u106 106),(R u76 (R u74 Z574 74) 76),(R u76 (R u74 Z574 74) 76)⟩,⟨Z1833,(R Z5748 u102 102),Z1833,Z1833⟩,⟨(R u62 Z2786 62),(R Z7261 u31 31),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3854⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R (R Z5158 u20 20) u48 48) u84 84),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2061,Z6048,Z2061,Z2061⟩,⟨(R u121 Z2960 121),(R (R Z7590 u28 28) u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4171 u20 20) u84 84)⟩,⟨⟨Z1222,(R Z5443 u102 102),Z1222,Z1222⟩,⟨Z2308,(R Z6416 u31 31),Z2308,Z2308⟩,⟨Z3341,(R (R Z7777 u31 31) u99 99),Z3341,Z3341⟩,(R Z4470 u102 102)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u78 78) u102 102),(R (R Z4975 u78 78) u93 93),(R (R (R Z295 u66 66) u78 78) u102 102),(R (R (R Z295 u66 66) u78 78) u102 102)⟩,⟨(R u1 Z1663 1),(R Z5661 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 Z2619 52),Z6859,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3661⟩,⟨⟨Z618,(R (R Z5098 u20 20) u84 84),Z618,Z618⟩,⟨Z1876,(R Z5796 u48 48),Z1876,Z1876⟩,⟨(R u63 Z2834 63),Z7347,(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z3880⟩,⟨⟨(R Z967 u84 84),(R (R Z5178 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 Z2095 57),Z6188,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3047 121),Z7623,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4216 u106 106)⟩,⟨⟨(R u90 Z1316 90),Z5479,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2348,(R Z6496 u28 28),Z2348,Z2348⟩,Z3388,(R (R Z4528 u48 48) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4628,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1389,(R (R (R Z5544 u48 48) u93 93) u106 106),Z1389,Z1389⟩,⟨Z2449,(R Z6588 u31 31),Z2449,Z2449⟩,Z3489⟩,⟨⟨Z334,(R (R Z5012 u78 78) u106 106),Z334,Z334⟩,⟨Z1741,(R Z5691 u48 48),Z1741,Z1741⟩,⟨(R u52 Z2678 52),(R Z6972 u28 28),(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3733⟩,⟨⟨(R u7 Z723 7),(R (R Z5121 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1939,(R Z5850 u48 48),Z1939,Z1939⟩,⟨(R u52 Z2891 52),(R (R Z7445 u28 28) u80 80),(R u52 Z2891 52),(R u52 Z2891 52)⟩,(R Z4100 u78 78)⟩,⟨⟨Z1101,Z5254,Z1101,Z1101⟩,⟨Z2222,Z6280,Z2222,Z2222⟩,⟨(R u126 Z3201 126),Z7719,(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4347⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4724,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5588 u106 106),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R Z2506 u80 80),Z6758,(R Z2506 u80 80),(R Z2506 u80 80)⟩,Z3545⟩,⟨⟨(R u71 Z370 71),(R Z5043 u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1820,(R (R Z5715 u102 102) u106 106),Z1820,Z1820⟩,⟨Z2764,(R Z7217 u28 28),Z2764,Z2764⟩,Z3808⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z5141 u20 20) u48 48) u84 84) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2012 71),Z5984,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2933 57),Z7516,(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R (R Z4151 u20 20) u84 84) u106 106)⟩,⟨⟨(R u7 Z1145 7),Z5288,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2274,Z6356,Z2274,Z2274⟩,⟨Z3317,(R (R Z7750 u28 28) u99 99),Z3317,Z3317⟩,(R Z4404 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4925 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5632 u48 48),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u52 Z2563 52),(R Z6842 u28 28),(R u52 Z2563 52),(R u52 Z2563 52)⟩,Z3614⟩,⟨⟨(R u76 (R u74 Z586 74) 76),(R (R Z5067 u20 20) u84 84),(R u76 (R u74 Z586 74) 76),(R u76 (R u74 Z586 74) 76)⟩,⟨(R u52 Z1837 52),(R Z5757 u106 106),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u62 Z2792 62),(R Z7274 u99 99),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3861⟩,⟨⟨(R u90 Z899 90),(R (R Z5163 u20 20) u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z2074,(R Z6064 u28 28),Z2074,Z2074⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7594 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R (R Z4179 u20 20) u84 84)⟩,⟨⟨(R (R Z1229 u84 84) u87 87),(R Z5447 u48 48),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R Z2318 u61 61),Z6436,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3355,(R Z7787 u31 31),Z3355,Z3355⟩,Z4478⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4984 u48 48) u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u1 Z1678 1),(R Z5666 u106 106),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2632,(R Z6866 u99 99),Z2632,Z2632⟩,Z3671⟩,⟨⟨(R (R (R Z650 u73 73) u78 78) u93 93),(R (R (R Z5103 u20 20) u84 84) u93 93),(R (R (R Z650 u73 73) u78 78) u93 93),(R (R (R Z650 u73 73) u78 78) u93 93)⟩,⟨Z1897,Z5804,Z1897,Z1897⟩,⟨(R u63 Z2840 63),(R (R Z7355 u28 28) u99 99),(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z3884⟩,⟨⟨Z1038,(R (R Z5183 u20 20) u84 84),Z1038,Z1038⟩,⟨(R (R Z2131 u73 73) u106 106),Z6204,(R (R Z2131 u73 73) u106 106),(R (R Z2131 u73 73) u106 106)⟩,⟨(R u121 Z3060 121),Z7637,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4227 u48 48)⟩,⟨⟨Z1341,Z5496,Z1341,Z1341⟩,⟨(R u62 Z2365 62),Z6512,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3427,(R Z4544 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4640,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1393,(R (R Z5552 u48 48) u93 93),Z1393,Z1393⟩,⟨(R Z2453 u127 127),(R Z6632 u99 99),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3501⟩,⟨⟨(R u7 Z338 7),(R (R Z5016 u78 78) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1763 u66 66) u102 102) u106 106),Z5698,(R (R (R Z1763 u66 66) u102 102) u106 106),(R (R (R Z1763 u66 66) u102 102) u106 106)⟩,⟨(R u52 (R Z2692 u20 20) 52),(R (R Z6992 u28 28) u31 31),(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩,Z3753⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5127 u20 20) u84 84) u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1977,Z5860,Z1977,Z1977⟩,⟨Z2908,(R (R Z7455 u31 31) u80 80),Z2908,Z2908⟩,(R Z4116 u78 78)⟩,⟨⟨Z1108,(R (R Z5261 u48 48) u102 102),Z1108,Z1108⟩,⟨(R Z2237 u99 99),(R Z6300 u80 80),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u63 Z3228 63),(R (R Z7733 u28 28) u31 31),(R u63 Z3228 63),(R u63 Z3228 63)⟩,Z4359⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4908 u20 20) u78 78) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5592,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u57 Z2518 57),Z6800,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3550⟩,⟨⟨(R Z515 u12 12),(R Z5051 u78 78),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u52 Z1824 52),(R (R Z5734 u48 48) u102 102),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2770,Z7242,Z2770,Z2770⟩,Z3826⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5146 u20 20) u84 84) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2023 71),(R Z6004 u99 99),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2947 57),(R Z7547 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4156 u20 20) u84 84)⟩,⟨⟨Z1191,Z5300,Z1191,Z1191⟩,⟨(R u76 Z2278 76),(R Z6376 u99 99),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3321,(R Z7756 u28 28),Z3321,Z3321⟩,(R Z4428 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4931 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5648,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨Z2596,(R Z6847 u28 28),Z2596,Z2596⟩,Z3620⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z5090 u20 20) u84 84),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1859,(R (R Z5771 u48 48) u106 106),Z1859,Z1859⟩,⟨(R u126 Z2809 126),(R (R Z7297 u28 28) u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3868⟩,⟨⟨(R Z938 u20 20),(R (R Z5168 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2078 u102 102),Z6080,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3018,(R Z7604 u31 31),Z3018,Z3018⟩,(R (R Z4183 u20 20) u84 84)⟩,⟨⟨(R (R Z1233 u84 84) u87 87),Z5452,(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨Z2332,(R Z6460 u31 31),Z2332,Z2332⟩,⟨Z3373,(R Z7800 u99 99),Z3373,Z3373⟩,Z4490⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z4992 u78 78) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u65 Z1703 65),(R Z5673 u48 48),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2661 u116 116),Z6878,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3690⟩,⟨⟨Z660,(R (R (R (R Z5108 u20 20) u48 48) u84 84) u93 93),Z660,Z660⟩,⟨(R Z1919 u102 102),(R Z5819 u48 48),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2857,(R Z7359 u28 28),Z2857,Z2857⟩,(R (R (R Z4050 u20 20) u78 78) u84 84)⟩,⟨⟨(R (R Z1073 u87 87) u93 93),(R (R Z5188 u20 20) u84 84),(R (R Z1073 u87 87) u93 93),(R (R Z1073 u87 87) u93 93)⟩,⟨(R Z2162 u10 10),Z6220,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7654 u31 31),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩,Z4236⟩,⟨⟨(R (R Z1364 u28 28) u31 31),(R Z5519 u93 93),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R (R (R Z2396 u78 78) u102 102) u106 106),Z6532,(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R (R Z2396 u78 78) u102 102) u106 106)⟩,Z3443,(R Z4568 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4660 u48 48),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u76 Z1426 76),(R Z5561 u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2488,Z6656,Z2488,Z2488⟩,Z3517⟩,⟨⟨(R u7 Z342 7),(R (R Z5022 u48 48) u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1776,Z5705,Z1776,Z1776⟩,⟨Z2735,(R Z6997 u28 28),Z2735,Z2735⟩,Z3763⟩,⟨⟨Z761,(R (R (R Z5131 u20 20) u48 48) u84 84),Z761,Z761⟩,⟨(R u7 Z1987 7),Z5869,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2920,(R Z7475 u80 80),Z2920,Z2920⟩,(R (R (R Z4136 u20 20) u84 84) u93 93)⟩,⟨⟨(R Z1124 u94 94),(R Z5266 u102 102),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2241 u99 99),(R (R Z6316 u31 31) u80 80),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z7738 u28 28) u31 31),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,(R Z4376 u93 93)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4913 u20 20) u78 78) u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u62 Z1515 62),(R Z5606 u102 102),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u121 Z2542 121),Z6812,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3579⟩,⟨⟨(R u76 Z526 76),(R (R (R Z5059 u20 20) u84 84) u93 93),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u52 Z1828 52),(R Z5741 u102 102),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u62 Z2777 62),(R (R Z7250 u28 28) u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3835⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5152 u20 20) u84 84) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2051 u48 48),Z6020,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u121 Z2956 121),(R Z7578 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4163 u20 20) u48 48) u84 84)⟩,⟨⟨(R Z1203 u20 20),Z5310,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u76 Z2288 76),Z6404,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3328,(R Z7765 u28 28),Z3328,Z3328⟩,(R Z4444 u48 48)⟩⟩,⟨⟨⟨Z268,(R (R Z4966 u78 78) u93 93),Z268,Z268⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5656 u48 48) u102 102),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R Z2611 u122 122),(R Z6852 u31 31),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3645⟩,⟨⟨Z606,(R (R Z5094 u20 20) u84 84),Z606,Z606⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z5784 u106 106),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨Z2826,Z7326,Z2826,Z2826⟩,Z3876⟩,⟨⟨Z943,(R (R (R Z5173 u20 20) u48 48) u84 84),Z943,Z943⟩,⟨(R Z2082 u102 102),Z6172,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7614 u99 99),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4200 u93 93)⟩,⟨⟨(R u57 Z1254 57),(R Z5471 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2344,Z6472,Z2344,Z2344⟩,⟨Z3382,(R Z7823 u99 99),Z3382,Z3382⟩,Z4507⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4996 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1720,(R Z5680 u48 48),Z1720,Z1720⟩,⟨(R Z2665 u99 99),Z6920,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3707⟩,⟨⟨(R Z675 u10 10),(R (R (R Z5112 u20 20) u84 84) u93 93),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1923,Z5828,Z1923,Z1923⟩,⟨(R (R Z2875 u87 87) u127 127),Z7385,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩,(R Z4064 u78 78)⟩,⟨⟨Z1077,(R Z5233 u93 93),Z1077,Z1077⟩,⟨Z2196,Z6240,Z2196,Z2196⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7691 u28 28),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩,(R Z4327 u102 102)⟩,⟨⟨Z1373,(R (R Z5525 u48 48) u93 93),Z1373,Z1373⟩,⟨(R u63 Z2417 63),(R Z6552 u28 28),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3449,(R Z4582 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26238 ok26238)
