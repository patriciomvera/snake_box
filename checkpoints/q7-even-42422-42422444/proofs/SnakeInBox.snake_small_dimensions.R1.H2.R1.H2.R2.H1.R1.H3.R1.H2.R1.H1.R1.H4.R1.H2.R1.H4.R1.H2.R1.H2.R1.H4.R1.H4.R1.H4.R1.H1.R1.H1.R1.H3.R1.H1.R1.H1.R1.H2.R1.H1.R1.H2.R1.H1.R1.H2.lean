import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s27223 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8634031088580233429044) (lf 155653) (lf 155653)) (node (lf 12416589989) (lf 9150666041026793046100) (lf 12416589989) (lf 12416589989)) (node (lf 1744981) (lf 5903651732698609958920) (lf 1744981) (lf 1744981)) (lf 3293455)) (node (node (lf 253969) (lf 119858981978166) (lf 253969) (lf 253969)) (node (lf 16174686381) (lf 131957099724906) (lf 16174686381) (lf 16174686381)) (node (lf 1843297) (lf 76972793839628) (lf 1843297) (lf 1843297)) (lf 837768490630152203)) (node (node (lf 10805747849) (lf 12885491776) (lf 10805747849) (lf 10805747849)) (node (lf 16711622837) (lf 1130500273559961622) (lf 16711622837) (lf 16711622837)) (node (lf 61030076801099) (lf 101166076379172) (lf 61030076801099) (lf 61030076801099)) (lf 10469572636)) (node (node (lf 10625612834976808796176) (lf 1080992560946430024) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125907840311491) (lf 134701583482922) (lf 125907840311491) (lf 125907840311491)) (node (lf 8121147447) (lf 12348932190) (lf 8121147447) (lf 8121147447)) (lf 112161729380396))) (node (node (node (lf 1409359877) (lf 8486529193584326639668) (lf 1409359877) (lf 1409359877)) (node (lf 102815948431523) (lf 1080989262411497558) (lf 102815948431523) (lf 102815948431523)) (node (lf 9003002017000365523092) (lf 7231979435594699227144) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195173)) (node (node (lf 1812127763) (lf 131953610063926) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 1130500272620437512) (lf 12282388643) (lf 12282388643)) (node (lf 15504023779) (lf 5903651740395191353366) (lf 15504023779) (lf 15504023779)) (lf 116554004594699)) (node (node (lf 50031738724379) (lf 125357211287616) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004372998078634) (lf 137999044624410) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16175177901) (lf 855775195645329446) (lf 16175177901) (lf 16175177901)) (lf 119857237147676)) (node (node (lf 12013838499) (lf 1117004865827684428) (lf 12013838499) (lf 12013838499)) (node (lf 12027736550504384708614) (lf 138000521216048) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9445854497302812229816) (lf 107759119417412) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 119858310889516))) (node (node (node (lf 13221666949) (lf 918834384642572342) (lf 13221666949) (lf 13221666949)) (node (lf 24741830492172) (lf 126458467762266) (lf 24741830492172) (lf 24741830492172)) (node (lf 66526426882121) (lf 6124985642184786214924) (lf 66526426882121) (lf 66526426882121)) (lf 3309887)) (node (node (lf 10182981046450943836164) (lf 8265060181606887161914) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1098979476296204436) (lf 1130488178260787212) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 125909316706469) (lf 972859989864153110) (lf 125909316706469) (lf 125909316706469)) (lf 15704342539)) (node (node (lf 15944730714125) (lf 1008922871206674504) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819316918) (lf 137999447556128) (lf 12819316918) (lf 12819316918)) (node (lf 17248952497) (lf 855777394668585002) (lf 17248952497) (lf 17248952497)) (lf 810742495758942252)) (node (node (lf 11611185315) (lf 128656551526476) (lf 11611185315) (lf 11611185315)) (node (lf 12175256454401242972170) (lf 138001460740158) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 17249018097) (lf 136350985551916))) (node (node (node (lf 614411) (lf 8855355989767643299894) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 8855473108646722584676) (lf 3154468903) (lf 3154468903)) (node (lf 137453719216338) (lf 828753600296828940) (lf 137453719216338) (lf 137453719216338)) (lf 3285391)) (node (node (lf 117110136283269) (lf 123157785346106) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 1130488178797658132) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15503999142) (lf 828753601639006240) (lf 15503999142) (lf 15503999142)) (lf 9150404801462079504412)) (node (node (lf 990878240020267148) (lf 14630469704) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027619828400288) (lf 138001058676774) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 2023635) (lf 104465953570878) (lf 2023635) (lf 2023635)) (lf 8043618180232095678508)) (node (node (lf 1368103) (lf 8634085149367948017748) (lf 1368103) (lf 1368103)) (node (lf 1974497) (lf 16845226058) (lf 1974497) (lf 1974497)) (lf 3178761) (lf 981883680853655604)))) (node (node (node (node (lf 548883) (lf 981883680853770292) (lf 548883) (lf 548883)) (node (lf 828759099600830600) (lf 1026940568519524438) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933972254741) (lf 7231871349203642138632) (lf 48933972254741) (lf 48933972254741)) (lf 3227927)) (node (node (lf 385055) (lf 9150593966940080570422) (lf 385055) (lf 385055)) (node (lf 1466419) (lf 1130480481410842632) (lf 1466419) (lf 1466419)) (node (lf 6510329888) (lf 828750302298767380) (lf 6510329888) (lf 6510329888)) (lf 98961818288139)) (node (node (lf 14564139157) (lf 8265096213702441074752) (lf 14564139157) (lf 14564139157)) (node (lf 2039993) (lf 137998776188950) (lf 2039993) (lf 2039993)) (node (lf 60480320978986) (lf 855774096133701668) (lf 60480320978986) (lf 60480320978986)) (lf 112160655638556)) (node (node (lf 15100813469) (lf 16107044936) (lf 15100813469) (lf 15100813469)) (node (lf 125907840311429) (lf 138000118562858) (lf 125907840311429) (lf 125907840311429)) (node (lf 16712130791) (lf 104458571268158) (lf 16712130791) (lf 16712130791)) (lf 8486457131592242069548))) (node (node (node (lf 2483134469) (lf 126455917625396) (lf 2483134469) (lf 2483134469)) (node (lf 102266125508770) (lf 15435874390) (lf 102266125508770) (lf 102266125508770)) (node (lf 48934106488855) (lf 882780298453483528) (lf 48934106488855) (lf 48934106488855)) (lf 3227943)) (node (node (lf 10403111059) (lf 105565599039546) (lf 10403111059) (lf 10403111059)) (node (lf 6863008549520194945170) (lf 1103489669972656136) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15772475619) (lf 828753600967917590) (lf 15772475619) (lf 15772475619)) (lf 136347495612423)) (node (node (lf 102814874558611) (lf 128655746220096) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 137999044952090) (lf 1564735) (lf 1564735)) (node (lf 8855504637150434525356) (lf 91266445197350) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 8486529180390187106332)) (node (node (lf 12013887651) (lf 119860458373196) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745223) (lf 138001461477438) (lf 57730333745223) (lf 57730333745223)) (node (lf 2056411) (lf 107759522349124) (lf 2056411) (lf 2056411)) (lf 123156845821996))) (node (node (node (lf 188423) (lf 1008906378532159542) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 136354072559706) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769417) (lf 666609715630997516) (lf 66526963769417) (lf 66526963769417)) (lf 3227975)) (node (node (lf 99516339626131) (lf 8412670162993851039802) (lf 99516339626131) (lf 99516339626131)) (node (lf 531458844581576742) (lf 1130494775330652172) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 1099004218327990436) (lf 7231844337501482516506) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 774704902646890524)) (node (node (lf 15944663597068) (lf 1080980466318344264) (lf 15944663597068) (lf 15944663597068)) (node (lf 4362584096) (lf 1103478676735262756) (lf 4362584096) (lf 4362584096)) (node (lf 974899) (lf 101166881488944) (lf 974899) (lf 974899)) (lf 98967589650476)) (node (node (lf 125906229436579) (lf 981901273039814740) (lf 125906229436579) (lf 125906229436579)) (node (lf 42336231399437) (lf 1103500669115629636) (lf 42336231399437) (lf 42336231399437)) (lf 17248952513) (lf 8043600170231632674868))) (node (node (node (lf 81000833945388945089052676) (lf 8412670160794827784246) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 9150639028225121796196) (lf 7449468967) (lf 7449468967)) (node (lf 15101305051) (lf 882806691430170636) (lf 15101305051) (lf 15101305051)) (lf 3219847)) (node (node (lf 10256777044239291965446) (lf 8855473085556978401338) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12416639157) (lf 1130500273425743892) (lf 12416639157) (lf 12416639157)) (node (lf 62129454243941) (lf 972878685319921696) (lf 62129454243941) (lf 62129454243941)) (lf 8855274910680699322396)) (node (node (lf 4228128799) (lf 1080987063388209224) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 137999849930790) (lf 5033746499) (lf 5033746499)) (node (lf 2056371) (lf 107764488323140) (lf 2056371) (lf 2056371)) (lf 102266124582956)) (node (node (lf 10847144912193109417990) (lf 8486529211176512684116) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5839167571) (lf 16845176926) (lf 5839167571) (lf 5839167571)) (lf 3293449) (lf 1080962874132201524)))) (node (node (node (node (lf 1335429) (lf 12080300084) (lf 1335429) (lf 1335429)) (node (lf 101166882275464) (lf 1117012562409111638) (lf 101166882275464) (lf 101166882275464)) (node (lf 48384216432660) (lf 855785093397463048) (lf 48384216432660) (lf 48384216432660)) (lf 3195163)) (node (node (lf 3288473613) (lf 9150611981338590085174) (lf 3288473613) (lf 3288473613)) (node (lf 3557187603) (lf 1130488177992351752) (lf 3557187603) (lf 3557187603)) (node (lf 15101272225) (lf 882806691967041556) (lf 15101272225) (lf 15101272225)) (lf 12080021515)) (node (node (lf 14564139145) (lf 116561118134336) (lf 14564139145) (lf 14564139145)) (node (lf 32439015923739) (lf 134700241584150) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126029664987136170) (lf 101166210400294) (lf 1126029664987136170) (lf 1126029664987136170)) (lf 9150539909450900865052)) (node (node (lf 1335331) (lf 8486457149184428113996) (lf 1335331) (lf 1335331)) (node (lf 1026932878448541828) (lf 138001058758704) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2039929) (lf 104460987187262) (lf 2039929) (lf 2039929)) (lf 1008900880974135340))) (node (node (node (lf 9463472261) (lf 131953475846196) (lf 9463472261) (lf 9463472261)) (node (lf 128655344099490) (lf 16107044950) (lf 128655344099490) (lf 128655344099490)) (node (lf 4353854988144777773126) (lf 74773770584072) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3162411)) (node (node (lf 14161240211) (lf 1008908577555415098) (lf 14161240211) (lf 14161240211)) (node (lf 3557179412) (lf 1103500665089097736) (lf 3557179412) (lf 3557179412)) (node (lf 15772442787) (lf 101165136855062) (lf 15772442787) (lf 15772442787)) (lf 1117012562409111563)) (node (node (lf 102265051635858) (lf 1008918473160097864) (lf 102265051635858) (lf 102265051635858)) (node (lf 35738356211759) (lf 1130500274231050272) (lf 35738356211759) (lf 35738356211759)) (node (lf 1648379043718676526) (lf 101166478868522) (lf 1648379043718676526) (lf 1648379043718676526)) (lf 8634112140179386712092)) (node (node (lf 29140078338083) (lf 8486529206778466173004) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933166948361) (lf 134704671424600) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056413) (lf 7382745158) (lf 2056413) (lf 2056413)) (lf 8634112148975479734316))) (node (node (node (lf 1188959098322862084) (lf 1080963973643829302) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1062946280693907620) (lf 8855473106447699329120) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16711950553) (lf 666609718046916620) (lf 16711950553) (lf 16711950553)) (lf 3162443)) (node (node (lf 12147990677) (lf 1026922976333447226) (lf 12147990677) (lf 12147990677)) (node (lf 105015777091735) (lf 1130500272888872972) (lf 105015777091735) (lf 105015777091735)) (node (lf 61029942616135) (lf 101165405126682) (lf 61029942616135) (lf 61029942616135)) (lf 94568469331996)) (node (node (lf 121506840682651) (lf 123151745466440) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115691389089) (lf 1103489671851704356) (lf 106115691389089) (lf 106115691389089)) (node (lf 64877763379250) (lf 101166881767472) (lf 64877763379250) (lf 64877763379250)) (lf 819749695953223724)) (node (node (lf 12148056197) (lf 1080980466318360660) (lf 12148056197) (lf 12148056197)) (node (lf 5167939596) (lf 16442441798) (lf 5167939596) (lf 5167939596)) (lf 3195139) (lf 8855256909476329340980))) (node (node (node (lf 112710479093893) (lf 116560447045686) (lf 112710479093893) (lf 112710479093893)) (node (lf 62126769446959) (lf 136354743648356) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101305045) (lf 101164465766412) (lf 15101305045) (lf 15101305045)) (lf 85767678558219)) (node (node (lf 10134659209) (lf 9150666026733141884986) (lf 10134659209) (lf 10134659209)) (node (lf 136902151184567) (lf 137998642003988) (lf 136902151184567) (lf 136902151184567)) (node (lf 62129454243913) (lf 855771896439357472) (lf 62129454243913) (lf 62129454243913)) (lf 105563585773596)) (node (node (lf 6375596059) (lf 1053967664244621384) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 137999850209318) (lf 1613893) (lf 1613893)) (node (lf 9224480056518695862450) (lf 12348801094) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1008900880974020652)) (node (node (lf 127005875298467) (lf 125358553464916) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107619411) (lf 5682227753418909384712) (lf 6107619411) (lf 6107619411)) (lf 3244301) (lf 918833285802065972)))) (node (node (node (node (lf 1597603) (lf 8634085131775761973300) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 1080987063388209238) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510330671253) (lf 972878683709308936) (lf 121510330671253) (lf 121510330671253)) (lf 3211553)) (node (node (lf 1204243) (lf 126456051843126) (lf 1204243) (lf 1204243)) (node (lf 12550840499) (lf 1103473177297993736) (lf 12550840499) (lf 12550840499)) (node (lf 6913040483) (lf 101165002768404) (lf 6913040483) (lf 6913040483)) (lf 12885426187)) (node (node (lf 972878685320429704) (lf 8855446067257749012544) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 105015911276715) (lf 1130496975293464602) (lf 105015911276715) (lf 105015911276715)) (node (lf 15906726093) (lf 101166210678822) (lf 15906726093) (lf 15906726093)) (lf 1080949679992782876)) (node (node (lf 3422871587) (lf 116561923440716) (lf 3422871587) (lf 3422871587)) (node (lf 56630687883331) (lf 138000521019440) (lf 56630687883331) (lf 56630687883331)) (node (lf 8121139288) (lf 104460584730686) (lf 8121139288) (lf 8121139288)) (lf 1116987273641639980))) (node (node (node (lf 10000375941) (lf 8633913996089433210934) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 9150612001129799385178) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106603593) (lf 74774173515784) (lf 48934106603593) (lf 48934106603593)) (lf 3211569)) (node (node (lf 46732801122323) (lf 1116994970222919738) (lf 46732801122323) (lf 46732801122323)) (node (lf 1098979476296319140) (lf 137997836943368) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 57181383442500) (lf 7969849206241004863510) (lf 57181383442500) (lf 57181383442500)) (lf 15033171979)) (node (node (lf 119859250946194) (lf 1117004865827602504) (lf 119859250946194) (lf 119859250946194)) (node (lf 106115691405495) (lf 137999447310368) (lf 106115691405495) (lf 106115691405495)) (node (lf 62129789796400) (lf 7231979454286396899370) (lf 62129789796400) (lf 62129789796400)) (lf 9150638988642703196188)) (node (node (lf 55528894341157) (lf 8855473095452583051340) (lf 55528894341157) (lf 55528894341157)) (node (lf 50032947060803) (lf 16845832302) (lf 50032947060803) (lf 50032947060803)) (lf 2007277) (lf 9150638997438796218412))) (node (node (node (lf 1122437) (lf 918834385313693750) (lf 1122437) (lf 1122437)) (node (lf 3288719403) (lf 9150666047623862812768) (lf 3288719403) (lf 3288719403)) (node (lf 50033349713947) (lf 828750301761896460) (lf 50033349713947) (lf 50033349713947)) (lf 3342675)) (node (node (lf 14295670933) (lf 9150566947541339553850) (lf 14295670933) (lf 14295670933)) (node (lf 7010591510958326464662) (lf 137998105133068) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65428391780391) (lf 855768598575562778) (lf 65428391780391) (lf 65428391780391)) (lf 9150395794262824747036)) (node (node (lf 121506840682637) (lf 136347495612488) (lf 121506840682637) (lf 121506840682637)) (node (lf 869299194036617376) (lf 137999716040740) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 2007251) (lf 104465953275966) (lf 2007251) (lf 2007251)) (lf 8633895976193365557292)) (node (node (lf 125906229502117) (lf 8634058127770183745620) (lf 125906229502117) (lf 125906229502117)) (node (lf 15906480269) (lf 16442572870) (lf 15906480269) (lf 15906480269)) (lf 3260675) (lf 105565196386356))) (node (node (node (lf 112160656171140) (lf 1080963973643943990) (lf 112160656171140) (lf 112160656171140)) (node (lf 11215908654132681342992) (lf 9150666050922397696102) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14832803997) (lf 855760901323079692) (lf 14832803997) (lf 14832803997)) (lf 1053936877918584843)) (node (node (lf 14563942551) (lf 1008911876090298432) (lf 14563942551) (lf 14563942551)) (node (lf 12953526453) (lf 1130491477466808342) (lf 12953526453) (lf 12953526453)) (node (lf 66527500738633) (lf 828753601907441700) (lf 66527500738633) (lf 66527500738633)) (lf 1026906483658915868)) (node (node (lf 1318945) (lf 1053968763756265544) (lf 1318945) (lf 1318945)) (node (lf 55531042054213) (lf 1130500274902138922) (lf 55531042054213) (lf 55531042054213)) (node (lf 2007221) (lf 118759604600920) (lf 2007221) (lf 2007221)) (lf 1080958476085690412)) (node (node (lf 11208532105) (lf 126458065109076) (lf 11208532105) (lf 11208532105)) (node (lf 14295916691) (lf 5903624711100845686792) (lf 14295916691) (lf 14295916691)) (lf 3162383) (lf 954862082821095476))))) (node (node (node (node (node (lf 286725) (lf 8855392017465150701620) (lf 286725) (lf 286725)) (node (lf 11879620745) (lf 131955623329876) (lf 11879620745) (lf 11879620745)) (node (lf 48933972369477) (lf 693629116385280008) (lf 48933972369477) (lf 48933972369477)) (lf 3195157)) (node (node (lf 385041) (lf 8486511180285328752694) (lf 385041) (lf 385041)) (node (lf 132504104607917) (lf 136355146301546) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332690018337) (lf 828747003763834900) (lf 53332690018337) (lf 53332690018337)) (lf 98960878764043)) (node (node (lf 14563942549) (lf 7822338327135587500096) (lf 14563942549) (lf 14563942549)) (node (lf 1581241) (lf 138001058545686) (lf 1581241) (lf 1581241)) (node (lf 61030076604459) (lf 101166076461092) (lf 61030076604459) (lf 61030076604459)) (lf 7822338307344378200092)) (node (node (lf 10625756950164884652048) (lf 1117021358502264904) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125908377182403) (lf 138000118366250) (lf 125908377182403) (lf 125908377182403)) (node (lf 7986798679) (lf 12348932200) (lf 7986798679) (lf 7986798679)) (lf 954857684774584364))) (node (node (node (lf 2483101701) (lf 8855464075059188760628) (lf 2483101701) (lf 2483101701)) (node (lf 129204227498147) (lf 1117018059967332438) (lf 129204227498147) (lf 129204227498147)) (node (lf 9003002018649834291348) (lf 855758702299824136) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3227941)) (node (node (lf 10134659219) (lf 136351656640566) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 134702523547656) (lf 12282388627) (lf 12282388627)) (node (lf 15772459235) (lf 7010456384819777716246) (lf 15772459235) (lf 15772459235)) (lf 1117009263874179083)) (node (node (lf 85231410240267290920763402) (lf 9150620994035402981440) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1126004372998078618) (lf 137999044657178) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15906676941) (lf 855775196047982630) (lf 15906676941) (lf 15906676941)) (lf 8486511165991677591580)) (node (node (lf 15235063971) (lf 13690912844) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964805) (lf 134701986414640) (lf 48933166964805) (lf 48933166964805)) (node (lf 1121531563521802424) (lf 972885277960503364) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 8486511174787770613804))) (node (node (node (lf 13221798021) (lf 954863182198407222) (lf 13221798021) (lf 13221798021)) (node (lf 26391299260428) (lf 9150639022727563657306) (lf 26391299260428) (lf 26391299260428)) (node (lf 53332287332425) (lf 6493920523659648335884) (lf 53332287332425) (lf 53332287332425)) (lf 3350935)) (node (node (lf 10537312403) (lf 8412634134196832010298) (lf 10537312403) (lf 10537312403)) (node (lf 1499191) (lf 1130491476795719692) (lf 1499191) (lf 1499191)) (node (lf 130307497435301) (lf 972859990266806294) (lf 130307497435301) (lf 130307497435301)) (lf 16107044875)) (node (node (lf 18143888187405) (lf 1026937269984591944) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 137999447605280) (lf 1581121) (lf 1581121)) (node (lf 140753663525040) (lf 855777395071238186) (lf 140753663525040) (lf 140753663525040)) (lf 8043591158634331406380)) (node (node (lf 12148056227) (lf 9150666036628746534988) (lf 12148056227) (lf 12148056227)) (node (lf 12175328511995280900106) (lf 138001460822078) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 17249018081) (lf 819754093060210740))) (node (node (node (lf 1155085) (lf 9150503894947532996662) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 9150621013826612281444) (lf 4228243499) (lf 4228243499)) (node (lf 137453719216282) (lf 828755799320117260) (lf 137453719216282) (lf 137453719216282)) (lf 3309935)) (node (node (lf 7822230220957683957892) (lf 9150611983537613340730) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653868811560468630) (lf 1130491477332590612) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135255434215590) (lf 882806692772347936) (lf 135255434215590) (lf 135255434215590)) (lf 100066027552796)) (node (node (lf 990879889489035404) (lf 1026943867054456904) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1597507) (lf 1130507971215212582) (lf 1597507) (lf 1597507)) (node (lf 2023603) (lf 107764488126532) (lf 2023603) (lf 2023603)) (lf 8264979109117012951084)) (node (node (lf 10846928735012479320070) (lf 8855446078252865290324) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16175079629) (lf 134704670687320) (lf 16175079629) (lf 16175079629)) (lf 3211529) (lf 1008905279020531764)))) (node (node (node (node (lf 548899) (lf 1008905279020646452) (lf 548899) (lf 548899)) (node (lf 101166882275492) (lf 1035947767908483158) (lf 101166882275492) (lf 101166882275492)) (node (lf 48384216547396) (lf 747672309632122888) (lf 48384216547396) (lf 48384216547396)) (lf 3277079)) (node (node (lf 9961448981879765155846) (lf 123157516910646) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 3691421747) (lf 1130484879457419272) (lf 3691421747) (lf 3691421747)) (node (lf 6510280736) (lf 7231844334202947633172) (lf 6510280736) (lf 6510280736)) (lf 1116991671687872519)) (node (node (lf 12416458889) (lf 8412670166292385923136) (lf 12416458889) (lf 12416458889)) (node (lf 1531963) (lf 137998776221718) (lf 1531963) (lf 1531963)) (node (lf 58830449360938) (lf 828755801064947750) (lf 58830449360938) (lf 58830449360938)) (lf 954848888681562140)) (node (node (lf 123708011454621) (lf 16643981384) (lf 123708011454621) (lf 123708011454621)) (node (lf 125908377182341) (lf 134701583761450) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712130743) (lf 972881979022819390) (lf 16712130743) (lf 16712130743)) (lf 8634031084182186917932))) (node (node (node (lf 2483200005) (lf 9150639001836842729524) (lf 2483200005) (lf 2483200005)) (node (lf 128654404575394) (lf 1117021358502264918) (lf 128654404575394) (lf 128654404575394)) (node (lf 52232641470535) (lf 7969876220142187741192) (lf 52232641470535) (lf 52232641470535)) (lf 3260711)) (node (node (lf 12013723795) (lf 954865381221662778) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 134699301781512) (lf 1482805) (lf 1482805)) (node (lf 15504007363) (lf 747680006213517334) (lf 15504007363) (lf 15504007363)) (lf 136347495612427)) (node (node (lf 120407060603027) (lf 9150666030031676768320) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244535) (lf 1130493677161185312) (lf 35738356244535) (lf 35738356244535)) (node (lf 62129856929895) (lf 91266847850534) (lf 62129856929895) (lf 62129856929895)) (lf 8855464061865049227292)) (node (node (lf 15235113123) (lf 8486511192379956658252) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964745) (lf 16443179078) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056379) (lf 118754235842630) (lf 2056379) (lf 2056379)) (lf 8486529189186280128556))) (node (node (node (lf 319495) (lf 1026920777310076982) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 8486529217773582450784) (lf 97318390243469) (lf 97318390243469)) (node (lf 136904298930389) (lf 7969660049559096819724) (lf 136904298930389) (lf 136904298930389)) (lf 3260743)) (node (node (lf 117108525670547) (lf 8486457139288823463994) (lf 117108525670547) (lf 117108525670547)) (node (lf 531458844581576726) (lf 1103475376589717516) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 9003074083391570215076) (lf 720660607472500762) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 8486276978811053899804)) (node (node (lf 17594132365324) (lf 1117009263874179144) (lf 17594132365324) (lf 17594132365324)) (node (lf 35738289045536) (lf 1130500274499485732) (lf 35738289045536) (lf 35738289045536)) (node (lf 811091) (lf 101166881521712) (lf 811091) (lf 811091)) (lf 819749695013699628)) (node (node (lf 12148121765) (lf 1008922871206690900) (lf 12148121765) (lf 12148121765)) (node (lf 5167988804) (lf 134703328591940) (lf 5167988804) (lf 5167988804)) (lf 17248821441) (lf 8264961099116549947444))) (node (node (node (lf 81000834017446539126980612) (lf 8486457137089800208438) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449600047) (lf 128658162139236) (lf 7449600047) (lf 7449600047)) (node (lf 14832853205) (lf 101164465569804) (lf 14832853205) (lf 14832853205)) (lf 85766739034123)) (node (node (lf 84023517546408279781031942) (lf 126456320278586) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136901614297269) (lf 138001058529300) (lf 136901614297269) (lf 136901614297269)) (node (lf 66527500755045) (lf 101165807943712) (lf 66527500755045) (lf 66527500755045)) (lf 9150422815860589019164)) (node (node (lf 6375612447) (lf 1117015860944044104) (lf 6375612447) (lf 6375612447)) (node (lf 14161584323) (lf 137999849963558) (lf 14161584323) (lf 14161584323)) (node (lf 1859795) (lf 107764488405060) (lf 1859795) (lf 1859795)) (lf 9150449846254446313516)) (node (node (lf 12282290339) (lf 8634103163766457532500) (lf 12282290339) (lf 12282290339)) (node (lf 6107603027) (lf 16845226078) (lf 6107603027) (lf 6107603027)) (lf 3326217) (lf 1116991671688036404)))) (node (node (node (node (lf 1597573) (lf 8265123228703135580212) (lf 1597573) (lf 1597573)) (node (lf 101166882259080) (lf 14630469718) (lf 101166882259080) (lf 101166882259080)) (node (lf 119311307530437) (lf 882806691161735176) (lf 119311307530437) (lf 119311307530437)) (lf 3244315)) (node (node (lf 2214731785) (lf 125356540198966) (lf 2214731785) (lf 2214731785)) (node (lf 3959873587) (lf 1130491476527284232) (lf 3959873587) (lf 3959873587)) (node (lf 141302345441441) (lf 101165002440724) (lf 141302345441441) (lf 141302345441441)) (lf 12214255627)) (node (node (lf 828750302433935496) (lf 1080969471202082880) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 34088820293674) (lf 137998776516630) (lf 34088820293674) (lf 34088820293674)) (node (lf 137454725906602) (lf 101166210433062) (lf 137454725906602) (lf 137454725906602)) (lf 116558702215196)) (node (node (lf 2617548835) (lf 8634031101774372962380) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276495052932) (lf 1130507971886301232) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528440295513) (lf 104460584566846) (lf 66528440295513) (lf 66528440295513)) (lf 1026915279752052780))) (node (node (node (lf 10000343173) (lf 136351522422836) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 16643981398) (lf 1417261) (lf 1417261)) (node (lf 4353827965996922093590) (lf 74773770616840) (lf 4353827965996922093590) (lf 4353827965996922093590)) (lf 3195179)) (node (node (lf 7748434236364146507923) (lf 1026922976333332538) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 29140413874196) (lf 134699301978120) (lf 29140413874196) (lf 29140413874196)) (node (lf 1876069) (lf 101165136936982) (lf 1876069) (lf 1876069)) (lf 14630469643)) (node (node (lf 119857237680274) (lf 1035940071326974024) (lf 119857237680274) (lf 119857237680274)) (node (lf 96111964126363120197550110) (lf 138001058627616) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1974385) (lf 972878685991010346) (lf 1974385) (lf 1974385)) (lf 8855473069064303984668)) (node (node (lf 55528357404707) (lf 9150611993433217990732) (lf 55528357404707) (lf 55528357404707)) (node (lf 57729259970569) (lf 16845832286) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105589) (lf 7382827078) (lf 2105589) (lf 2105589)) (lf 8855473077860397006892))) (node (node (node (lf 9740205138888510980100) (lf 1116992771199664182) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062946280693907596) (lf 9150621011627589025888) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 136354476007636) (lf 828747003226963980) (lf 136354476007636) (lf 136354476007636)) (lf 3195211)) (node (node (lf 14295474325) (lf 1116994970223034426) (lf 14295474325) (lf 14295474325)) (node (lf 105015642841239) (lf 138001058463756) (lf 105015642841239) (lf 105015642841239)) (node (lf 61029942616103) (lf 101165405290522) (lf 61029942616103) (lf 61029942616103)) (lf 810733699665920028)) (node (node (lf 86322065875085) (lf 126450683002952) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691323553) (lf 134701180829732) (lf 106115691323553) (lf 106115691323553)) (node (lf 2023669) (lf 101166881816624) (lf 2023669) (lf 2023669)) (lf 8043600165833586163756)) (node (node (lf 15369412773) (lf 1117009263874195540) (lf 15369412773) (lf 15369412773)) (node (lf 14832738501) (lf 16845094982) (lf 14832738501) (lf 14832738501)) (lf 3219847) (lf 9150404814656219037748))) (node (node (node (lf 112711552835717) (lf 981884780365398070) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416605713) (lf 8855491124144743727206) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101305037) (lf 101164465848332) (lf 15101305037) (lf 15101305037)) (lf 1116978477548142603)) (node (node (lf 14563860629) (lf 131953878499386) (lf 14563860629) (lf 14563860629)) (node (lf 1515703) (lf 1103500665894404116) (lf 1515703) (lf 1515703)) (node (lf 66527500755017) (lf 855771897110446112) (lf 66527500755017) (lf 66527500755017)) (lf 954848888547246108)) (node (node (lf 4228112407) (lf 1080989262411497544) (lf 4228112407) (lf 4228112407)) (node (lf 55531042021443) (lf 134701315375142) (lf 55531042021443) (lf 55531042021443)) (node (lf 2040053) (lf 12348883014) (lf 2040053) (lf 2040053)) (lf 1026915279751938092)) (node (node (lf 126456052375714) (lf 8634112170965712289876) (lf 126456052375714) (lf 126456052375714)) (node (lf 102157552558725185994768402) (lf 5903588682303826657288) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3260685) (lf 8855355988668131672116)))) (node (node (node (node (lf 106663500726404) (lf 8855446060660679245876) (lf 106663500726404) (lf 106663500726404)) (node (lf 58827831894059) (lf 1117015860944044118) (lf 58827831894059) (lf 58827831894059)) (node (lf 9003002018649834406084) (lf 101164197330952) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3244321)) (node (node (lf 1543675923) (lf 9150639002936354357302) (lf 1543675923) (lf 1543675923)) (node (lf 12148170915) (lf 1130494775062216712) (lf 12148170915) (lf 12148170915)) (node (lf 7181475939) (lf 7231979442191768993812) (lf 7181475939) (lf 7181475939)) (lf 123151745351687)) (node (node (lf 972878685320413320) (lf 9150593972437638709312) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 105015911276699) (lf 1130500273828397082) (lf 105015911276699) (lf 105015911276699)) (node (lf 15906726061) (lf 101166210727974) (lf 15906726061) (lf 15906726061)) (lf 1116978477548617756)) (node (node (lf 6644097059) (lf 1008918473160179788) (lf 6644097059) (lf 6644097059)) (node (lf 12027664485213765386246) (lf 138000521052208) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 8121024600) (lf 104460987383870) (lf 8121024600) (lf 8121024600)) (lf 11543429164))) (node (node (node (lf 11074117765) (lf 9150422830154240180278) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 125358956118106) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526426882133) (lf 5534689831825006821388) (lf 66526426882133) (lf 66526426882133)) (lf 3244337)) (node (node (lf 46732801187861) (lf 12482838586) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098979476296319124) (lf 134699302109192) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 57181383442468) (lf 855766398881218582) (lf 57181383442468) (lf 57181383442468)) (lf 15301640199)) (node (node (lf 1286173) (lf 13690830920) (lf 1286173) (lf 1286173)) (node (lf 105565935583414) (lf 1103500666699710496) (lf 105565935583414) (lf 105565935583414)) (node (lf 7584202800) (lf 855777392386883626) (lf 7584202800) (lf 7584202800)) (lf 9150666010240467468316)) (node (node (lf 55528894275589) (lf 9150621000632472748108) (lf 55528894275589) (lf 55528894275589)) (node (lf 58829040083011) (lf 1130511271360757822) (lf 58829040083011) (lf 58829040083011)) (lf 2007261) (lf 128654404042796))) (node (node (node (lf 106507) (lf 8265060179407863906358) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 131956428636256) (lf 3288719399) (lf 3288719399)) (node (lf 51683154083914) (lf 7231844329804901122060) (lf 51683154083914) (lf 51683154083914)) (lf 3277151)) (node (node (lf 99516339626117) (lf 119859250413626) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 137998105296908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 61029808136231) (lf 882790196339834906) (lf 61029808136231) (lf 61029808136231)) (lf 819740898920677404)) (node (node (lf 720662262378037388) (lf 704584) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1153027620231119024) (lf 1130496976098770982) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 2007219) (lf 972881985465417790) (lf 2007219) (lf 2007219)) (lf 8855256905078282829868)) (node (node (lf 125905692565637) (lf 9150566961834990714964) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062970472097415308) (lf 16845226054) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3293443) (lf 918833285130944564))) (node (node (node (lf 112161729912964) (lf 1116992771199778870) (lf 112161729912964) (lf 112161729912964)) (node (lf 11216124826914795126800) (lf 131956831289446) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14832738461) (lf 855760901994168332) (lf 14832738461) (lf 14832738461)) (lf 11543085063)) (node (node (lf 12416376969) (lf 1035933474257174592) (lf 12416376969) (lf 12416376969)) (node (lf 12953526453) (lf 1130493676490096662) (lf 12953526453) (lf 12953526453)) (node (lf 66528037642313) (lf 828755800930730020) (lf 66528037642313) (lf 66528037642313)) (lf 1035913683047874588)) (node (node (lf 35736342749213) (lf 1080990361923141704) (lf 35736342749213) (lf 35736342749213)) (node (lf 55531042086981) (lf 138001058709546) (lf 55531042086981) (lf 55531042086981)) (node (lf 2023543) (lf 118759604682840) (lf 2023543) (lf 2023543)) (lf 1116987273641525292)) (node (node (lf 12416589991) (lf 8855491114249139077204) (lf 12416589991) (lf 12416589991)) (node (lf 14698569923) (lf 828743704423596040) (lf 14698569923) (lf 14698569923)) (lf 3211535) (lf 8043735278220454035508))))) (node (node (node (node (node (lf 548869) (lf 9150539922645040398388) (lf 548869) (lf 548869)) (node (lf 12416491657) (lf 136353669906516) (lf 12416491657) (lf 12416491657)) (node (lf 48933972369429) (lf 828750301493461000) (lf 48933972369429) (lf 48933972369429)) (lf 3162391)) (node (node (lf 253963) (lf 8634085132875273601078) (lf 253963) (lf 253963)) (node (lf 16174817457) (lf 136355548954736) (lf 16174817457) (lf 16174817457)) (node (lf 6510329944) (lf 7231817312605183361044) (lf 6510329944) (lf 6510329944)) (lf 918833285130780683)) (node (node (lf 12416360585) (lf 9150503900445091135552) (lf 12416360585) (lf 12416360585)) (node (lf 16711688377) (lf 1130507970141470742) (lf 16711688377) (lf 16711688377)) (node (lf 58830516477995) (lf 101166076510244) (lf 58830516477995) (lf 58830516477995)) (lf 8855355975473992138780)) (node (node (lf 10625756967207516209168) (lf 15704342600) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 125908377247941) (lf 138000118399018) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798647) (lf 7969876249829001691198) (lf 7986798647) (lf 7986798647)) (lf 8265096202707324796972))) (node (node (node (lf 4630585349) (lf 125356405981236) (lf 4630585349) (lf 4630585349)) (node (lf 129205167038635) (lf 15301640278) (lf 129205167038635) (lf 129205167038635)) (node (lf 52232775721031) (lf 855758702970912776) (lf 52232775721031) (lf 52232775721031)) (lf 3162407)) (node (node (lf 10403094675) (lf 864793387868880954) (lf 10403094675) (lf 10403094675)) (node (lf 12550824099) (lf 138001058430984) (lf 12550824099) (lf 12550824099)) (node (lf 15369789635) (lf 7010483406417541988374) (lf 15369789635) (lf 15369789635)) (lf 14227767307)) (node (node (lf 85232590831888008332066826) (lf 126456722931776) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1126004372998013082) (lf 137999044821018) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15906676909) (lf 972868784883286054) (lf 15906676909) (lf 15906676909)) (lf 9150593952646429409308)) (node (node (lf 11476983971) (lf 8634058123372137234508) (lf 11476983971) (lf 11476983971)) (node (lf 57729259987013) (lf 138000521297968) (lf 57729259987013) (lf 57729259987013)) (node (lf 1153058410180837560) (lf 972885278631592004) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 8634085127377715462188))) (node (node (node (lf 7231862348606289805445) (lf 100061330079798) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390292645) (lf 128657491050586) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526963769429) (lf 828743704692031500) (lf 66526963769429) (lf 66526963769429)) (lf 3162439)) (node (node (lf 12147925139) (lf 9150503897146556252218) (lf 12147925139) (lf 12147925139)) (node (lf 34638307680295) (lf 1103472078054785036) (lf 34638307680295) (lf 34638307680295)) (node (lf 1099008066820260036) (lf 828750302701420570) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 16643981319)) (node (node (lf 17594132414484) (lf 1035944469373550664) (lf 17594132414484) (lf 17594132414484)) (node (lf 35738356162593) (lf 1103475378200330276) (lf 35738356162593) (lf 35738356162593)) (node (lf 974947) (lf 93465871188010) (lf 974947) (lf 974947)) (lf 8855247897879028072492)) (node (node (lf 15369281699) (lf 131955086458956) (lf 15369281699) (lf 15369281699)) (node (lf 12175328519691862294538) (lf 138001460871230) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 17249018049) (lf 7527091336166825705524))) (node (node (node (lf 42334217805837) (lf 112162400469046) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468971) (lf 126459138850916) (lf 7449468971) (lf 7449468971)) (node (lf 1126020867820241050) (lf 765688907433328652) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3252619)) (node (node (lf 10256632915856606773254) (lf 125356808634426) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115288719541) (lf 1130494775867523092) (lf 106115288719541) (lf 106115288719541)) (node (lf 16510673062) (lf 101165807747104) (lf 16510673062) (lf 16510673062)) (lf 8264979100320919928860)) (node (node (lf 2214846491) (lf 1035951066443415624) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 1103489671985922086) (lf 4765294659) (lf 4765294659)) (node (lf 2056419) (lf 107764488159300) (lf 2056419) (lf 2056419)) (lf 8412553061706957799468)) (node (node (lf 10847144907794593103878) (lf 9150593983432754987092) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16107962572) (lf 134704670769240) (lf 16107962572) (lf 16107962572)) (lf 3227913) (lf 1026919677798449204)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080962874132316212) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96768164659336) (lf 1053962166686400598) (lf 96768164659336) (lf 96768164659336)) (node (lf 48384216547348) (lf 747672311913824264) (lf 48384216547348) (lf 48384216547348)) (lf 3293463)) (node (node (lf 1140957193) (lf 8486529194683838267446) (lf 1140957193) (lf 1140957193)) (node (lf 3959857203) (lf 1103464381204840456) (lf 3959857203) (lf 3959857203)) (node (lf 15101305049) (lf 720657308937617428) (lf 15101305049) (lf 15101305049)) (lf 1116991671687872523)) (node (node (lf 14563942537) (lf 8486457142587358347328) (lf 14563942537) (lf 14563942537)) (node (lf 34638576115739) (lf 1103500666028621846) (lf 34638576115739) (lf 34638576115739)) (node (lf 137454793089250) (lf 828759099599880230) (lf 137454793089250) (lf 137454793089250)) (lf 8486457122796149047324)) (node (node (lf 15101075617) (lf 954875276960628812) (lf 15101075617) (lf 15101075617)) (node (lf 1026937276964839618) (lf 138000118644778) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16577781943) (lf 104459913445438) (lf 16577781943) (lf 16577781943)) (lf 9150539918246993887276))) (node (node (node (lf 4630683653) (lf 128654940913716) (lf 4630683653) (lf 4630683653)) (node (lf 128655344107691) (lf 15704342614) (lf 128655344107691) (lf 128655344107691)) (node (lf 65427317907527) (lf 882780300735184904) (lf 65427317907527) (lf 65427317907527)) (lf 3309863)) (node (node (lf 14161207443) (lf 102260353335354) (lf 14161207443) (lf 14161207443)) (node (lf 29140480991253) (lf 137997836664840) (lf 29140480991253) (lf 29140480991253)) (node (lf 15504007331) (lf 882806692101259286) (lf 15504007331) (lf 15504007331)) (lf 704523)) (node (node (lf 120409073885339) (lf 136352327729216) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356244527) (lf 1130494776672829472) (lf 35738356244527) (lf 35738356244527)) (node (lf 62129856929839) (lf 828759099868315690) (lf 62129856929839) (lf 62129856929839)) (lf 9150611967044938924060)) (node (node (lf 8338730055520019054755) (lf 9150593979034708475980) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259986953) (lf 16845832262) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105595) (lf 118754638495814) (lf 2105595) (lf 2105595)) (lf 9150611975841031946284))) (node (node (node (lf 581639) (lf 1035927976699035702) (lf 581639) (lf 581639)) (node (lf 130304007577741) (lf 9150612004428334268512) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101272277) (lf 666609716973174796) (lf 15101272277) (lf 15101272277)) (lf 3293511)) (node (node (lf 117110136283283) (lf 9150539925943575281722) (lf 117110136283283) (lf 117110136283283)) (node (lf 531454995955236886) (lf 1130496974353940492) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 1099008066820014244) (lf 828753601236353050) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 8855211860285916020764)) (node (node (lf 88521223397525) (lf 14227767368) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362469408) (lf 138001058660388) (lf 4362469408) (lf 4362469408)) (node (lf 811059) (lf 972878686393663536) (lf 811059) (lf 811059)) (lf 7527091331768779194412)) (node (node (lf 11611185285) (lf 1026937269984608340) (lf 11611185285) (lf 11611185285)) (node (lf 5167988748) (lf 16844931142) (lf 5167988748) (lf 5167988748)) (lf 1157561459784024256) (lf 8486322028001467220020))) (node (node (node (lf 81000834017453136196747268) (lf 8634031089679745056822) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1450033) (lf 9150666049822886068324) (lf 1450033) (lf 1450033)) (node (lf 14832853197) (lf 101164465602572) (lf 14832853197) (lf 14832853197)) (lf 918820090991050763)) (node (node (lf 12282159251) (lf 9150639005135377612858) (lf 12282159251) (lf 12282159251)) (node (lf 12953526455) (lf 1130507970007253012) (lf 12953526455) (lf 12953526455)) (node (lf 57731273498697) (lf 101165808025632) (lf 57731273498697) (lf 57731273498697)) (lf 102265050841116)) (node (node (lf 2080595991) (lf 15033172040) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 137999850127398) (lf 15235326147) (lf 15235326147)) (node (lf 1859763) (lf 107764488454212) (lf 1859763) (lf 1859763)) (lf 954857684640268332)) (node (node (lf 15503515811) (lf 8855464092651374805076) (lf 15503515811) (lf 15503515811)) (node (lf 5704933443) (lf 16442572904) (lf 5704933443) (lf 5704933443)) (lf 3178765) (lf 12080185396)))) (node (node (node (node (lf 1335443) (lf 9150566944242804670516) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 1026943867054456918) (lf 1400875) (lf 1400875)) (node (lf 117112149942421) (lf 101164197134344) (lf 117112149942421) (lf 117112149942421)) (lf 3277083)) (node (node (lf 3288473609) (lf 8634112154473037873206) (lf 3288473609) (lf 3288473609)) (node (lf 3691405331) (lf 1103472077786349576) (lf 3691405331) (lf 3691405331)) (node (lf 1153045214430691488) (lf 101165002637332) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 12482723851)) (node (node (lf 972878685320429716) (lf 12885606464) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 34088820293658) (lf 1130491477735243802) (lf 34088820293658) (lf 34088820293658)) (node (lf 16175177963) (lf 972878685722574886) (lf 16175177963) (lf 16175177963)) (lf 1008892084881113116)) (node (node (lf 2885984291) (lf 8855392030659290234956) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276964839556) (lf 1130511270421233712) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 66528373178456) (lf 972881979425620030) (lf 66528373178456) (lf 66528373178456)) (lf 1053936877918928940))) (node (node (node (lf 11074084997) (lf 7084387493895012302902) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131685) (lf 123159932829786) (lf 26941055131685) (lf 26941055131685)) (node (lf 1777753) (lf 972852293282758664) (lf 1777753) (lf 1777753)) (lf 3244331)) (node (node (lf 1220629) (lf 1035930175722291258) (lf 1220629) (lf 1220629)) (node (lf 3557064724) (lf 137997836861448) (lf 3557064724) (lf 3557064724)) (node (lf 57731139264549) (lf 101165136986134) (lf 57731139264549) (lf 57731139264549)) (lf 1117015860944044043)) (node (node (lf 119859250954395) (lf 1053954470104891464) (lf 119859250954395) (lf 119859250954395)) (node (lf 11732417495893667069982) (lf 1130507970812559392) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 62129856913457) (lf 101166479114282) (lf 62129856913457) (lf 62129856913457)) (lf 9150620974244193681436)) (node (node (lf 55528894275619) (lf 125358016593996) (lf 55528894275619) (lf 55528894275619)) (node (lf 57730333745161) (lf 16443179112) (lf 57730333745161) (lf 57730333745161)) (node (lf 2105581) (lf 7382827102) (lf 2105581) (lf 2105581)) (lf 9150620983040286703660))) (node (node (node (lf 9740205138888510980100) (lf 12214403126) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062944631225090188) (lf 126458870415456) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1794139) (lf 7231817308207136849932) (lf 1794139) (lf 1794139)) (lf 3244363)) (node (node (lf 12147925125) (lf 12482953274) (lf 12147925125) (lf 12147925125)) (node (lf 105015642742935) (lf 1130507969470382092) (lf 105015642742935) (lf 105015642742935)) (node (lf 57731273252903) (lf 7231979445490303877146) (lf 57731273252903) (lf 57731273252903)) (lf 7527082315773431414812)) (node (node (lf 121506572230797) (lf 128649974693960) (lf 121506572230797) (lf 121506572230797)) (node (lf 141300197744817) (lf 137999715745828) (lf 141300197744817) (lf 141300197744817)) (node (lf 2056437) (lf 882809992917844030) (lf 2056437) (lf 2056437)) (lf 8264961094718503436332)) (node (node (lf 15369281669) (lf 14227783764) (lf 15369281669) (lf 15369281669)) (node (lf 15906480325) (lf 16442523718) (lf 15906480325) (lf 15906480325)) (lf 3227907) (lf 100067638165556))) (node (node (node (lf 112711552966797) (lf 1008906378532274230) (lf 112711552966797) (lf 112711552966797)) (node (lf 62126769446957) (lf 9150639029324633423974) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101304989) (lf 101164465897484) (lf 15101304989) (lf 15101304989)) (lf 10469212171)) (node (node (lf 10805764233) (lf 136351925076026) (lf 10805764233) (lf 10805764233)) (node (lf 16711622839) (lf 137998642298900) (lf 16711622839) (lf 16711622839)) (node (lf 66528037642341) (lf 882793494874718240) (lf 66528037642341) (lf 66528037642341)) (lf 85767678918684)) (node (node (lf 6375596055) (lf 1117018059967332424) (lf 6375596055) (lf 6375596055)) (node (lf 46734412161093) (lf 137999850258470) (lf 46734412161093) (lf 46734412161093)) (node (lf 2007269) (lf 12348932166) (lf 2007269) (lf 2007269)) (lf 1035922479140896812)) (node (node (lf 11879637157) (lf 8855473099850629562452) (lf 11879637157) (lf 11879637157)) (node (lf 14698586323) (lf 828739306377019400) (lf 14698586323) (lf 14698586323)) (lf 3293453) (lf 9150503893848021368884)))) (node (node (node (node (lf 1089541) (lf 9150593965840568942644) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 15033172054) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9003002018649834406036) (lf 101164197412872) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3277089)) (node (node (lf 1812111379) (lf 128655075131446) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 1103475376321282056) (lf 12148170899) (lf 12148170899)) (node (lf 7181492323) (lf 855765299369590804) (lf 7181492323) (lf 7181492323)) (lf 1053954470104891403)) (node (node (lf 1269787) (lf 123158187999296) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 138001058578458) (lf 105015911211163) (lf 105015911211163)) (node (lf 16175177957) (lf 7231979452087373643814) (lf 16175177957) (lf 16175177957)) (lf 10469687324)) (node (node (lf 11208532131) (lf 1026932871938097228) (lf 11208532131) (lf 11208532131)) (node (lf 12027736542807803314182) (lf 1103500667773452336) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1153058410315284696) (lf 104460987465790) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 8265123224305089069100))) (node (node (node (lf 13221601413) (lf 864791188845625398) (lf 13221601413) (lf 13221601413)) (node (lf 26391299309604) (lf 8634112174264247173210) (lf 26391299309604) (lf 26391299309604)) (node (lf 53332287348809) (lf 5903624713299868942348) (lf 53332287348809) (lf 53332287348809)) (lf 3162431)) (node (node (lf 46732801122309) (lf 7822338323837052616762) (lf 46732801122309) (lf 46732801122309)) (node (lf 9002839869819446395028) (lf 137997836992520) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 55531914428452) (lf 82470351978518) (lf 55531914428452) (lf 55531914428452)) (lf 15301640203)) (node (node (lf 18143888236565) (lf 116554004594760) (lf 18143888236565) (lf 18143888236565)) (node (lf 12886466746) (lf 137999447474208) (lf 12886466746) (lf 12886466746)) (node (lf 7584153648) (lf 7969849217236121141290) (lf 7584153648) (lf 7584153648)) (lf 131951865233436)) (node (node (lf 10773132750418740527108) (lf 126457528238156) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829979623499) (lf 138001460543550) (lf 58829979623499) (lf 58829979623499)) (lf 1941725) (lf 9150666019036560490540))) (node (node (node (lf 221195) (lf 8412634131997808754742) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 136354475212896) (lf 4228259887) (lf 4228259887)) (node (lf 51683154083866) (lf 720652910891106316) (lf 51683154083866) (lf 51683154083866)) (lf 3318163)) (node (node (lf 117108525670533) (lf 8412724206189379584058) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 134699570495500) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16510673122) (lf 84669375234074) (lf 16510673122) (lf 16510673122)) (lf 819740899860201500)) (node (node (lf 990879889489084564) (lf 1008926169741606984) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1153027620231119008) (lf 1130500274633703462) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 2056439) (lf 104465953439806) (lf 2056439) (lf 2056439)) (lf 9150404810258172526636)) (node (node (lf 125906229436549) (lf 119860995244116) (lf 125906229436549) (lf 125906229436549)) (node (lf 1843405) (lf 16845094986) (lf 1843405) (lf 1843405)) (lf 3318163) (lf 954862082686779444))) (node (node (node (lf 918828892453707908) (lf 12214517814) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11216124835161333678096) (lf 136354877866086) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53332690034775) (lf 882782499087351820) (lf 53332690034775) (lf 53332690034775)) (lf 11543085067)) (node (node (lf 14563860617) (lf 1080969471201968192) (lf 14563860617) (lf 14563860617)) (node (lf 1515701) (lf 1130494776001740822) (lf 1515701) (lf 1515701)) (node (lf 13282196226605860028488) (lf 828759099465662500) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 1080949679992668188)) (node (node (lf 35736342732817) (lf 1117019159478976584) (lf 35736342732817) (lf 35736342732817)) (node (lf 55531042021381) (lf 1130507971483648042) (lf 55531042021381) (lf 55531042021381)) (node (lf 8121147495) (lf 118759604731992) (lf 8121147495) (lf 8121147495)) (lf 11543314476)) (node (node (lf 11879637129) (lf 9150639019429028773972) (lf 11879637129) (lf 11879637129)) (node (lf 14698569875) (lf 828744803935240200) (lf 14698569875) (lf 14698569875)) (lf 3244303) (lf 8265096207105371308084))))) (node (node (node (node (node (lf 286739) (lf 116560312827956) (lf 286739) (lf 286739)) (node (lf 12416589961) (lf 1008926169741606998) (lf 12416589961) (lf 12416589961)) (node (lf 46734814781461) (lf 828753600028393480) (lf 46734814781461) (lf 46734814781461)) (lf 3211543)) (node (node (lf 385031) (lf 8855446061760190873654) (lf 385031) (lf 385031)) (node (lf 131954281685164) (lf 1103458883646619656) (lf 131954281685164) (lf 131954281685164)) (node (lf 53332622901280) (lf 693635711173345300) (lf 53332622901280) (lf 53332622901280)) (lf 954862082686615563)) (node (node (lf 14563844233) (lf 112163071557696) (lf 14563844233) (lf 14563844233)) (node (lf 16711688377) (lf 134700241305622) (lf 16711688377) (lf 16711688377)) (node (lf 60480320979018) (lf 7231979450987862016036) (lf 60480320979018) (lf 60480320979018)) (lf 9150503880653881835548)) (node (node (lf 12953329821) (lf 1117024657037197384) (lf 12953329821) (lf 12953329821)) (node (lf 117111747289221) (lf 1130522265135022122) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986667575) (lf 882809987549134910) (lf 7986667575) (lf 7986667575)) (lf 8412670155297269645356))) (node (node (node (lf 1409392645) (lf 8855473082258443518004) (lf 1409392645) (lf 1409392645)) (node (lf 129205167022243) (lf 1080990361923141718) (lf 129205167022243) (lf 129205167022243)) (node (lf 52232775720983) (lf 855758703373565960) (lf 52232775720983) (lf 52232775720983)) (lf 3211559)) (node (node (lf 14161191059) (lf 9150449853951027707962) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 1130507969201946632) (lf 12550824083) (lf 12550824083)) (node (lf 15369789603) (lf 828752501456273430) (lf 15369789603) (lf 15369789603)) (lf 123151745466379)) (node (node (lf 85232590957989897410068490) (lf 9150639008433912496192) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1126002723126591642) (lf 137999044902938) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15906480301) (lf 91265773912102) (lf 15906480301) (lf 15906480301)) (lf 123155772080156)) (node (node (lf 12013854883) (lf 9150566957436944203852) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 138000521347120) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056427) (lf 107759119614020) (lf 2056427) (lf 2056427)) (lf 9150593961442522431532))) (node (node (node (lf 73735) (lf 981884780365283382) (lf 73735) (lf 73735)) (node (lf 97318390292621) (lf 131956025983066) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426865737) (lf 666609715362562060) (lf 66526426865737) (lf 66526426865737)) (lf 3211591)) (node (node (lf 14295408787) (lf 8265096210403906191418) (lf 14295408787) (lf 14295408787)) (node (lf 34638307581975) (lf 1130493675819008012) (lf 34638307581975) (lf 34638307581975)) (node (lf 1099008066820260004) (lf 7010483408616565243930) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 16643981323)) (node (node (lf 17594132414476) (lf 1053958868151468104) (lf 17594132414476) (lf 17594132414476)) (node (lf 4362584112) (lf 1130496975964553252) (lf 4362584112) (lf 4362584112)) (node (lf 974931) (lf 882806693846089776) (lf 974931) (lf 974931)) (lf 9150395803058917769260)) (node (node (lf 125905692565667) (lf 136353133035596) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 134703328313412) (lf 1679437) (lf 1679437)) (lf 17248952545) (lf 7822239241346715402292))) (node (node (node (lf 80999653353768227677749252) (lf 8265096208204882935862) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 8855491123045232099428) (lf 4228243495) (lf 4228243495)) (node (lf 137453652033690) (lf 828759097855049740) (lf 137453652033690) (lf 137453652033690)) (lf 3187075)) (node (node (lf 10256777031044682629126) (lf 8634112156672061128762) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12416639157) (lf 1130496974890811412) (lf 12416639157) (lf 12416639157)) (node (lf 135255434215590) (lf 101165807779872) (lf 135255434215590) (lf 135255434215590)) (lf 8412553052910864777244)) (node (node (lf 2214846487) (lf 1053965465221333064) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 134701315047462) (lf 5033730115) (lf 5033730115)) (node (lf 2056403) (lf 972885284000301124) (lf 2056403) (lf 2056403)) (lf 9150422824656682041388)) (node (node (lf 10847144912192639614982) (lf 123159530176596) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1728595) (lf 134704670818392) (lf 1728595) (lf 1728595)) (lf 3260681) (lf 1035926877187407924)))) (node (node (node (node (lf 1204357) (lf 1116991671688151092) (lf 1204357) (lf 1204357)) (node (lf 101166211170440) (lf 1080983764853276758) (lf 101166211170440) (lf 101166211170440)) (node (lf 46734747664404) (lf 828759097586614280) (lf 46734747664404) (lf 46734747664404)) (lf 3326231)) (node (node (lf 2214731789) (lf 8855464076158700388406) (lf 2214731789) (lf 2214731789)) (node (lf 3557187619) (lf 1130485978969063432) (lf 3557187619) (lf 3557187619)) (node (lf 17248821465) (lf 828753600833699860) (lf 17248821465) (lf 17248821465)) (lf 12080021511)) (node (node (lf 14564139169) (lf 9150539929242110165056) (lf 14564139169) (lf 14564139169)) (node (lf 34638576050203) (lf 137998776385558) (lf 34638576050203) (lf 34638576050203)) (node (lf 137454793089194) (lf 882806693175001126) (lf 137454793089194) (lf 137454793089194)) (lf 8855392004271011168284)) (node (node (lf 123158188531868) (lf 8265096220299510841420) (lf 123158188531868) (lf 123158188531868)) (node (lf 954875284410613892) (lf 138000118693930) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136356019617974) (lf 104460584534078) (lf 136356019617974) (lf 136356019617974)) (lf 116559775957036))) (node (node (node (lf 4630814725) (lf 9150666023434607001652) (lf 4630814725) (lf 4630814725)) (node (lf 1053944578930204834) (lf 1117024657037197398) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 52232641372183) (lf 972852292208869384) (lf 52232641372183) (lf 52232641372183)) (lf 3326247)) (node (node (lf 12013756563) (lf 981886979388538938) (lf 12013756563) (lf 12013756563)) (node (lf 3557179428) (lf 137997836697608) (lf 3557179428) (lf 3557179428)) (node (lf 15772442819) (lf 101165136691222) (lf 15772442819) (lf 15772442819)) (lf 1008926169741606923)) (node (node (lf 120409073868947) (lf 112155958018120) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356244511) (lf 1130496975696117792) (lf 35738356244511) (lf 35738356244511)) (node (lf 61030076833839) (lf 855785095679164458) (lf 61030076833839) (lf 61030076833839)) (lf 125354795368476)) (node (node (lf 1351717) (lf 123158993305676) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 16845832266) (lf 57730333745221) (lf 57730333745221)) (node (lf 2056429) (lf 6980091974) (lf 2056429) (lf 2056429)) (lf 125355869110316))) (node (node (node (lf 1122313) (lf 1053942375476953142) (lf 1122313) (lf 1122313)) (node (lf 792728653582860428) (lf 125359358771296) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16711885013) (lf 666609717644263436) (lf 16711885013) (lf 16711885013)) (lf 3342663)) (node (node (lf 10537312389) (lf 116560715481146) (lf 10537312389) (lf 10537312389)) (node (lf 105015777091751) (lf 1103478675124649996) (lf 105015777091751) (lf 105015777091751)) (node (lf 1892455) (lf 882806692369694746) (lf 1892455) (lf 1892455)) (lf 9150359765465805717532)) (node (node (lf 88521223397517) (lf 119852807929928) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691389105) (lf 1130507971080994852) (lf 106115691389105) (lf 106115691389105)) (node (lf 679987) (lf 101166881685552) (lf 679987) (lf 679987)) (lf 7822239236948668891180)) (node (node (lf 15369347237) (lf 1053958868151484500) (lf 15369347237) (lf 15369347237)) (node (lf 42336164282380) (lf 134704670638150) (lf 42336164282380) (lf 42336164282380)) (lf 3187075) (lf 8633895980591412068404))) (node (node (node (lf 95118293049477) (lf 9150539923744552026166) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622125) (lf 131956697071716) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832853149) (lf 972878683977744396) (lf 14832853149) (lf 14832853149)) (lf 954848888546885643)) (node (node (lf 12215050386) (lf 128655343566906) (lf 12215050386) (lf 12215050386)) (node (lf 12953526455) (lf 1103489670777962516) (lf 12953526455) (lf 12953526455)) (node (lf 66528037642343) (lf 101165808074784) (lf 66528037642343) (lf 66528037642343)) (lf 9150449837458353291292)) (node (node (lf 4228112411) (lf 1035953265466703944) (lf 4228112411) (lf 4228112411)) (node (lf 124258908405955) (lf 134701315325990) (lf 124258908405955) (lf 124258908405955)) (node (lf 1728691) (lf 118759604551750) (lf 1728691) (lf 1728691)) (lf 94563771940908)) (node (node (lf 15503646887) (lf 9150611997831264501844) (lf 15503646887) (lf 15503646887)) (node (lf 5704933395) (lf 5460866824533992112136) (lf 5704933395) (lf 5704933395)) (lf 3195149) (lf 7822338320538517733428)))) (node (node (node (node (lf 1597587) (lf 119858847760436) (lf 1597587) (lf 1597587)) (node (lf 25841543503907) (lf 1053965465221333078) (lf 25841543503907) (lf 25841543503907)) (node (lf 119311307415701) (lf 101164197167112) (lf 119311307415701) (lf 119311307415701)) (lf 3178785)) (node (node (lf 3288604689) (lf 8855473083357955145782) (lf 3288604689) (lf 3288604689)) (node (lf 12282405043) (lf 1130493675550572552) (lf 12282405043) (lf 12282405043)) (node (lf 1859683) (lf 101165002719252) (lf 1859683) (lf 1859683)) (lf 1116998268757737483)) (node (node (lf 972878684649324680) (lf 119859653066816) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 32438948806682) (lf 1130494776270176282) (lf 32438948806682) (lf 32438948806682)) (node (lf 15906726117) (lf 101166210596902) (lf 15906726117) (lf 15906726117)) (lf 1026906483659030556)) (node (node (lf 2886000675) (lf 9150539935839179931724) (lf 2886000675) (lf 2886000675)) (node (lf 56630687899719) (lf 134701986136112) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121139304) (lf 972881980499361854) (lf 8121139304) (lf 8121139304)) (lf 1080958476085805100))) (node (node (node (lf 13221568645) (lf 837769591081353270) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 8855464095949909688410) (lf 26941055131661) (lf 26941055131661)) (node (lf 53332287348821) (lf 74773770780680) (lf 53332287348821) (lf 53332287348821)) (lf 3178801)) (node (node (lf 29139004465171) (lf 1080966172667084858) (lf 29139004465171) (lf 29139004465171)) (node (lf 99517816152213) (lf 134699302060040) (lf 99517816152213) (lf 99517816152213)) (node (lf 57731139018789) (lf 855766397270605846) (lf 57731139018789) (lf 57731139018789)) (lf 15033171975)) (node (node (lf 981886983818403986) (lf 1080976068271767624) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11732412989545260630046) (lf 1103489671583268896) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7584202856) (lf 101166479163434) (lf 7584202856) (lf 7584202856)) (lf 126454307012636)) (node (node (lf 29140078338053) (lf 8634112166567665778764) (lf 29140078338053) (lf 29140078338053)) (node (lf 468422744657674308) (lf 16845832296) (lf 468422744657674308) (lf 468422744657674308)) (lf 2105565) (lf 126455380754476))) (node (node (node (lf 1188989884648439812) (lf 7822338321638029361206) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1062946280693858444) (lf 128657893703776) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232909840411) (lf 693631313126834188) (lf 52232909840411) (lf 52232909840411)) (lf 3342667)) (node (node (lf 14295408773) (lf 8412697184591615311930) (lf 14295408773) (lf 14295408773)) (node (lf 135802505322663) (lf 134699570216972) (lf 135802505322663) (lf 135802505322663)) (node (lf 61029808365607) (lf 855768597904474138) (lf 61029808365607) (lf 61029808365607)) (lf 8486313007608072929308)) (node (node (lf 88521223348365) (lf 131948912230472) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197630113) (lf 134701181108260) (lf 141300197630113) (lf 141300197630113)) (node (lf 2007267) (lf 104465953243198) (lf 2007267) (lf 2007267)) (lf 8486322023603420708908)) (node (node (lf 99517413499013) (lf 8265123246295321624660) (lf 99517413499013) (lf 99517413499013)) (node (lf 13758931085) (lf 16845176902) (lf 13758931085) (lf 13758931085)) (lf 3252619) (lf 9150449850652492824628))) (node (node (node (lf 94568470126724) (lf 1026920777310191670) (lf 94568470126724) (lf 94568470126724)) (node (lf 62126769446929) (lf 128658296356966) (lf 62126769446929) (lf 62126769446929)) (node (lf 14832804045) (lf 7231979437793722482700) (lf 14832804045) (lf 14832804045)) (lf 918828887084204043)) (node (node (lf 12416458903) (lf 954868679756546112) (lf 12416458903) (lf 12416458903)) (node (lf 16711622839) (lf 1130488178931875862) (lf 16711622839) (lf 16711622839)) (node (lf 62129454227529) (lf 87967910117408) (lf 62129454227529) (lf 62129454227529)) (lf 1008892084880998428)) (node (node (lf 6375858207) (lf 15301640264) (lf 6375858207) (lf 6375858207)) (node (lf 55530505183301) (lf 1103478677137915946) (lf 55530505183301) (lf 55530505183301)) (node (lf 2007253) (lf 12348883018) (lf 2007253) (lf 2007253)) (lf 1053936877918814252)) (node (node (lf 12416508069) (lf 9150621005030519259220) (lf 12416508069) (lf 12416508069)) (node (lf 14295916739) (lf 5682263782215928414216) (lf 14295916739) (lf 14295916739)) (lf 3326221) (lf 112162266251316)))) (node (node (node (node (lf 872488965) (lf 123157382692916) (lf 872488965) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 1035953265466703958) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9002984002601856041108) (lf 101164197462024) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3178789)) (node (node (lf 5570207763) (lf 9150666024534118629430) (lf 5570207763) (lf 5570207763)) (node (lf 12550856883) (lf 1130496974085505032) (lf 12550856883) (lf 12550856883)) (node (lf 7181459523) (lf 81370840350740) (lf 7181459523) (lf 7181459523)) (lf 13690830859)) (node (node (lf 50029725442067) (lf 9150611986836148224064) (lf 50029725442067) (lf 50029725442067)) (node (lf 102816351084699) (lf 1130507970409906202) (lf 102816351084699) (lf 102816351084699)) (node (lf 16175177933) (lf 855775193363628070) (lf 16175177933) (lf 16175177933)) (lf 8486484144393913319452)) (node (node (lf 11476967587) (lf 1080976068271849548) (lf 11476967587) (lf 11476967587)) (node (lf 12027736550504451858438) (lf 1130522265537675312) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1153058410315284664) (lf 972885277557702724) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 9150566939844758159404))) (node (node (node (lf 11074183301) (lf 105565330604086) (lf 11074183301) (lf 11074183301)) (node (lf 26391299309580) (lf 8855473103149164445786) (lf 26391299309580) (lf 26391299309580)) (node (lf 66526963769431) (lf 6051198665889813790732) (lf 66526963769431) (lf 66526963769431)) (lf 3244351)) (node (node (lf 10182836931262867980292) (lf 918836584336949306) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1098977826827436180) (lf 1130485979237498892) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 57181383196708) (lf 82470754631702) (lf 57181383196708) (lf 57181383196708)) (lf 15435874315)) (node (node (lf 18143888236557) (lf 981901273039798344) (lf 18143888236557) (lf 18143888236557)) (node (lf 12886466742) (lf 134700912672800) (lf 12886466742) (lf 12886466742)) (node (lf 16175177905) (lf 855777393997496362) (lf 16175177905) (lf 16175177905)) (lf 136349911810076)) (node (node (lf 10773348923200854310916) (lf 9150639015030982262860) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979607107) (lf 138001460576318) (lf 58829979607107) (lf 58829979607107)) (lf 1153058959936815324) (lf 131952938975276))) (node (node (node (lf 352267) (lf 8486421108292781178934) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 8634112179761805312100) (lf 7449485359) (lf 7449485359)) (node (lf 50033282596890) (lf 828752500785184780) (lf 50033282596890) (lf 50033282596890)) (lf 3342697)) (node (node (lf 117110136348821) (lf 9150593969139103825978) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076626847213796245654) (lf 137998105427980) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135255434215590) (lf 828752502127362080) (lf 135255434215590) (lf 135255434215590)) (lf 8486322014807327686684)) (node (node (lf 990879889489084556) (lf 1035947767908483144) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1153027620231053472) (lf 134702523793446) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 2023651) (lf 104465953521726) (lf 2023651) (lf 2023651)) (lf 100067101294636)) (node (node (lf 8412526040113556504708) (lf 8486511196778003169364) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1974477) (lf 16845176906) (lf 1974477) (lf 1974477)) (lf 3326211) (lf 98961818452020))) (node (node (node (lf 139275) (lf 8486484158687564480566) (lf 139275) (lf 139275)) (node (lf 12953460909) (lf 9150666053121420951658) (lf 12953460909) (lf 12953460909)) (node (lf 1576312102422495262) (lf 882782499758440460) (lf 1576312102422495262) (lf 1576312102422495262)) (lf 819754091852234763)) (node (node (lf 14564139159) (lf 1116998268757803072) (lf 14564139159) (lf 14564139159)) (node (lf 16711622837) (lf 1130496975025029142) (lf 16711622837) (lf 16711622837)) (node (lf 1925227) (lf 972878685588357156) (lf 1925227) (lf 1925227)) (lf 1116978477548503068)) (node (node (lf 53330676293661) (lf 15435874376) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289283) (lf 1103489672254357546) (lf 117111747289283) (lf 117111747289283)) (node (lf 8121147479) (lf 12348883038) (lf 8121147479) (lf 8121147479)) (lf 9150503889449974857772)) (node (node (lf 12416508041) (lf 128657088397396) (lf 12416508041) (lf 12416508041)) (node (lf 981901281160872082) (lf 675614717875765256) (lf 981901281160872082) (lf 981901281160872082)) (lf 3260687) (lf 8486457135990288580660))))))
set_option maxRecDepth 524288 in
private def p27223 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9a402585ab0ad2157419e834105da0b0c16f81e31c6a18a458d85d70bfa18e40454e7d8b56169c1168249067a0d04176820a9cf716ac2d3805d00be2c6c5bc8e799c3a39de00a823086a316ac16183510675399e72f8b308c6316ac31883409cc3079433dc4d317490d461a88b908c63055c0428b5d1ca638f45bc819704d2012c16181e30c52175c2fe8ad100b615a42ae86310116023c598867b15a2016c045808d01ea2a825cccb9b1732140c1b48457078918c63188e35163618e60b88ba08c632c040ba8ba082af02142d581571cf2398419e834105da0b545c885ad06c20d0c040826500be2b4c11b82790c6e18e42e785d30c6217bc7338e4d029a04ec0338003004e08742818af09cc3021473c81570b5639dc724833d06820b545c88ad30686398273bc5ad0b5639dc1b0833c9cef16ac73b4e6180be08dc0488e609cf3055c7298e3d0b562dec73bc2cf068139d6028800101c939ce2818bae843717bc334863882af086c0fb81569cd339a40454e718cca1822737c5af0b5a150a736c6091cd719942fe4e698bfe39966f480e482af086c04480850b5a16ac19e834106860d8416a8e5f02ae08cc7328e679cce2c940ba8af69ccf05b40b88b0e9ccb39945c84005800a0e72732ce3b1cc202542d785ad0b5207e40f78a91155a150c55c8ab50a6a134451f4e6184be38ac0248e5d809a2c2271dc05d00be2c620abc19d007616bc2b485670aca155403d8157057602cc0ef801b0702131210dc089010a16bc2d685ab0ad2159c128821b067a0d041a182cf05aa0d8472f8157016638ec5bd8b0317222c74132816d00ba159c2b280491c560254552803100f6006c1eb836e9c772e44712ce3b1699055e0ab8e249c7708d45bd46058cce1812713c0490046024c710c0510116389c2f046158cc2185210dc5ab03d60d02044c5ab0b4e38c2042c5af0b56169c0428e210112086c1288e31834a08c26f5c5ab069e0b3c19d40899c422d645ba81930096021411985ab1c7602040448e3116860d4c5d38341067a0b0c1a18dea9cb3199472ac5fd011538ee0428e3b174e16ac13f833c9c7738845ac8b750326021411985af0b56169c13682510462005470e8b2900ba38ec04b8b431c922ee271dc25b009616ac0458e2b0bfa0d0c2eb833b0c520b0c0f14e219caa39645a18e5f165238ec1618e5d157a011c042824b174e09245c782591cc2173c30286251c662dd416a8b131c42398e0b680e49cc33954042824b174e397455e809504922e3c12c82330b5618dc13c83430679397e0a78e4c9c7739645a185ab1c760cea57ac05100422bd272ec205177137ae13c8deb03c5396e33386249cb305e472a8085049616b42d58341067a0bb41b0421b8b56086c19e4e578cd2184272ac5ab067a021410d8e538b5e16ac2d3825304ae067c1184e518cce1912727c6690bf50d4e2d58353067902160428bb89c9b16ac2d48134810b38f45c785ab1c922d0c0428ba7069e0cec16182d1059e2c4c5ba8049032e0984100820703c62d6455e86250046024c725c5cf0bc20142724c5ab06a20cf2042ce3d171e021411a8b59046e2b7c01d8b431c9204ec03b4e4984b2017c2d58341067a0b3c1a18b75012e38c40258e478302185c722c5cf0bf2022a721c1e31c83182c330862a9c7f039402887698c0a199c2f046038cd2180a042c0850ed138ee1a88bb88ed316ac19e467b85e60b7a042c08504370d3c5dc4085868638f45c785ab0ed2169c3dd821b0cf6017c0428ba706820bb45f58e2b17b638ec589842f0f3538f62d585a7045938ee2d68ba706c2025407a8abc9c4302640508e209c7318340cb81e30bba18b271bc62d011617743004e358b5616a471740859c622d0c0428b2902da2c4c5dc85ab05a20d4419d40859c622d0c04280810b5616a409a814d0276053c57a8adf004e019c2f785d30c7238c45a18089010216ac19e834306a609e45d34e318b5616a40b281671c6138ce0cb81e29c632c4c5948e2f815204e2716c3d7098938ae13c8e29811618dc713c6670bf1389601c80769c4707bc26f4e219c3a2ca270fc1d31bdd38762d585a90271386e2b2855d09bd32fe27d8594997b32fc65584d3197938662be84f30b2938462bc8e109c2f09b41a34e15887e1662709c3e90819384614b82ba9c1f15cc2e0859e9c1b15cc17b85a29c17068c00d4e0981a2381e2b9829906020aea702c17901a60572701c17f0691380617e8dff8aee0a6406c82ba9bfb02bc2b8459d8ae616726fdc5ab06460c94152822a9bf310e46fbc3e9081537d60078017071d06860d0819f064d37ce1938df1833e08aa6f7c57905f20ae22d2c5c30b4937b613d8deb8c4a199c31b43278b560c9a31ec6670c7937a6330860a9bcf0a6415c41a38342068c2b84de5814e0ffa6f1c5c50b4937862c485a29bbf15cc2d24ddd8b4e16ac4774ab5955e115c55a4ddb8af2074c2664dd983ba072400d4dd788f616fa6eac3bd08b5374e0d282289ba311cc2df4dcf877a117a6e6c0a7016205722acc5610ab2170c17b84510b41372e058813293a327444f1c9e31b9310ec50c49d1887e11144e84dc78b0216626e2c3f707f2006a6e1c5991b8315241574dbf84ea14f26dec29306560c4a6ddc1a503e536e623e83f108b521d66dc8845089221d26dcc43f088221226dbc2750479) (q (ReplayFast.packedGroup 6 0x14cc29884d117bd23be2d385ab11de15942ae88f30a5613744754ec997c215942ae85ab1d91392e22b8e4b012a02345cd8e9b15b13b26273831111d53b1e0238e329c97115c5f0817100ba011c2d385ab011208c45b5819f04d22d5404580231c953b1604a85d69d870d3c5d94ec185aa3a4c75c4ad1812a02345684ebf97d610bc5894ea19d422efa756cead1d613af62d485ab1d770c3c46d4eaf861e169c2d58eae9d732c3c22b8b0a9d6f18345be826517893ad62178a129d6737742e78b289d63140c1e2460d84c618326f5cdeb17653abe28188ee9d5b098c18780090016049c1df821e8baf0eb402385d69d57096412e8b7c9d530a041164ea79d4e09a41358b629d4f2dd41338bc49d4b0d1448b4ea38b522e1422b8a4086a3136c1a842c5858a154271bce3703c93a862818a449ceb16a42d58ea10656236a729c5a9122d38fe0238e3e8c77179431d4e3f804601425accb8f1d322d6212cc26304b22e4a572c01f00422b247298ae48c1b09ac5c745e9868a09f2003c0470bd2197431681e3000e000c71f45e9808e17a43068e748bbb17740f44ea18b522202725ce4b0bf13a7e5c982c71601184e73886129c9f00340458e4f0ba13a660cf8e989d3b067c129464f8c86193a74dc5a70b56091c1164e619cc2022a570c5a90b562b840728099026d3a662d385ab048a08ba74bcb8703013a562f285f09d2702840724e9187e211f422e4e8f8aca157426e4e1d9c3a02940b14e8d8b5e169c2d58e8b84620952744ce35168e044a31cc24b0c71176e32e85da9d0f003c0188163026d3a16300808a9d072c7c71a8b049cff38d458e4e7d851a0ac2724c2f305b537767248ddc9cdf0c0c1ad4e499c9239bc73e85a7113a0bcc58e4e7d9cde169c195892906062c72737c3290b4e39bc19589290b5216b42d583031cf939be71a83291cdd39f61ae8187026939be2aa85690aca15742d785a7113a0b7417182f503ee07bc54184c714ee15f45358e6b89d6165a724c5550ad2169c18a8293051a227441682e705762d1c2d58b1f1c920cf2729c5a90b5602940a981369c93169c58e82ed05f21f3a58cc28d0629173e2e78b189c770fac2a84ab5956a2a42714c5a90b4e1eec3d0879b0f0210bc1de8bcc9bdb09b402a4b47814a387257bc28d055d2b0e5618af702ca2be2570c0e50142026c5704a3f968e28fc5664bd78cca18a25d2c0e515fd2e6604a809115112d1e11d8237168d2e1e30d85e58cca1792318c04b136d03ae024808b1cda03aa02ac05502ae1cc43184ac7812e025454947318b560c0c3984ac382ce05b458a46318c6239fa51fc235158d26de01080508e630bcc19d46318b5615a42ae8e4905be0d0202ac1570c620152188cb6b09b62f3202ac157062201545b545ef8cd217ba38fce2904f519362688b7080ab0154042864589b6134c5eb43119c6a01540ab808506222c5c2698b268623021432281570622140c3268b6c86230214322850300aa136426b871f08b215441888ddc8e3f16a42d38a448c9b16a42d384571489191602a808502ae2d6c26d8b828c7300ec03b46318b56169c11682310682070431c45dd9cd618a2168c18b06c101fe025835080ab055c2b2855d09ce0154168807e8ba70ddc25f42d18b4e193410c8a7680ff015402f81570c6238d4042807f04be0b4458b819706a2189c2e98633043a173e2818b2285a316bc02a82150bba09440d781cf05a2055c318855d0aca139c71a808500fe097c7378731136e19142e7871e936f14d45ef47318b5616a42d3850312f2239c51e8a7314be048429a84bf0e620ddc03a89b68e3f2dac5578351012a37b22eec1570aba159427387b685a301540ab86310aba15942738e35010a01fc12f8e5305a2177402f8ac915822b0c1a8809702ca38da168c07f05a2025404880f515110b46729805502ae15742b284e700fe02143188e3504be177402f8ac915822b6c5cc835080ab055c318855d0aca139c71a808500fe097c1688a3f16b62e0c54f8095174a2b3400f805507562e1c5c280f9159a2c6471d85b10b52169c0af8b2f027e399439883bd0e3d39960b2813f011601a4730c5f90cce17b25d2c2d1174939661eb8b95807a01ea51fc5ab0b4e08b45ca8e5285a316b42d5833d06820b4407a83608daf00c403b46cb8d961b5c0dc87288c9b16ac47546458b5616a451f88e902421cca2e7c5b101ea03c40ae4055803e001402a81e50bc2002c2e786450739177611b87b6800b189431685cf0bba17843268004974b055c5ca8631010a01fc12f8b5b153e025471a8b191c7616ac1a082c303d22e245ccc62902e239625cac5ab0b4e08b41a0824905a208222ebc08b0bf217f42e785d70bc21924002c00500a92cc633286488c730b441054631809601345b44351832e079203fc157010a2d74318863900fe0d4473e8b79032e38d458d8b950c4e174c5988ba0972b09a40258e609663194c5cc43518c720204318808502ae2d74134804b160239f45bc8197172a2a840498b311cbe0d4458d81e3014239943154b9582ae02143188e7d172200c45ae8b790b5e15942ae8555040a137c5d28b4b098e09442698b9500f53a0610c88e8972b169c1eb8b95173612dc2818a5e9cff16b42d585690aba0b7c1b0833a9cf70da421783a08c73055c5ae80850c6239f45bc81971cf6) (ReplayFast.packedGroup 6 0x2542eb8b26800f2dac0038b0a88b3024c04a8e6715a1096612c8eab16f10c360428ddd08b2198c1868503177d0c3622c830c8cb7011c5898b8f16ea05cc1638e39159119363158e328c6716a42d58139013238d40428ddd008e01842818b5b15fe0b1c072860b0cc217fc0458093011a2cbc72f8acc88b3116404485cf1c6a16a42d58139002a3a3c31945cf810a3aca22cc0851bba16a42d385ab08b22f6c5908139002a08c45c1850317991166042811f1d4e37742d485690aba169c2d584591c6a04e41718015013208c42988093011a173c32d85031672397c56c45cf8aba159427386530c9911660428ddd0b4e16ac5948b171646173c0308e9b04622b040c8808d08b114c60428ddd008e14c402f808b0bfa19943048ac90a062dac38f8b0a9593011c589871f16e914c6023853116b62bfc03082c7011639b45d24a3d82e62c4c58588db8a062bfa38fc2c701c9196e5a18e5f15bd194e5c784db16b519365ad8aff0c930b1c44c46338ad215740f981fb05b9184672885e0861b02142d485a70b562c7c1868b7c8a6302142d485a70b562c8c5c2830d9cee04e208fc17302ee2c3c71a8b24810b047c02a811f010a024c725411f861a047c2d485a70a623a8433145fb96c6198c2d485650aba169c2738bbd09b628f2298c5ab0b52047c75d830d823e021404a85a9061a2e9c5bc808916ba14c433d8a408a63021404a830d16f2022470d430d823e021404685650aba14c447785fb01122e241868b8d09ba134475145fb810a02345648531023e16a42b2855d09ce2b0c56d442b9cae191a1a8ce751ca5065e1a28e52810b021402a811f0c22065c3088bc500ba011c319808506a20224755808b0bf619a4329811f08562eb4308c633010a0d44044811f0b5216b42d78b8f0a862e3423fc535148d0d465e2805d008e3a9c04585f90bf6199c33485e10c220d4423f8bbd178a017408f830f024e0004280c04700a111fe1a88bbd010a047c2d685af08fe14045ba447f978a3a9c23f8351170511fe31985a70b5611fa1a8cbc500ba011c753808b0bfa199431486490c9a0c3c5b183510cc5193608f8ea88c9315742b284e7023e16a456a811f0aba159427385a90c9a15742b284e7178a01740238ea7011617ec33486530c66169c2d5864908ff08c423f822c8c932e3c74984db1d4511fe0c8823308fd18ce0428055010a047c02e8047172605bc5d3826b011617ec33486110c66194c5cd864901123ab45bc4649974e047c2d685af0a03150c2d485a7148a15942ae8a470a56136626f8a4088ff0174023808b0bfa1994314811f1c56078c1618e74885b16a452340858c9202140b7871f06a62f12042c649011216ac042842d06820b0c16a805d008e2e0c5ed8265011617f43328609161110b604286490112047c186cb83032f3af45de4085861a1924044811f010a11fc216819688ff0c3432485ab06820b54044811f00ba011c57f82651616022c7578b590bf510b62d48eb4861b1924044805d008e0c3475b808b0bf619a4329864901123a4a186c6490112047c02e80471d6e022c2fd86690ca60c345be842b8cc63abc5df430d80ba011c045811f0b5216ac75d85ff0cc2196c3248089023e16a42d385ab0a0211fc46d8a45085a10ac5c2830d09b13a4e08f805d17d62e247578bdc96133a4c5844eaf86d23ac20cbc19717113aa62d485ab11b537ae21780e6978b05bc0b88bc0975b047c75e46498c920d4c5e286490b560cf41a78deb1759392e2d5833d069e0d4c5994deb8c9202142d5833d069e2d8432485ab06820b0c02e804704d2136c2eec5dd01152f160b88165167919265e28bc102e22f145b1805d008e2efc5de8ea70cc60da426d808b0bfa1994324839d075a2f0a5e2cea715b6047c2d485650aba139c5e2864d96ea19345204bc5823e16a4561816f00ba011c045811f0b5216ac75d850096b319a43294adb823e16a42b2855d0b4e16ac5ed84e711b62914520830f0a562e0c7548a4695ab2d8c561866295932d6c74d8ac89587136c52048ef95aa3a6c5be48e7811639b4073471f823a16ac0b28ac3166a0b541a04531971e3a6c56f4459808e1162280c5f90cce178471f8b58800f0b1c00342c584ba099c5ae419797d60b14132805d008e065c22cc4db1c6d047e2988beb0aca15742d385ab17ba047c0498095011a2cf45d08adb06a62f0474d8b890a060c3c5e984dd17d21344473421f96da2fac2b2855d0b4e16ac5e984e709b6239a08fc53117ba047c10f8bc0858b2db46f58156843f14c402a85ab1d860cf208fc53117d6047c0448eaf1711047e2988beb00ba05bc023826b011617ec334863316da047c5c48503061e065c10f411f8a622db45f5805d02de011c135808b08b2047c5d082c50a6a2fa226cc5010aa1135e2c38550858b09ac04585fd0cca18a42d385ab0e3e08cc11781911c6e078c26c84d70589047e2fd86690ba217e433385ed0a62017402385a70b563a6c116823115b608cc0c8801f0c02019c1dc811f0019198e0428bc48c03007c035453188ae2f847258b8504ca05c402e80470a62022c049809516722e6c1a98bbf061e2f342d58e8f17be1344475453188ae2f847258b8504ca05c402385ab0bfa199430486290a622efc1a082c31d8e3b045b545318c0219743318be104ca0c3c5e68be111de))) (q (q (ReplayFast.packedGroup 6 0xac0f1800d0bb618b21a9c5a90b5604e40528e4d027605cc1628e3501f60d4c04b83451c8d0d4e07d8b5d15d22d2c74f81931c86055a187ce3515f22c0457d8169012e0d147158233046a38f457f41e9800e2a9c550826704ba07a2133c0611c9a053409d8e5f1c6a001c5508a8f17322a24545825d009205cc01382671cc2019a133c007046608dc71e8a9e83d338d40038aa1158e2a3c5498173068a001c71a8a8f00920184726813b1c8d055e04d80e4810b001c04281fb03fa2a92042c0551c6a001c2b4855d05c602140ab85a90b5604e400a83531c9a053472f811d1bba38d42d885550aca16bc2b3830f0622080c74684c7085a043420e81e908b20f6c1338b0b15b22d545ee82391c51116600b800f072510b60c38e4c861f081c18743538b4e16ac1184197832e2c0a188c00715490c3e0038aaf153e140c55e4085800e055c02a85a70b5639e4042424984920d42042c5550b5a015471a85690aba0b8c04282070b3e0d747538311168e04545d78e35023a37742d885550ace236c133819716c20f8c187816307ae1084229434f9ce62ee2188c085040e2ebc5a38e35023a37742d888db04ce065c5b0830f02c601d4143430f82e638d407d8ae10c16198432681e8806700cc2d885a90b563a1a133c35111b60ef443282c716b6140c5ba4249877a2c0c4328197858e2d8207dc04900962bf2042c11d1bba38d400385a915362abc5498a8f0096099c0308169058e2af42818a9f1c7a3a6474d8233152e2a24047802900d60ef44404055800e01540428a9103fe2c72042c055000e03ec02a80890b5e065c124808503fe07e41288baf061e16a42d58b911766115c3b082351699021602a80890109092602a8089000e2a7c0ff8b7a832f01540fe800703f62a9207dcaa703fe2ea202ac05501f6001c548810b1639015602a80fb163e2c5c1628b1b162a025c591806102d2012c04585f90cce18dc2f48b290a6a2c9a07dc0fb00aa198c5c98b630aca15742d685af0a86137c1888bc281f7015407d8be117362dac2b2855d0b5a16bc21640fb81f601541248197069e2db42b2855d0b5a16bc2a184df06a50d3e2b2855d0b5a16bc1a74249800e2af41248bea885b150c26f831117bd0d3e2a184df069d0d4e5f483118a6a0c421a7c5a90b4e115c2168a450a5629020cbcba108ae2e9c5ae85a90aca157433d84d881f716b402a835f058a03ec5b58b9b1672012c1a28097167205bc02e85a90b56022c48b88a90bf204843338617030103ee02a834f0b5a01541af835308b2065c07d8b6c88b316b42d485af16862cf422b854308fe2d020cbc5ad06be065c2d6835f01f60d142b2855d09ce2f4c26d8924832f2fac22b819686a7001c2d48a93156a3a921a7c5ad06be001c55080fb1741079602581e481f715a42ae80fa843f17fc04540fb88ae087c1a880fb05c5092622b810b043f15a42ae85ad05b60d6c1a84085800e2ad475e8a9e80ab02140038054810b021410a821f11de3a645a7802916c6012c3318bbf00ba16ac2d3823103222ef41b484db04922c14050800d0ba219a43238e7b178109260038aa7010a16ac2d3824904610c462698a7a861b0fc46ea421f8ad215741a782e30aca139c10f8b6b16162f841888648843f16ac04285a7045a15741a7856905c60d4c10f830c86a715742b284e70b520d4c5ba8b6916da2dc422b84d110fd0d4e2d4835310fe21cc3228ebf17b50d4e22b8beb0c8a22621a7c5ab010a169c11882490aba159427380070b522a6c55e8aad156a2b0a186c27f06a1092600a85690aba081c16d80ee80d73984035421f88ae3ae41638b6c82af055c55341e996b62bfc16385650aba2e0c27386531131055e1038ba8810b3acc0428157177e0c3c764415782ae2f045f5830f0a06087a0abc4571d7a09242fd4085800e2a7c1038b7a80ab2a441038b1c800f001c02a85ab06820b3c04481570b9e001c02783531d1101560428055000d021600380850ad215742d5833d06820d3c73f82de800f001c5df8085000e37740f48b6301122df4124c5030cc507a604280071d0607a40ba8bc083d30c340038b93010a2c7c2d485ab0272029457684590c62178433385f904b60184023808a800f02146ee80070112173c71a8a3d000e02242e785a90b5604e4052830d08b2183402381e915e22e14010805f1c4107a600380890b9e16a42d58139014a0c3422c860d008e018404580851bba022402385f90cce17840f48503136e2b9a0f4c5f90cce17840238af4800f021408f830d0a623a9c2eb84591c6a001c753830d0a62175c71a85690aba0b8c3198e3d00c216a42d581390132116471a8047011617e42fe86670cca17843048ac90cb607a4572805083d30184023808b0bfa199431485f90cce18dc2f68233010a377413d8e2b0a5639d471b81e9077a000c0c982c700d62bec1248abe8cb7011c580871f16b918ce2d485ab0272026471a86330cb5175e0428b208a630c340428ddd0a6202242e78e3508b228f430685cf0b5216ac09c80991c6a02146ee80470bae018404585fd0cca182446d8ac10a063afc0734ac1808e37ac5c448db91b62c4a2ebc047170a2c2c5ee805f085e239a298c085023e0c3475385d70b5216ac09c8099002a38d422c85a70b5608c429845d7810a2ca45918b17023e136c03080851636) (ReplayFast.packedGroup 6 0x15142a58430964308641894b1f835206ac2b84b1d8142239a58dc0611c892c5e06a82c0962b091c03d4b13848a2c3e0cf822892f713e427a897a92e713bc27984eb12e52c2e1f5845c9613126c25e4b058086177a581c275068d239e02488e68c2705b4091861301cd2c06021801a95ff16342b8427b89a20e7210dc21b04f52bf605480ee95f701941e84af986520854124424d849a01ea57ac339053e0922578c47b00ea058a576c45109892bae0c6847109292ba61f4843708192b9e24c855095cb126425d4ae388a22b8623a849495bf09fc1b04adb85fe0aea56cc30508cd2b561808ad381a20aea568c1cb05712b3606c82fb05752b262e285be958f11c42df4ac388e20d42560c0a502612afe1b8840a957b15ac2104ab987d210e42064ab58b8216fa557c05b00be2ab60dc8240872b153425e438d871a004c1ca4aa78b3a157c2324aa58ada0efa550c46b07ea107254fc3f506492a6e0ec82be952f04b40b04a938b920a142a14a91888a1662547c1d305812a2e2e385be951315ac232842100860dac1c74a3f852e0af251ec385077d26de112832691df10ec20648db89460b8a454c46d084521ee237812d085921ce253801a906b017403086348ed3153c18b47618b920a141b0471f881a19ee2a385988cd3151425c466781ba0c92332c4a7094a006a331c3f5084519862bf85988cbf10d42cc465d886a196e069841c8cb309d411f465781760522329c371079d194611284628c9b08941244649851a0c5a323c06100b60f32322c06100be18da321c2f90581190602e805b028f05fc0a346378936142a31ac3eb08bd18ce18e83408c6300f403c46058bde191a0abc0270092023c31681570c0a17b2316c14300cd18a625482e28c4b11d40b14025804a0e9c311c39d0c22014a310c03100f1187629383da8bd3019c2f481828c2f119c262818e834715c40d1801b094a077a2eec5170bb9183609881350162108a04cc4b10131182e23c85be80d701ac6ac46098b460e3a1abc3570b7d174612685d08c03157c16245ff852e0ae22fec51908c517ee25184208a83150429f85be8bf3126425e45db811a176a170c4770b7d087614f8326837f065410e82e1037d17d61b2839a8be3028c07745e98bde18622efc5a30725014600f813f00a1177625184628bb7007c28045d981ce37a426645d7851a0c4a2eac293062917461ec807a8b9f146c12845b180ce17c42d2c5e50a01168e1b6836b0ae1131e04a80210a021da426345a185160aba288c5c11bbd0b86288863485b30b642b182e08b3f012c2ee4567811e39922aac0611d89001602680048a63059c713415782ce055a289c05b0c01015e023805680a7011c029412380ba048a0f1c04b03c501b602d806c843b017c10e412580ba0492093c05d024d0e76026839c80cf016c03343c380c20f0a1cdc04d07350e8602683a0873f01341cf41e78096079a073c04901cd03a602480e8878301841e0406980b601a21e2c0610789132e33284ca8a231994311450f8cce19421f9c64307e51436321865e89cf198430e44c98cd2132226cc6690c410fce32c83f2801b177c00644cd8bb20032265c5d5001913262e8800c80a3024c0238050898f02840248e62898b15cc2d2447f8ae63782233c5731bc511962ba84c6857b15e415e42bf8af20afa191c5ab064510762bb841c88c7169c28844618b52118a216c5a908c9108e2d48460884315d4262441f8aea133220dc57509910efe2ba84ca86bf15dc21143538aee107a1a8c57708350c962bb84208643169c287430f8b4e144a171c5a70a190aee2bc82ba858315e416042b98af20ae2162c5730b3d099e2b985a284b715cc2d042598b560c92124c5ab064107a62d48466832f15e46f34007800e2a8208fc007157103ee29185be81cb12941b740519d2e014204cc4af0035022e29382508113197432040858b6e0d6a035cd13058e32ba02ac6430cad00ce0f48baf006607a45d4403380660154726814d1cbe018408e85690aba38d40f482dd1bba16b4042835b04ce0d441de808b01120964581804902e602640fc8a3f169a2bac569802b012201aa04cc08503d22e42045c055023a15a42ae8e3503d20b742d680850066099c2d485ab027202647268e5f00c2155407d8197058a043408f85a103122c0c072860b0cc217fc045824901222b4a124cba1173e109c43a887a806707a45d48055010a07a41888061006602240fc8259049209645c88b3302e6012404b83451c4a38aa124c0611c6a3974187403380aa15a42ae8e3503d20b742d6808506b60c441a98e35023a377412480330b6215542d485690aca16bc2d58e4d027200540528163057601d471681de83d3021402a8e35000e07a45578bbf17362c2c0ff8205058a01245b58b55058e064c0f1862d0cba17d412d8e5f1c9a2b6409d805b012208ec014806684b7015404281e9000e2abc0ff8b6b040a2d540c98bbf058a38d45858049058e078c31286670c6e15a42ae82e3173604746ee85ad0b560d7c59c8097068a20d413c8219046638f45c241e983d207fc102810b1c6a03ec08e83531d062d8c59a8b9317862d3c0b380970326096c0308e3709aa2ef21a9c5ad06be38d42b4855d05c6018408e8ddd06a20efc71a80fb058a0c3c2d485ab027202640528353165a2cac57182c70326)) (q (ReplayFast.packedGroup 6 0x51e0bf83270492047419481470696018c13682529e9f0dec7a6c0bb1d653d2e2bf89149e9306bc1574f478426188412b4eb39d66103a7a2c37b08211c7e05d871e9e870fa45aa4f41839e094279fc28b1e7b0fc42a84a0987d2282279dc8811b8e29223e4cdc70f913ce602e805b0cad20d635288350d653cde179820a9e6b032c00d4f338b2a3cc62bf858110f93c0e0bf8f029e5f162c7064f2d89ea13dc4c1466788ee0e1c3334f2b889e1072794c44d09293c9e2248441142d3c9621f8dc69e4711246e34f21931229ec2768a6e9e3f061c5784f1d816a39f278dc4450b353c662b985c30b7d3c5e2a782ae9e2b0a0412b4f1383de1382788c12901860582507c3e9141d3a86750850a9dc306ac7704f0f89f6165a786c43b088e2552785c4450876285a6e4c4451b913c261b884209e0f0b74782c0a902653c0e23e84869e0313d42cd4eff98ae165a77ecdb914613bee2508ef4829705fc0a54ef9893213a425c4ef787d6390a77ac58909b93bce21f844912793bc66dc89d49ddf02ec0a548ef87d223ba55ac573156900160028118959315cc5644eed8a5627e270ac57f1c293bae0cf83be9dd315fc4084ee786f237e2772c27f04ad3b8e05d8b329dc3067c2324edf88761982477c0bb11dd3b76221843712a93b6e05d8b409db302ec2064ed783b60efa76ac54b08153b4e0d782b49da302ec1584a4b89e6292a767c0bb05693b3617782d89d97073c20f4ec9888611144ba4ec786f22c22762c1cf08c93b0e27b8bc49d8305fc0a24ebf887a273a75ec3e91c853aee05280e292b3110c222843712b13ae605d84109d6f10d42084eb5881a3ace2a782b09d6316043ea4eaf9b8e1f52756c443088a1faa755c3e916f117a604785e89c8b13ac7224c6380b6318a754c3771751391e04981829b4b146c7234c5d9b4a3172093c171024d2b8e0c48ae292f713ac4bd46138142184a316c0270c5939ee0268e7a9d3f11bc74f469d88d61a72715c0271c552e261838b889d4f13a45724a8f85f22a3a289c08d0a252c8e02e80611645236e28b88da9d4b03445df4ea38076077a750c54b08bd3a7e09684609d37017402f86489d3312742854e9781a60c92322c6450d213a4e2bf8594955f02d415a469d825a3982322c6470c8a148c34f46458d7a2abc322851b0a4e1a72322c6770a32191233cc29f05b5191632286789d1f05e413683608d3b191434e4e8d8b123a2618482c49d0f16245b54e838ada138a73fc4a30a2e11926bbc56f05bd17c614c8322800b17c408d40038006001269acd771b06140c69a4e7986f62c2273bc471083939d627b84f109f6298a739c24b050d39b64bf852b1309399e25084dc848b0c9c1228df29ccb1f944a180bb0df1398e4fb837b137525f627484f709ea25f24b9c97512e625ba2d8c01f0b6139861fa842c9cbf12b400d4e5d834a08aa2d8c08d0b610c062e083010589394e28c84af05c530be23a85c7185d392e0ce81f29c8f08941284e458afa165a721c28b0aa1320e26d8c829c7311dc192448f891a123a71bc167012e239a71ac175085e039a719c2750699367e1bc84391b3d38b61d98bc68b4b169430d4e2b8286023c0344e298ad60c92606c477070a302e55e83249813302c60483a51819389e28e8bac9c4b043c0b141e38326078a710c2191b79123e24785be9c37386c60a83b11ac5386e1d583a3182536860bf848a98530ea41d78c2898bb31746cf83b51b4131761d88c5c9bd736945e783b1178d36961d383ad07563692665c1b9056901fe130807e986b30c41d18c2c985f14842df4c2b985e30ac1d28c3498bb0ecc6d54c578a920ac20cdc19b03321542600c4a108c9159e02e856689cb17245ef44e189ca157c2704bf9803e38825fbcbf71996050462e4bf7828604f462b4b1d80ba05b412f8b1c97e70da41e04bf187d6102a311c62317f22fbc09f8bf68c47188c5f981411801188e0a1813d17e1002e0dc84be8007002c00186229b6b0a2c5bc4db18a3a1082695c58b05e22da2694c5250b7d00961b280249a4f36c46948d2709a234aa6d8cdb51b5e134c6d84db589aa136c6da4de785160fa426b4de388de16fa6f0c52503b232be55282b883cb12842714005800a0792644c29f0645320e13481e498c7097c0488e54824f115c0934beb815a03ba5f4c2ef06b92f86090845c97bf16ac2df4bdd8b9616fa5edc3f707212f4e2c58bcd85ea096a5e2c3791787126c25c4bc18a8e10325dfc2e91c212ef61bb84f909712ee625d85450b2d2ece2a5840709792ebe0af815d007201ea5d6c4a108412ea62768ba7893212e25d2c29d019a0afa283c52b093a141a5d0c44d15412e7e01e807c9737301c6878b99874e34425c9cd0b1a26140c68d4b918b122da25c7c0b505652e360e582c097131714227825a970b34d463982371aa12e0e2288ad896fb06e411e4b798b0a12742a84b758476318a028c16500a12dc62c482c496db0da47274b6b86062da62e282c496c7114412d4b5d831a0d825adc18d06b92d561bd840a969f14742df4b4d877a36e25a5cc89190604fc6224b4781a605825a1c5810b2d2d0614582b0967b02d40b04b3983722bda1dcc3b91c9d2cd624d84ba9667111438f4b2f877a142a594c29316512cb61018360965715e42df4b2982420c52593c18902bd2c961f5840c8863) (ReplayFast.packedGroup 6 0x41864d7837512d941661c0905908c9417e22489de80e311ec291807107120f6a7c7c8890886214a484c56d094e3fca47bc8f712111fae7c787eb103a110c4024f8fa0be3ab67568f8ea0bf1f8c22387fc91ef112447b505790ce111c4245055a0ae2564779905498af00541ff8c56a0b73ebc1245057a0b6254482b505d95fa0452817cee1205d416e4e589e5088225027ebcfd7208d41660e2902e9faf0e241c0902f094e148c7eb505792d610e450d505593a610f44a550538b0215f444c504788f6148c1ed8071084240e625384a5205d197e8238e0920720e1434e865f103e40ec23c80d3091205e4828cb9502c5411e81c838b0706411c14c80df057e072481750478d3a411a827c06307a1411e32f9047103d413623c80d320972e540b050499fe63b841935047a08a40ec2425045a08a112421e880ea08b1fac821c43f0fbd410624e852b0a1140fe23e880ea077205c23e8810a073034c23c83250ad6106c808c1d5202140de27d87e6a0633ebc191502f9f5e405600d901382523fca7f6c5b508c93ebe15282a70035197e34e865e98af15d42d582a5094e15c232fc65f08f2315c1b883851f5e26a44b08a1307a210f4031903709153ebe7f69013070a0dc47d7847d07e210f46ea893aa027261421e8a2c9fdb0dc480a8e051f5f3f841c289a298af315c8188faf14923e4e23c8f929f5f11e48098fed202a38144d183bd1f5e16d45198a310a0e28a425085890836137c0fb82c49c0b11e423e8e91090e04747024fed88f216ac77589c715063e861de8fa09f5f11e47f54c57a0723fb41b8838507163cec62b8f3b205e291c7d78960a05f3cec1c283711fc2271449d8faf89f6166a79dc43f0892256a62bc4790b22315c81d903f1f5e40bc79d503f877a0f3c0318161207b04742cc854708bd40ee28e903b1eca370a7f6d039206240f481f8fed0b3140fe81e866113460ef423c848b079a05e40318c5702c540c6291847907b601c42919030a07b11e4809503b9faa166281cca452006405680a8484a06f05e40698162a06b1634819c1ef03c93fa621a835e8cbf295c51a865f06e20e144d78fe1877a0f2a605c57f1f31197e52b8a3508f216ac32f8a5d143a0fc47758a5b181626bc1de845f0a0e047452a84a1083606bc6f98289055d3bae28e8ab48cbf295c51a84791fd2296c32f89af077a141c52a84a11dd53dd62c68f749dd7295c7f083e70ade373c08e8df30835197e2c884790a4640b42e68eeb1116160432f4fe988f214747138fe914a940c621084790ad6129c2528f3506493e2e7a4841a9817148c23c83db1f16054c6054f8b88423e2c20f4c0b8a46302a775ceeb15e93b4e05a8ed2a05f0a7c2ba85ab094216342b88dc503e2138a816c5750a463ed27f1c2151fc53bf677e8a46a003162c14f82491cba4002804c523070a2eb27c9c44f20112cf613a8f9284830acc1208063167940ae05a902982f20572813c4090b35409649a8a6aa0473b84115502184ea13ec29e501f92521eec13a898514ee13c429e4f8d84ea3e3280ec1af0835406e13a853aa033128420d501784760ad280ac47d1459299e53384f509f625c2533ca6709f22602809c435201140460e28dc4a01f15fc2cb500d870a402e2918420910b3db4442500981a60d7a803c44f15b140162908bdea00710fc2248954a0030bdc33c4fff83fa13827fec1b91f953fee21a84869f633ec431b4ff983721f0274bc4791d2d3fde72e82489feb129c2104ff384560c9a7f8cdc70f853fbe6e3889289cb15dc28f847709c93fb62bf8a129fd7034c6054fe98afa197a7f3c57d0afe28a232fcabd0cbd3f9621a85949fc70ca412c4fe186a20c9421a8c57816a315a7efc56d04913f762208a149f970acc7e584bc9fb70dc45e1465f8cbe0d427ecc4a71faf07142324c5798ae16627eac57d13793f4e25381c708c93f461b88b089f9f0bcc7b04fcd9b86166c0dc84f90ef93f2e1b880b506492e3e1458b8e9f9310d46d04fc79682371c05a843508393f1601f83249f8717047444fc18ae616ac14f858b0ae13bae775822a9f7f0fc43c14f7f84da3dfa7dec3f113a53eee1bb84b89f730fac1f48a109b6b21946da89bc9f6f126c7218754926b0dec1bc89349dd7129c7754395872a0aba7d4c82d0f762a0c7d48a569f6b16ac6eb4fb380860e4a7d8c11d042a0c9a7d7cf5114813eb61ba8fab88862fc27b0c1ef1ec13ea62228fa78372370a7d2c47d14493e8e0dc8b349f4336e45194f9f8aa6155c26e4f9d8ac615b426e4f9b8a9e0aca178c29f15ea0ce42c582f11cba0b6a7ccc4410b313e5e21a848a9f270d347c9824290e7107c232838910e53e561948e169f27050c15a4f91850a0d6a7c7c43f0ff13e360bf834c8def111437b4f8b8ada37ca7c4c58d05bd3e1e0d784649f0b110c21b895a92a310ec22389509c4716347114f8383723b3a7c0c5c11ef13dfe0bc834c8f9b371c3e64f7d888e371a7bdc4f917893de62c58f7785ea0b127bac1ef1c913dce0dc82ae9cd716147354f71837217e27b7c03b00f93db60dc85a09ed710245844f698ac62daa7b3c37b0c6e0f3c11c8e789ecb06bc6004f63853e0ce41914f618b1a19e27afc06507993d760dc8e789eb701941204f5980ca0f3a7abc28b1e913d5614082509ea709b41284f518afa16627a0c2811e81)))) (q (q (ReplayFast.packedGroup 6 0x1eea35bc5ab08f637642b986b7053e162c17b83271be6216c72e80d3050e0b7c0ae80f504111ade41f8f1705161adc1a44f1791421d7c13a81b9069605e44e2c24300c6057a41fc83f122e24544e289289e13126c2a847d990621f643a4881104ea3bf40b0815d00c605e432c8fe306953bf605a80d315d2201a6ecc51f156936d678b845c940f126c28449d7886e37da4e5c4ed15c9271624d890985160fc426b485b8b563fcc193801500320ffc58f481d86f62fc2404c37b1785048e74f81228ff737cc06882be8fc30bf40cb467b85ce0aea32fc2990c2b0bf4569417186e205460e9841a8247054409182991c3e05440b881230532148c82481290a0e40e42108465070237620b8c65f02e2279c0b881510c2905c632f8151024605c4502894d0892371c752887082e305440918171149225842248dc71d4a22020b8c65f02a2048c14c850720e619ec28e811d02e2110c81c8f0917e119ee14c9073023a19ec524891712c21e848108a468cf705c47d68907138e2714810878082e319ec49d415182a205c4038904707021f8440f817100e2411c1c087e102a2197c403817100e2411c1c087e106e2054440b8fab02a21fb23f0c523205e0a6419381291bb221ca0b8c17102a238243fb417182a2197c70481708cf741b4484450781b6077415f4171903e05c43f68fad100d05c63fd87e106ea37e440441518cbe0aac33d85070b8a40b40a8812d1ed241ca0a8c85b0cbe0aac33d850702e205442e2902d1396047440e49cb9eee41fc4ec49099f5a26120a8c65f055619ec28385c5205a2074155867b0a0e16ac4848eeb02a226f618287609213047432f82ab0cf6141c2e2902d10b624247438f24921341b47d0896090b7197c155867b0a0e171481689c10b8a40b47438d2b133226a41f58db4903b2424839828905620abc05a81af08ca106c2de904a902b00f40b045079d3e05c433d865f1f16216c28384a10b12272c40e8815110216840d784650b6a3a2240ac4a1102a26f41de83cb1b720dc420d81af0b4221f24dec865120e1e0413a8a07023a3f5a40ac9c5077a3bf2283c85b1f1605c433d865f102a275c792901f07d6141c53d89bd0f6e249444c906d04ea04744848a068a0f40ac1458506a0572de4283c8a10a0e21924ebc65f13ae04747eb901f948e29043d089170a56406a40ac81500e2411c1c08faf0a4601c48178e0d867e092240ac85b1f1619ec823837100e2148c32f881513ba40e480f48159c1a2fc42c588149c1b27e4501894d09e2383280fc58b08423f041b883e7102a102a42dc67b0a3a170442d858918020b1475ec4a103ee138a42dc5ab0cf63bac23d8f8b02e2197c7c0885b023a3f5c52089dd1102284c24e85851d793f5e74889a320da27527d0c3751bf2284a7c5c1710cbe3e8440e8f8a939719ec40e84a11f82162432f89cb15112076250852300e220727d0cfa1203e2a027d0c85b023a29147488a2c9f1727fc4e08f77930a3eb45224f25933227744fc8a030a0f0ef42834e0d9c1a1e3a755c33f064538364fc8911140614ac62bc2750a710f3e11c83ce82e319ec32f817105e2279c52b888b05162dac2c48a1d1d5629520b8c171121219ec32f891d0f52216c52d8275140e222c74f89d6940f0a2c2d0834d056206bc0bc80b508ca16f40ae49d7853e162c7f9801918ad263e139826f043d216e484851d209211941448f4882e319ec32f811d025a05c42e2902d14ae216c08e898e82e304b408e865f02e2295c4c7885a939716d47bb498f935e41b451a485b93ae263c6e783f1139505c633d85ab0a4611ec55a817114ae296c09680710a46047448e87a9146a09d481c86350a76140c7c38db6903b41645d64815886a38323e8c7c71e4a1fe235bd02b056119ee74f812283370dd46fc41238246066c40a865f0ff63b7c404419b8cbe048c0cd88051fae1fd440e83eb105640fc6ea46139b8e1f420cdc1230cbe066c40384450c260a7c75746138cbe3f5c0919075100d066e32f87fd1dbe202a091cfd70246066c524449f83da138a0cdca8314ba3e844e341238246066c24f84450cf6111420583710b3215242be8a4109423e2a24fc65f13b9066e32f89d71dbe281a091cfd7093e048c222819b1b8e184c44e83bd1b7221f2309c4451b8e21920cdc44503360a7c1f58bf106e2103405a9079023a3a446e78a2c83370a7c22283eb17e20dc420680b520f2047474889a28247295c83b885b07d6373c02e813b0616420c21d86130d6e222c1458581059a0abc158819b0056048a841cdc71115216e42d90831b8d41de14f8a5707d626bc1de8dcf023a0c9c10a850b0a9a41da842c51d180141de7f98011056202d483b9048a10710ec4cd50818a3a107a778c3030235127e24f81710cbe27fc1de8ef0a0ff3a444e7449f8cbe26620b8c65f13cd048e6ea85511b9e05c424f809d024541f678b8dce8f8b371c3e2507b86ea419a832ca49138e3eb44c54615a0ca2972091c1230c2a133283ac3eb20ea2fc4206811d06e202d483cc9091be63fcc1df801120ef16f483850758c6a1fdc1de882ca0e724246f98ff3002200641c7841aa0e301ec0b0506f8efa13cc3db506d87d6373a835c01100320e3a750c3bd1d4141a627d8a02a0cf16642a3840a95ff15d42508afea0cb25b451a9061088e2fc2831c1d5083d) (q (ReplayFast.packedGroup 6 0x2a14761898a8f4b048c2e18ae28f3f0de449c46798cf228423cec49b1c8514e61f58fbe843b0fac7de41b789d214ac29c4123843a048c0db8a4e8f17127428441b7836e087409187559c2a289233dc0df0cf5197605a841c836f048c10e81b714e108763c587fb0532087440c87a5053e221210ec7fb0ade087423c865d0fa21e7a10ec7cb1002241c3c587fb053e3bf410e87850eaa1e742c083eb1f6d08763d7821c8f97241c24d878b0ff60a7c14c82890f961ff42c08efd1c76204a400c9070fa31e2c3fd829f21051e2e3fd856f0f1611e432e87fb0fa2200441f829f05121d6615781b90eb120fe40087d1036e1ee43c584790ff615bc79548018fa21fec14c81b7107e20aa3c5c7d10ff60a7c14c8907138a1114400886d1eda1e2a4e2c7fb053e241c3e889c4907f0a7c3e747d194161f4423c879f09361fec14f82890ade3ff441f843f0f35282e3cf87fb053e0a640db90451d5d1f463e8879f0ff60a7c1448f731ed220fa3e8c79f0ff60a7c14c81b71d5a282c3e84efd92521fea3cfc1b71dfa126c3fd829f1f261d743cc858712523cfc3cf4f939dfa241c23c849b0ff60a242b78ffc9dfb1fec14c8efc9ecf11e479547fb9ece1fec50e857f0b2e13e44b64e5f8956397a7c8cfd106bd3d9e0db87fb14b93c960dc84ba9c0b0fdc6ec4b4786fe0c923fdc7fb168e400c7b347fb968e3d9c224843f1c0a1fec23c876f086a06e415a8b09016a3c923accdc70eb13d9e7028fcd168d38167028615036e4112702cf670c2a1fec70288109f170bb419c83069ef70bb47bbc5c91f213dae1948f749ed310fc22287829ecf1fec34e8b471c2a284a795c1b91bcf0ad415780b50a9a0d2c1924937906624dc3e04b47836e379c30a8833120e2d1c08e81b71d2228ca792c37106bd2d1e23c83270f8208545568063168d3bf60db88329bcf241c0db869d149137660e181d1003527067b68854913b22747b6882c907f371c3af47fb920e06dc74f87fb13823ea47bd8dd9107e1fb26ecc7a110b6205a505ceaf1b8e216c3af49c18ff63a944e049c59b8e22724e0c4450b3613e44dacdc710a91fee3c787fb100e06e47798dc28ff727743fd811d1d222752483c1b70246241c53849a786061d82483c1b7120e1f0249bcf6d1145241e0db8a83036e241c32f883303722c241bc898a925315bc43d4907836e2812433c57f0b0221da330c66110ed216e0dc8ccb1ed6370a41fc4451b862fc425b859a8ea7371c3a947c99f4e1f223ecc3c30a1e17b2120c37b1cf209042084539966a14e411a8a068fab074415f47cf9b8e1f3a3d7c1b91612102415a468f89ea3e8a33ccf43134d159e28f8fb48a0b0dec1bc893686630dec1bc893085e30bac28241b785e206dc0918a4e85e306dc1788a56860f0a7c7fb867885e306dc18382f106610c1e74f81b7060e1a3c14f8a35143a26bc1f883bd0acd1a3e0db83319c120cc2183c1b71c123a7c1834655802a404a183c47b06620a7c2d58dd9123a28d43d48a1d060e0fc42b3cfb108bd0cc63d4888b1eda207a183c81f14b606e4198421d9eda219a0dbc123036e0bc410e8e090f5e289451d8a6b104a224c1f8847d05162de453285890fb22e244f842959d4e282a10ec295036e1ebc10e84790acd087617885ab060e0874347849b0caa1f547eb83eb107e1f646ea89a2907f11f422b879b1ece268a183c3070d1f291451689ff08fa1f62183c5c509361a3c32a8307030e0d8413687d507d62c2c6ea811d0fb21e6c4d181b908f627123ecc43709091f564ea890910e1135e14584d68d1f126c32a847d13aa28c4761895a8cab284c4408de713b9132e0dc8ea6852b06dc1788e09102220b43ea8295102e40ec1f88dd50fee3a4423d81871dfa0f0608e815c852b20442c3882d09361a443478455025a21ec1f3856f07ea0c9c7f98807042a064421b840b0c6e15441bd837306fa0a54265865507811ebe0db887b0ac22daa35dc2a71fe5159e5c485611e2d087623d8dd8836f3a7c09181b7043a28ec4da8a6b169a289210ec1b71d3e087470486bb0f5e159c3ec882d150206e42e085a11ef222723ecc3bd1b7220440dc8b0906ee256a3d7c5730fee268c4e0878103723a442d08b09023a21941b8829f0b163e4c42d46bb9c1206dc74f8a450f42205c4d481b916120ddc4b046b7877a3d9a282c0df0575090605a81af057d08760db8e9f1c121414120821d0f02159e3dd8b4d0f35087613a85670d6e20b451681b91d2208f42d0811d042a087444e46b7877a36e41e58f6706e23e4c4ea45678fee268c0dc8e911b6e168408e8215043a2192120ce9f1c1209043d04505920e245448b8b4d12510cc66db8503203509061988816836f09040918e9f036e04745128e9114750d2e1b884bc848306dc08e85ab08f6376474f850506960902282c79b1d221e821a5ce090696205c748881086970cc47488a2d1f4613dc4ad4331948a3e8c27b89608483291c7488a30836f090474f81231c1216ac23d8dd9078e15cc490882514de29ac3d786bb144a28ec13a847d07e2117422d81b711260a7c2c5900110b60ca40699029069506de13a85871c861684581834d0a0a06dc19885670cb1090670485ab08f6376474f87d90d6e0ca4800832304b20a2410a883f0372090278bc0d31e5520fe3af879b0f420fc42c38e430936) (ReplayFast.packedGroup 6 0x14745448575180211942b2856d0abe182482a826d0e92033c0bc87fa9e7f163427145b188a60bcc82a8c6f0b6234cc11c8cfe9e531fac2d0882a97d316645f447fb869a1fea545cfaf1515214e2ba851d1dc2236c091482b90a620aa483c38b120d2a2e23c8dc51516006a786c56d0abe23e2780c5750a812b86570892c918f171c0c488c69dfb006c09490309def06247944ded85120aea003cded000d3b862d588849d8b0e5c5194ead846a0d1a696c38307ee0c9253cc41714f133ee28e846496eb34b45ba8cfa9a9b34cc6a6823718dd38ee28e8a890e9138762b084e2918f231c2df486d90da3872712c04308411e5628e8542819f003c06787949c3b28145f88a489c33067c1174e0585320aea6adc219047933a610c8648918f38740af48ab915622c422388c6915711144554be9940a419452e4ae38136039a436c86d138d214e82b844910a51d662b7856d0eb1273e4e787c095c323d419588a2955f0ff43a44a8b913a032c53cc129016603e40ae485390862124222885294231634494857080d7228c54189c714920ef40354a0f88222812506d0550b3122ae22488aa94170b7c056857093b3086445d49cf9506086447a49c988ca15b415c49c5a0de1f02064c0c9003526963b884450ed9253e14d829d0035241e1c18906927f414c2cc4929854224a249bc77b0f4e110c3c649298546006a483c0df11ed23fe770823091f30cf416d48f7974a0afc14d801a913b11e46e2801b01961072442c475151504e609c816090db262c1ba8a0490b723d432488328b6330642d88c6e907f0344160482b9f1e21ba400c80111fe243c221891a900323dc223844511f11fee49689251c3224023e7cd5b1a9a0d1467447c988ea3c623ddc4791c4a10723cfc47b0c391e5609c815a8e9311bc211468f8946146c762467b9fce165a33cc4a30ca3146c328465f88ea2f722acc12307c6090433c87cf048210d42ac86790cbe048c23a8ea50f3e29fc796882b01a60d7c1b8800b0f7119e612085590cbe048c23a86790cf61a3c3e484350f751a3e3478a3108822622347c68f0e911dde27b8b348cf70a7c33d465f84821ddc32f87818f022a0a3bbc2410ab23a9433c87fb10011d7e80789d48cf309042ac86790f8210d43cf46798ab2197c75288331f462a1427b898a8cbf090421a879f0ab3048c1f182410246156432f86790ebe1ddc22087948ebf1f2421a84750f7519e612084350ab2197c33c875f0f9f26142208a2c8f77034c7ed835e8ebf1d240dc87cf16691d263f684411021197e2ac865f107e3a7c3dd849b0f1e1d243af87a10b023bda41fc65f0ab2090444e87fb8ff620fc27a84471f461fb241fc4470f5e1fa23fdc7fb09ea280a400c801088e10ec3b748018f0611043b647819e1a251c22089ce8eb71d6c223843b129d1d6e4e48441127d156632f87a5126d09062ac82410f02048c32ac4750b96062c24a45598eb6048c32a85590b36156427a88010b3120be2cc88198b0222823fccafd02b91f3e27c84f50f923db442847c989f213d43bc47c799da35441a28d5e8ab3048c2ac875b0cab062409185c715c115662ac8a830482156432a875b024611d44198ff91f2219542ac88331ff22aba3e2c1af161115663ad8241024611d42d58f190a5215642b783d506a1156609185c30eb62f4c2ac479f8246170c5e94559824609042e184750b563c643ad85290ab23aaa3c0c44d0245156623a8559029a12523adc123089a09023acc36f1f5d1d4e2768a788cab090414c80df05760b9c2d5812308ea15dc14c80df057e0aec32a82ff03ee37641fb83250e9f168c270858e8e9b00ec03d46798532037c15f81230caa381473b455987aa0d7a120c2410ab2048c0c589a68ab3090433c879f0ab11d0e1f58a0e8d6f371c44046798246159e2e5818b0cf1142e17c8760848315641208299053e142c14487590f9d142e2858241053e0a642ad855902461d3c2e3856712521adc6e181b90ea62fc46e3837b0e991ade3e2837b0d6e2fc43a146b78d6e1f223a7c241053e0a642ac874f1f4e371c780875a8e9f3c04309450b84820a7c14c85590e9e371c7d387c6848320bc2ac824113fe206409185c70af2159c3c087f91489090628582411d3e1e845f883790ef909062ac882f0a16090441f8bf106f2216c3f6483f8ab220bc2858e9f04823e9c40b42418246171c2bc8567048216642bf89a28a1720bc2ac850b0f1e15647d388068a17048c3c089dd0b8e15e42b3849b13320ef42858215207a0c9a3c0c12d1be61e0415c474f9b8e1d3a417c5590c2a20bc7808558905f20c47d387be903320b47d387ba9027376415c48018afe28c23fec09300a51e7e2cc859b0afe160427a88788b3b0dec3cf45598ab2167414f8299126d167609185630b8611442ce47fb9f46201a3e8c7bd037220ba3e5ca2b1e8626fa33cc33917d115663e58559140a3a7c33c881d138d1e061738eaa8ab3048c23a85ab1e3214a42ac818b137915662ac812d0f021f444ff87f9a04a2fc23e8c9a5141a3d0c4ec47818ab204b408e8e090ff61e043e8881d17e20de449747d1931a1e0c3fc81b920f91e061f88559023a048c2e187d1103a1e043fb8f6d1ef221923fdc9a90f4227747ae88168fa3373c4cc455982463fcc1938eab035615647e047cb82461e941f18a83140a))) (q (q (ReplayFast.packedGroup 6 0x2f3c5e8902496cf2d9c26984d517b12d9e5b984d116cd421e1bb8afaa10702bc09848cf90e2233c195891091ab235443e832b122917a609f85e88af715ec45d507f9bb20af283ec01100320e4a83cc285042512d625a8550a0ef3d24600507583de0842839c2e9147d41be1958b209ddf0194777506588fa12126ebc2810a8514362938dd68a13127429582190a1113f600f84fd191614342f54c5986b203d416c4bf797ee3162741cf5708c939ee2b18e82885716340f784e30ada0b6a093ce7b0856049a439c52310e50d2e1f3854b0696332279bc1ef05023cda831c1cb107d41662908ab49c5311dc1c28e291479415e1fd8422a09b061c0698af09daf14941c58ed6a0930894823c07904a93a5625381c714790a460e58250816f0a4405b82b08a273a54289503da07a2012822c18d08a540fe2ba8579207e1f9427587e6a07f15d42bc84f909e6208281ec37b0fe906660c98199055d40ee2a682aea07304b47b1461180ae18441cd5031844a2bd2318c3d70c6140be0c689a6a05716cc2dc8542a04b15cc2bb8a33204327144ea501f928613ac4a24ef1830e3bc280dc1af15ed2f46214842717a1405e23b8f90a027346465982c71abd3d4e1958dbd068e08547a9460b8aee182a800c1b917713ff611083269ff3073c7fbc52508c938fe23b838506a109e613c8e3e9feb15dc2d4846b0b7d3fb6226835e9fd711a423a81329c7700c403d4c8d80820d4247fc52511fd314e2548e3a8b4b32342d28c529fc7148c20f4cc988f20c92662c2e70bfd32360a18c52991702340294c8785da07bc1054c5b88ee0d7a62acc55028204f462d4c5598aa050c6644c5998b2311a642cc85027e322a62ccc8d027e321a629cc59027a314a2d2c1411989039e05080e6830b16940c24fdf88aa04ca7ebcb1f045109e631d8278994705a4651439d86d20e727e9c5810afe21127e8c00f002e0e42575c44d15d53f361eb86209f7f14942104fbd8df613dc39947598eb20922166c51d1525012e024804b05993ede06c82c09f63061c4d34fad8086077a7d5c2ff03a60ae47d4c5630ada3fb41624fa185fa3e827d3c94f0036031415d4fa18a3a074c7ec8ddb08ca0af41b68041018a006a164c2c9059a05cc0734f938b5211bc55a4f918b4e146456442f1852e0bc27b9c10d04253da625484de9cdf0a142e48e6e85cb0b947084f5d85ca17fa7a0d0310152006a794c4db09a635ca0acc1590b7d0e6e1b4839a835708b411481ab05c539862358e60865b0cb41a34f178952194232dc4790cb53c360908e909e1734442178d169e0315b42af82de9def0a4c19582c8850714842e482830a853abe2928e29077d39a632882251fbd38ee28a84628f3f01d43cf4dfd88f23c5a6a6c5251d9528f62918a3c8c5b023c3164d338a4a3f4a5b1c58b0b860bdc5b143b980c20ee2637c0491cd12bae2e58aea9857059c5714a8b9dc2048a544d017069923fe0e78c0091f303bc14e82ba90b7113473b48539e16251c22489e080d7147403581d305fa27223a7cc5d1855182607682de8af70cac1a3406b87be01aa1c4c51d0712418a035c51d1fb215d403581cf05023d0420f846504ae15942b6855f094a128c01e8609151623fa20bc4a507061082209ca33131610e450241a3883e1194252838e819f11e477b406b8a3a3f642ba851d019e11e403585430b5a22146e28413083e1084192856d0abe032c0d14413819e22141c1889d00d6033c1c188530aea147423c88db0a8616b4442807b086a104c20b907102c6047408687bb042613043a7857b0b32216a442c51d0716418a035c51d00d6300410182010622033c23c8f008b63129c0e281eb054206b2035c51d10a60a1403585b1083e10840fa82011e1916c6035885311b608b4067838b07060a1428e8929067a16c41c1838b00360bcc07682d903ea11943fdc56d0abe0b722d8c4a7038a0aa60f581ac80d7033c23c851d1fd6033c1c185b1038a07540358435113901ae06785b103aa01ec10081f50406214c46d822d00d6104c3fd406b91b615d414285b1038a080c10083110982163c0fa8853067615c43a482a9015624fc035474fa09a006c6e28dfc8b63033c28e841f08ca2e542b584a703e61d3a087c10f0b611d3e23c80d3083a1eec0b185b1821a083a067c51d019e2214429857515123fd4831841f084212942d885650e9e157c2b682f3034603b419e82dc8b6306bc2d885c70a85221628e80cf083e08040fa82850842157c2b6885311f214740679063083e10842528565035e3fd42ba88850b633ca42d84be982b62bf408945b18b622abc00d485b939e216a4e2c447118f10ec4ad486d83161892067c5750a3a033c72c8475118d16c64368dc31d5d033e06790350b62214c46d8b9517d2071411882f320aa114c6a689c51af52fa628e85430b5a15d4232856d0abe182401b82f3042516c6067885311b62e5411685b1040607d4100845320aa1fee6bd8d6f1a6631bc60c8d15075a13540468261000516c628e813b0aea11942b2856d0abe182401b85b0819f37d428e8a8910a615d4067874f06761fec26081c5055200cc2b8857b20aa38ec5f447fb8aea147460084650aca15b42af84a70c1200dc0f9820c8e9f17242a140cf9bea214c2ba80cf03aa071410181f504020e3c15483110e9d033e4298b95050a) (ReplayFast.packedGroup 6 0x1b9400d80d90c86010c1b88acd0ade0bec6ff8b470706230c458876515f61b9a372c0d90c86010c1b881d705f637fc566856317120a742b790dd0dca1d9c00d8b471162231457d86ea8dcb036432182fb1bfe1b94460843f1159230617d8dff01b2190c7088acd0dca20dc2c0859509d63e7445a48b181b20bec708847920e2061c0b18afd212d1b961b881af12f5075e17d8dff01b22b342b18b890c8606bc14e90dd11be075c02188b100360e0c46e84f906e212fa0ebc2fb1bfe2b342b780d9053a190c2b18b8911be22c40eb801b168e23040d786e51bc223743b1c37712f51b9617d8dff01b2190c566856f0ac62e2446f88b103ae433c14e8cc90dca16f400d8b4711821d8c03e8065187e105c46e4c3f89f20ddc63f41d7987e07740eb80430076230446e876319920ddc372806518d1437614d8acc981b148c6064bcd8b162f3286dc47906bd436629585369a8336746c985031a813cb647884f71171299e5338a691e5a29fa86bc57720aa2f9286ac45320aa35ea4f1c9e314b1317e11a8c5ea1a7148c6004ca585c63292632c05f00b6018463250d188e20d7a867cdc5064937961bd83d09b1b363421784271b1536366c684291b29331e8588352826b04d40594ca59c62094a651c5a90ae227461fe89d09943062423a815c93a30fec00d4415882a3792111c9d114b228bc21b8a0082e70e5c5fb416f94b62a144188ee3140505b628d84b10446118a0b2c16502da059c0b98cc682cb32840b2816f194932866518ca0a10704bc1fe80b286370c6c84146ed926626441bc89b08dc71b8c37650cd88fa256a170c57705c1432e22384450ee11e0e22084470f05432682a8cb29e53360c7948d18a18f10e451950c5895e0c3a78ec0210126140265bc425084e32da154c22309620aa273bc44d1e3a39da861c3291c05430605a824f00c605225dec4f9177942fe0e78281210242f63188256a1771c4c2238700996700246bd46f18382073400d46e38dc61bc25b9cdf516e505160a28a04994f32cc65384b7195942e619585d48dc70cac37150b786ea110c208848b02860f42720c1cf2101156e08e842c8627158c2ad85690ade392a073c5d50626039c720807ea16b02ac07750b38ada158c71884de826304c421640af815e04da2c3c587114542c606380d7003502460bb80909e6b425479a50af8a2a0b8a853c56b1c3915662598558848312cc120506388e2429a5a3c477168d3f3617e90629917007c645466388d6198a705c14d189d17ee28b85fa94171454314490f8546282a3ddc5211d15196e06987ba8723243c1084335807e382a073c16d01cd086e01b8fcd07ae39640e78391071a0dac32d409184d60cd2033c0910436019a6bbc5611aed42b621d8df6977b16542a28bbca15713ac4bc4f35a156048a333c523070a105c6d8856b094e33243338f34979b113c5e650ab8a4e3ed25a7c575169d3af62c48ebd180107c60f881aca153170c16250a788961072852c44d0cb50f0605a83c0947b128451e50a388a20c242624bdf8a4e2f7a694c5751a512b1e2bb8ac6a1430e147134145817605125fcca7d150a14ac541408d80b6011c0468bf885d30ba47d380d51c21427e03282429657172c595509d88ee0d4284dc22703590bae17585fea1330ae42b1825aa12f38ec08950958a323ed20c9c517032540ee81d84baa1270de420850919316423e4b6843f12b5423627b84f513151416282894906ee2652845c167030542262e08dd6a0ff018c11b8b74a0d7005400c906b10e60e4a78ac0410bbd39d619589009ba3057c01c815c96db01845b64c8385fa31be23880d9083a15bc1fb83f920fd314633281d9077d313e0528132954b00e403c441985d6384215fc1d90b7a106455282be8013002473a875309f213cc53047539cea1d4c5364c4d8a320b8a3a9c4b31cea1d4a625c0190451312617e883e988f146c1128254988b147c2e38dd0958f171c5634c438a42073478a4c41883615b415f4c3f870e38e215ec29705d2035415e4c3d807e00d408b4c3b839633125f7c5b506b52f6623e8a30969715842b782dc91ef13a429b441987060e2c20c88f6963714ac2788536877f14941df4b0185163d2473f498788763d0a3fcc7f9022525ee27c84be92e7075c07082be8c5716dc2da855580ee0f6a1cfc5ab0c1509a62b6855f05b5015e2db8162801325cc4bd897d130d000e28c8628800331246238c4d189e00040048bef18a2134412f839f0aa900066218c4f0c5600042698c50800318ac628826900122fbc0008c47075a000a000c00917de015c000400998a22d2c61f8c6f0011064e25183be80af024c0c94001989a30ec6238b01075a192c3278de90bd638d4000805696033144623827b06d2312213dc3ad04f518be0b58b1a81d71ab4075462b988a31021d0c55f05c50e7e0ba816b1876064e5808c3c801331040c98c47190618ac3178de90c9e00246268425085e2f62004c4db07420e7c0048c4d1c6a30ec07e8c4b0752313a725cb1f046131160fd8c4498df07fc6224b0181ee31122d1c5a316012f6661d80fd18952d2e1028c448523148414082908b4b16945a548eb924a23ac195889891cb224c490832b11c9243e72582128ddf243c37780bb0fad298e7318a6297a3026c6374b6f97da2f5426d8b6e96e701040714b07960e)) (q (ReplayFast.packedGroup 6 0x13bc27d903512fd417e82f910709e62622883d05f220e29ea20dc41b083e15ac25284a70b7a42c41925119a15a203288bc1d3198944560ea81c50035444e6e287409cd7106c20f856b1cd5444620d8c41094a129c066510ba2161662070c4a1071603824f1c44913c51d06858885a866b003c1c58335221d1b4e3a087db15f61b4a19ac4170aea10842b585650abe0cd282fc3e120bd442e2a4857d055e20a2881cdc3100d3bce77989e6a0bf121c28e8fd90b2201ac17982cd20be105c44290b1003603b488584352205442e0c78114a207441c881505f8b22442a771c9650df6251477187e6857b111c82f41dd83ba0af2663c417084215ac2538cc6a21f107c232838b0cc92af61c28abd1c7d443600d8665070236c2439c41f070221ca885d10720aa440a884c47d14a9303620b8385181a108425390b0a20f40d4243d107090e4402883c48721f93dfe2d58f7e9b7b36f44a2465d8afa3d442a882b1086a0f9c32e4a4b89f2292a882c2811b49440e7f385989ef70ce47bd510192ee43fe2798a64a1fb13ac27c897e835706ac1905003a006259a052c131014a10b2508c1211b9d03862bb8dc51421033607080cca1f711dc87b841d06a20dfc85850f788ee0fdc6e290b1070e0d7a646cc8d0839397e2de85b70a850cd619a83249c2f271487b4487890e385c176828520ea321c01a81ef0b1a0a8e1518e5f09bd43e63f684f9104943de4a684f913e1385e70b890109f2248287ac44909f23f7270bce171e0d3cfe4088e15103d3c1e179842a9c470bcc0f7858d05463c1a70bc2f303de163415183291c2e01647114e179c2e41d2783d0f31cbe3cfa09bc0a5026d388e72f8e2292330a7c19c8f071ec5206e40d8e151019244e48c8e1512250336066801a8c131824537508d86720d72304c4fb0b224232151c2a30c111d563aa8a4e9ec30ce41768f60a1e7074415e4e6b8b7a0d42641c30316b928364c586f790aa43cc37b8977141a010c3f68283188b3db43be4a0d8b0240bc50646f7988a2294735885511761c0448086f71c0625b237bc9010e02371c21a83490baa320c09e8b410fd91bce37b86f29cd7231c4da4c459cd63ec4879474d831218946178c450e9939ae87988551cd6033c8488dc69cd7215445d8977129a39ac480415f80ea11ec0af4e6b9cd6039a067c5c7019d2d762e58b5ca1e7262c86fd08d21bd231e463894ca1e310d432a882aa11b25dc84689889c5f11d40c4815d1c5e0452877c38d06dd229687788a5107939d67988598914b43bc73a88a4a1df22ec1958854963f2c7c11750ed8fce43ae7b68774a1d3047418b50e78fc638543ef50e592ca38544a950e381da04d2870c44d19053fa61b880b51fd1010e06c8042a1bf3f4c2cb50dd9b8a1072839c0d920e509360b1803d0499425e23c8aa1083a0fe409c509581320c3a844c37121b5421e23e8488a0e32c2453350659c2a255a7f2d0430fc5127e24f8dc49ccb15ac7114b3392c639945994f7f8af231127bbc29905fa2b4277bc5a1168206bc05a8ec991623dfc5784ead813219425efcbdf212a15623b8ce1512a91dbe3b88e150edd24be70a892e917302ec70948ab915622e2749cec912c5378608e82150c91372e23d8f908cd306e481d42558a4e01d412a42cb8cd2165a073c2930656160477b8edf01ce0b2a6decedf12a5363629090889a47018c0ad4cc3a15a255a65dc94b0b3a25d265cc9d1084531f636981b90df130fe04c8570927b0f2c49946f5908a1f7c37a8edb12792e26062881296b7070c6ec84af19452cae28d85be8193036c0644acd8a362a7e11283209473076429289c892f70bec4b5c5cb16b5237628c847316550b462e582d091b311ac54f48d7835e39fa468c5250c15230e0e98e7e9183367469184d51b2122fe1958ead1b7922ce6c68cba916301d4457c52704ad02060408052915b0344702485981be33242b782ba902b10bc66147639b1a32e2373c227064d010602088148dbb0fd46e54043959a190c14e80431bb1174e0bc848a8087174c3b18043090f121c27a84fb12ed121e53784f91311010e2e98303090e113c566856f168e1d8c32181d1171a22c402186e709ee270c1bb86dc8f2325ac27b8a588ec70c0c7088dff03ad1b7622787c115f61cfa021c04306062e34243844f0c860744566856f168e22c422687628ba70c0c5c6864303a22b342b78b471162121c227844d00861b742e98763949a26cc51187ad0e5a2bec1b8832508d63c3451c45d3890e113c3218acd0ade2d1c0d786e70ba6271a3a8c5bd05c51b9e243844f13151b7632181d106062e34566856f168e22c470886e70afe160443b884510b21d4484386dc8dcf3f94243c0d9159a15bc20e847705f637fc42d84868dcb1e442208770890f0bec70883e503af0d047bb404395d62b342b18b890ade036432182fb1bfe075c0218325199238e42358b8d03a6074403e848711c622e446286eb11a623643b3837708fa019463e448781b2190c0e982fb159a15bc021832508d60d4c21a8e3903ae37fc0d786e50dce1d8c45988ad09ea11f445b84870ecb05e44d3476389f2419446846e79bfe06bc2b780d91c720d4c21a81d30dce15bc1a984351d2622b2372c8af11ae13e437246e78dca3a4c46846e59d261d8c45f404385f603645c680d90c86010c566829d21ba) (ReplayFast.packedGroup 6 0x8fc32a823f01ce0ab438a874b1db61bf2156c23f093e164c243894d055a1f0c3b68edb0df1127e11f80e7093e3d443f3449f847e039c24f8dc70e29127e15e85ab01ce127c09184750482171c5a79100893f08fc07384871ea221344a28edb0df508fe15e80e709f213ec279823f088e0ebc22489e90f1227d44ef85750a3a0f8c545899115f61c3211fc4f301ce121c3e680e7047e13ec24384f31b8e225a11fc4f309f20af42d580e7090e08fc2e3849f08ea2d3c369440586ea1bb211fc4f3057a039c243823f1b8e21aa11fcdc7024608fa15ec2bd0de61c6420286558fba10ec3ef4405886a039c20287150eb60a2c3a58ed10dfa19543f584ef0ef2260441b88fc8fd725e43ba883711f51bf637d84ef0df910162c984870b221bdc035894d055b42ec0d7908119f60dc424b8eb3080a0ab42a847198de61c623adc8b709de22d238ac487109a13bc42846f3857a039c24384fb09e61c5422383af0ffe1e24465886b13ea27cc1f1899115f61c3441b8fb11219127e0738dc709e6121c24f42bd81ce121c2c882bd0dee1d6c4d287eb105622ac42986f3106e20047d8874b1b9211142778964906f0a2c83746f38b221fac243882b05161bcc7718b211da213bc1958949059a20023adc2bd0e33371c38c474b928a13bc4a4471981ce121c7a8884c857b039c27982bd0e2b13cc07384870e2a1f3427984fb01ce121c6e3886b112e370c83381af06e2420238ac4f309f21b6e24386d39b8e223224fc86b047f1c7c36f40e7847e23fc07343259092385442240e7890e039c192823f10aa16042c890df0a421bdc2d58ac72122166211fc32501ce121c2c8871521be08fc42381d3120d08fe073823f21c20c9438a859101ce121c86f90090e3216048478598847f08fc192848701ce1c542c890df0da63f4c24f423f864a121c07387150b22437c80488750da63f4c427874b10a220f436d8841136a09d42cc8065065210d43ad823f07160e0c10a821920b620da369c32501ce121c2c8871521be40243698719909e1d2c36d8719108126d63a58851160620f2483c907203110fe4b48dc7087e255a43ac0e7064a121c2c8871521be1e4c423c3250e2a21d407388470b02121c2c890df093f166421a849f0eb711c4735449f864a039c23887ed01ce0c9424385910e2a437c1c584a1093d1b4e19280e70e2a1d6c243859121be4024250901918020dc41c585bd093e1b4a43ac8470b02166443a83250eb706bc3ad4875864a039c24385910e2a437c250901918020e2c2de8fe5093f127c7e34847864a21d238cc065079a2bec1de8371108e23641fa846b085a02d408e81488e2b1c6484281d3064a039c38c9085035e21d438a875a90eb121c42a47838b421fb23adc5a121cd1c6638c80e721c20c944bb8487064a1e0c42a4719864a121c2c886f701ce1c643ad89771c020c943c1c77d1eda43e23adc48710e91c664da832589f213ec19287190f06110447f8a2085c3149c17047198eb6039c4ce832501ce13e427d87830882288480483af133e1e5c57d8718893f158424f499d889a034c4e290da8eb70c9427d875b0f0713ec19287829337074c62448439c2a21e23c9d011151e387c1c1829b01991e0e243882e8eb711042248a188dcb074c7db43258dca0c9438bc5c70cc314846eb43258dca23fc33041098c6201e4192810921391bd67d28a3a8dcb039c37286f50e2b389c1c5851d0e17105c7ec91128dcb1bd407384a1201a441c22484410b22389c1b8806b0dca1c5457d899a8cc343d433046f581ce198437a80cf21e91bd627c866108820ebc87a879307c613e44ce8afb0e2d19866e384f9090e1982073ce1711fe039c4a6870b20d2039e70b80e703a61bd462480e68deb039c70b81d301ce0bf470b9019180216f41b8819705720b042b780b50822103c1f580a50eb5184e0e990d281cf184c3c1843b0fbe1e0c21d8e171086184c37a8487099e039c422828b0b420ac40d780b5203227160c48e590c49039e2c8882b1002048c07388aa8f07184c24387831fe11bd624389c508761bd2309cf9b090e1c2c27d84470c253e6e22387839c2e1e0c6e149c59fe227143c1c1af0f05210e42184351c2e16447cd90f1220619543f551039eae440a878c48721e1440e80c8c010b7a148c1b884471d6602d4825811d2236440c4d2511b9cb221b2881c59110a6048c67488aaa1e316448784f9b9086111c70b84870fda111c7cd81af21773b3c2d086da9f3740641b88f4d2175210e42189b5890e26d24e2cdc70db602ec7cd8ed890871c2c27d8e170942121c833837106ea402c6e388608f07446c80c470b9c2e23fc70b908503a6440c2c88e17138a42140d78e2706e201ac243905507c6210c22087830e162bec4c651039c2e42140e98e17210a27140d79102938b271470b8e2722370dc48334843908616843ee511188d204c270bce17220d2736220844713991d362bc861501a231242b4874ca20f121c73a505f89f213ec53747af888e25dc4c287af0ef91db63e18f6d0eda3b6c36447c38f861b6c42588431f061d2a474c10302120d7245bc8e909e622da3bcc4f309de1de23c4c76d09e61e2281bc381201521ce01d803f02c5209e291887281c30e0c07047e98fd213bc81b47e98fd213cc413501183a64442735ce6b20220d42243c48720be))))) (q (q (q (ReplayFast.packedGroup 6 0x24fa3c2c51d1bb51de65d28c51077e15b44b9443f853210fa3bac59121bd1bde2c886f68ee311ec5ef45878afe161a3b7c5a711b91db62378a96882b0dac20a475b88da415a18cc4a5206d0c4e18c831285a70b4c85a475787ee2d1a3a5c04d16d9061604981848e8309b483f4011802241aa399c51b209109e604a82788e4738f47eb46e58dca24da38fc5c720091b964d290cb08921e12021c2f90dca010a38cc521158d1c5e70e836e8e2b369c6d783a7186d1c3611882548e170a1c10946fd9c46199a0ebc2fd03ad1be61bc88568de70de41bb88bc8ddb15e478a87d50bbd1b7e2c889e28db7065c19e46d3918e110422389d4819b03346ec82c08d7709b429e459385fa253c2c94667801a197679885968cab00342cb45998c8611ec2cc46438606061c3fc4599830e01ec5f445939f4e005440944ef8b6a094224fc843110d1116125807a887f0bf45c48e0488370bf40c6800487e7074406a8642879f0dc47a643bb8a462af2192c27f1905046608d80a302310c6e27588ea824f3bcc22289508143028409342bd80de310a11fc8c910d227ac3c38e21121505c609786ba82a30a9c84140e7850a0e42064c31b15820aea063c0c903a2070c06340c985720b0406d894e818f03244a782ba814b0cfc14c81971be2092204fc88b1c2a21f2006c59101ce003404f8009047e039c04f800d0b2200244cd809f014a13bc3bc809f018e039c00689810e2a164400481d302a223f471087e10eb50546063800d01ce164404f80091c3e1e4c2b6874b02e2330a052c0e7018e027c37e8591001200344bc8775057a24cc0e98f5f05fa2bec1de819706e2257c6ed8151188216f42b580a4857b031c04f80e7001a164400481d31fc60e146de40c781ce027c2c88009001a031c11fc2fd1471031e073809f001a1644004899b09f6027c27980e70f661644004800d0e6608fc52880c721c227d2063c4fb013e13cc073800d0b22002406389b9088e41ea11fc4fb09e6031c4dc90b715f627d41b89010818f13ec24384f3112e074c7f183851efa27d204fc00d047e031c04f42ad8522072c1408dbb05fa082a063c2ad018e438400642ad818e0034156851d082e22144a78fa0818f0034063823f83a633ec2b68fa0818f031c27984f901ce27a44d8844706ea102c1f48a1e818f0f8c28f82ad001a0e247ec910d053a3e82006c0e7001a1fa411f80c7090e164486f82bd0a4a073c20f838506e23fe42b58715064a13bc832865512d10c964bc89331f8e11ac49e83bd12bd0af611f82bd133a0eea15ec23f077611c407380c7001a1fa438a832509de0af44c04325847e0eec2388325018e039c00686fd0fd21c542c084870b22437c4bc8775126616647e3843507ea39ac333895e8777031c073800d0e2a4394277843e864b031c00684870b22437c11f804b8a463032006c00d018e08fc07387e709d61f94442851d1fb2371420b8741001a031c873400d818e08fc0738591001a11e4035804b064a0a2c4bf849d0cb90c96243884b09d6213215ec28b16f20f9c7e3400d801a10ec063809f81ce25fc27589768097039c8558970801b127c11f800d08e20c947e3856b0b4206bc67d400d818e00343b88966801b031c15e8325051608fc24f841b0afa10046e382b116f210d405a809f07ce012c2d08aa106a606bc0158371173e33ec253822b18ca164c3b781b1001a0f3c74c400d877a0eec4ae800d1c2a0fca2c9c92f12610c9611f849f0a3a105c4428fd91b8a1d0424380c706490af615e849f883613ac07391008837031c11f80e7090e21344bc87750df60a2c2c9851d083624cc24f8435056202d4550895f198e199e1de83711eb1127e06380e7090e371c426441b890e039c06382bd0b250cd61b881af0835031e27984fb01ce121c06388970b0216642208a26818f08fc06380cf047e031c23c80e7055a147420b83350cce127c21a8fd91139127e23c8335082e13cc2438fd90036032c55790cf06e2371c44a885f1fc221fa156c4f309f2039c24f40c7818e10ec156449f890e22347918a4a818f08fc156849f018d19562388fc6893f147423883350e15031e15684f301ce0af406383af08921c8c3d18afb1355031e11f82ad01ce371c06342bd8a3a303411f40c78a3a105c27984870dbe22543ab88851fb2006c0638c0d10be019457d83cd06e20ef446c887e855b039c27c90fe847f0af411f82ad09de2622156c0e712fd08fe15e823f01ce16441568717093e2514275806b1285127e2c8806b01ce121c2c89053093e13ac4258e931b8d127e5488964855b08fc15e80e7055a2514275843b12850ab611f8717055910ee29090be855b08fc29082bd01ce3b8c2758281055a2cca15ec23f01ce13e427d84f3057a29844fa8525039e111c20f837113ea102c1f48a26857b08fc0738591093e0af421d449f8a4213cc27c8655093e42fc4f446558a4213cc27c90bf1041127e29090bf088e13cc27c871f0e5110ee29084f309f227a414081cf1162095c03781a2857b01ac22384f309f2039c36d42ad9d96073c85e423f81ce0af411f82ad024610ec81f87e90fce3b84275851d0fc910ee24f823f01ce19543a5843b12a613bc4ab4655857a0ab40918475047e16ac07385c7169e407c15e85ab055a048c23a85c7169e1ebc24f4593909a43b44b742ad893e) (q (ReplayFast.packedGroup 6 0x1bb65428a8314e225f459a463b8f82271c7ad873e84c3106c13046398452118a30bca83138e281473c8a708c2714ac53245ff87e635e2285c9ed164a28da247c37b1401106e20d848d09d21bd2246ca4108fa28a220dca5509d2293a1f9ca5d149211f45194331849e095c28d8e4a85f30cc44a042e58f5a13dc3de42b78e72226a028c48f07c9010e3a78c5d1852213a003c05108360be4028800700860b44101883e8087001c02180d105f2001c17282bb053a061c077811480a3001c15b85c500a10ade15b80070086172c02840438086114a15bc2b7000d0b4e11681ac856f034477841d788f211ec1c64051830e034416940078086001c17c805103ae0ae4160856d0202269c20d8107056e0b8c2da85bd0a2e125486442b780a20be40eb82c1057215b400381070202269c17185b50b7a125415b41d780a2080c17c800716ba075c1f2803506ab394c2c9430f9c361fe2180c51b1dc90ade00183e48237046c26984d51ae9046e68884d11a35014602882f904260fcc0288f5d1bde253c14d82f9032e001c13f82290bba046c10741198bfa0e32028c00700a2045e28a8a9280a3070c0e983f305f2001c0288b5d0422045c22990550232164c08dc4af03e61374729856121dd046617c81c3022e074c83a8118822f34ac743885080a30fcc0038051031a142a028c0510bfe07d417c811b056e045c2e5835520aa00140e9886b023300243c4411785f2014408c81cb03860fcc0038005211a0286114909480a3074c2ff81f504da072c0e181af07e6001c22990450ede172c169838d018a0adc079861306020d0c2708009013218e424687151972313c187811716260c2c0288c0918622ffc6198c391806136c0504051874e33dc66e80511901184e0fa83f305f20b7c6bb855f06de164a2ffc3f3000e184c285c5931ca60f92180c7750dfe24e484f877a85f71be442e42d78132118a064c51d1391001e06482fb000e17fc0ebc2fb0b92080c3ff835b1c2238141a0400785f603240039078822f33d466d8c7f00a230b2003c0c9022e0bec15b8e1f205e39bc28582850386040c10880070c2e41540eb885105ae1e24376800d0e9e262a0ebc2fb050a142c0e182b715a200fc83a81d71be6382c72f8cb8822f0bec2e482bb0ac60c04169818d08a6045a169c2fb05a60d722ffc2c102021d82280c3d30719045e7088116858f33e463082391a1509f604a827d0c76140208fcd5d19620b1c68b40c9823e032417d841b0fbe1e045ae820305720b0414e80b5020e35ec2ff8a67104e260c29488848fbf047c20d82fb0192169422987df1bde0b040808801139216d41b081fd0bfe39ec6bd8a7f130613c453a480185f6032408f85a50836114c44347df8192047c20d81d310fe29a451589fd1dce260a294c9fd06ea26fa20dc2fb08ce2da4083856315b5047e17c80c91002184c4bd818d05a602d43c0811f1eba37bc107829b1079047e06488010c261e0417c897b031a0b4c5ae8325035e074c0fa82b714ce047c3ef841b0af214a23efca67016a35ec07982df0b1a223442188370fbe260a446ca7f0fbe27ea41bc8430fbe20da400c2f901921694400888d1eba37bc160820f053602d441ec1f30dfa20f2446c0c90b4a200422981d314ce1e22400c2f901922da45c88d2b1f56158c15c81c310a209b44c28801150120f641e8a2a910f299c6bd411791f2045a39cc73911da2ca45214885882227f23c4c2f91af5032606487890bff0bec43f82c10bfe065c083800d0b2235ec82a834112f521fe17d800d0b22080c5ae90d490eb148c1c08cae8f13032417d88750bfe21fc20d84350f1121fe17d85ff001a164482a8f3290eb072c0648df110e914a624783dd0a5121d617d800d1a6921ae2c68e4890d32584866896c903b25344bb893b103a2582169c2bb05a6044a429ce6d131121460f98210909f317461a484b870a0f92424c42f1ae909861308a5a8f673a043d947f98ff2359a3c3c84d09d2212a122c8c904321e1a064c2450c26262c30980c9218e2812064c61312f60bec5ae818d140a1cfc06480b5108f10341f48a32908b00246c1463384321e32309c2fb16ba172c5b184512132080c20d4245848a18cc4c58a8507ca184c50288419d8629c2319c2fb08a64154420424585f6119c2e28f791d0e0912130cbd9148d09162e282fb108a381c14c8197018a040c08380f311d20d8413682450c7207d43198133108e21247368cb51a3634dc6778c1f18ea059c130808c909314f427b84f11f562992423c9891f562da42b08d35084629bc23684ed0a0a27d46fc8a26908b171417d88450ac60aec1a088e8908b171417d82c4908727cc75389ea90832fe46be483d9c2627f22d2c5a512aa251c21b89668b4b169476e8439142d169675f89e08193381416080c90c72169241bc7eb14d1200629e84f709e2297a3ffc10116591fe660c83a71add1fae1bc87e99daa12e23f0ce29070a11dc29183db0076433c74a80768f5f034c3d747df978216523ddc0790f751f5682985968f9b0dc41e843bb889a0eea3bcce29070a3a540ed90ce8ab7156c76042bf9d2a43dc71f41d9857e07643bc8a9b1a5a0e2c4a747c3989e0c9a3d7c18908ea058c0378af1214a11345ed90da8cab15fc32a40cb81ba032c33247a3823a40a23c9c9f313263aa44a347898dfa) (ReplayFast.packedGroup 6 0x1f419d86f3057606bc11f806589f213b43de806485770ae414ec56d05c5019663b89bb0f6a019439a40af800e033409880a1141604fc1c680af141904fe3338ae1053902be003866715c21d44066813106761ef42c98019045e34e433389ce81431d4405080af03a621d42c940af819a028437280af15da001c3338bf90f8200245428c57125902be0668aed000e02840018667019a2b8414e81310cce2b8450680af035e04fc4fe8ee7145504fe59a8ec709ee280a057c2c1057202d4144875706f2103c2a584b914ce3cb459082e48143001c19d80a11f56074c15c85630ada0a6c3a78667045e2b847338314814303345768a0d0142033409889f1015e3fbc53840af8872111c51140a1819a04c409f80af0142131415d42fb966a12fc49a87928577199c5418a05001220244e342b78b26274400b9110847f12fc25d8ae50a8a153473185950886100c1bd823f15ce398c5a1885e847f3f54731858510c5028609f80cd098a033409880af0012283405081af047d09165708447119d02863a882c10572031414d80a0815f04fc3a8807d019a04c400380af08fe199c570833b141a0e343de8c77048a06bc12dd071097d09165dd857905820ae468380b50ade0a242b18b1f0eae34e420782390a960b9425c413f819a04c4003843508a2091409f8751095e164a122ca0d0cce1ef415b8bc309ee3cb4172892b1c42227a098c44d18dd02be066836f18de11fc3a88a0d071a04c40e180af048a164a11fc4bf08360bea057c1af000e1d4403e833b04b6142c11f82bb015e14a4223859d097e31dc64d8cd509ee1cea11fc1af0a0a152c12d80b5047e111c2ce840e847f21c411f841b897e2d0c3de4131800e0dbc23f8a0d019a31bc25482c1057202d4062856f0262106c29484470b3a3ee4207452990e214a411fc4f9047d14a65a18a048a172b8427c844708872d0c438441b871a283419d850b15c21ef46c2436f895204fe0668451141a113421a813f035e096e12d85050f7a152c25f840b047f13dc500413f819a1144506844d086a0b0415c80b5018a15bc098850b0f7a283a066c007019a04fc7d5852906de106c2888e0f0a3e10d42ae85630b122ad456d82b908da02d40d78e19088608fc2068b251411110e19d8781114a21a44c28d3f13b21df220dc13f1f561ddc4bb80cd027e3eac294877714de001c472841b08fe0cec527823f0886184c6cb47778a5204fc3a8836f08361fac3bb81af130a2c241b8862b1bbd1fae066813f0a52106c23f8777035e1fe23a8c1d1162d106e09f8fab0a521ffc537836f0ea210d43f581c303a21b7c5278485083614dc309c61314d51ffe29480cd027e001c1b7875106761fac0d781c303a21b7c3fc88a510d2214c6cd47f9939627e453b8ec314f51fae09f875105820ae4083829b0f951d463a881c303a23e9c2558ef48ea3001c16081070e150dbe09f8fab07ca383c2af85610ea207440e180cd071a0dbc7d3478193961e044fc837909791f2e0f9820e8de71bcc45245298a521b9637282b90ada31323bbc2b90ac6099a294c13f0eee14a40e181d11f4d1e2643484848eef0f943b0c4af215d1d4609f85298572158c70783e4856f1f2c4fe429d91c6224453482930ec10916257801713a204c209fc13f03a2074c0e181af000e0334506852915c20a7412282b70dbf1d6c7d342b7856e29c47638a04848b04fc0e1829d045e14a40038ae1019a074c506833b071a1e2482a8d85048a34f214ec13f03a2070c36f90af053914a614e813f03a2070c33386df215d0a76003813f03a6283406681d1038606bc3fc8ae10fd62a141f2829d0576031437c82b70eee29c214ecae105120a743a88756848b14a43de87df04891fae3f5813e8ff304fc33387eb87ca1b960e881c3189a1b7e2578fa6862b2fe44e78d42827f04fc15c829b0ada0a2416080d5018a02d400380cd06760c5467d8a0d0dbe2b84857822f0eae1b9437c82b70ec2415484946e5871a01f43ef8d0718ee36143728d388fbf0dd41bc89b28f7b0ddc1bc89968dbf42bc333431585720a6c2b682890ade0b0406a80c5016a033418a86df07ca21d47d346df800e2b8450686df150a1d5c1f287518df2210415b46e584721b9236fcc4d07c90c563338c4d0e9e04c4506850b10561b7c27d8b42827f0ae416080d5018a02d4066843502060a6c2b682890ade001c73a8ae1027e1be462687150ead04fe0038ae1067601f418a813f0262211c3ab413f87e631e4678813f0e7d04c63a881308f130334229476191c62c843d647578ec21e3218ac31511be1bac76088a68e9f145c171450b84b6142c65f8bc113e1096e27c8bbd0fd62662066c007067603647db82bb038615bc2b1829d0f12096c57080cd0eae1d3c7b780af07e6335c64e8c7902821cfa12dc44f083a16dc12d473b82821cea3c4c0d9057615b47db81d30b22199c3de8435141a42bc3c447bd857615b42b7875108391e26798905f0b2903260e980c88f03152c24c840d13f10c6e472831b15c11dee14085211e8d1d864fe8b2111991bce47288eb0ec2126425c8ea906f21bcc42b832b12051dbe5708bf91ac1141625d84f70a0a12f217dc37705f51d8647584ed11c91d3e23581308e7304cc75547159f721032111c223140229b47a289c28dff12fc53846f98eb6006a37acbf91b01))) (q (q (ReplayFast.packedGroup 6 0xae4014823f222e30ec66281af05ce384405a8299000e03546f9811d1c0206b406281b6835b0f740cb40d58052065c729843e818b103c1988ec114b23a9c529402980520312064c9d10e91031622380c9047e0b9c15c8197083602d406281c303a20f8c82a86df05d20a6c19840c5883602d40d68447019208fc61d829705ce0ae40cb81d320aa0ba419880c501aa0a6c37c81eb0576157c169429b8e2a0bf20e9c3e3032d06b611f82e71876065c1aa848e826b3b144c540c98572032409a81d3047e0ae40648c3b000e0a5c17381ad045e2fe400489cf1a89074e88b823e826b06bc0e986ec8193065c28c8007047e30ec1738135018a035404c8443019237641564135847e0b9c0cb8a3f053608fc1738a3f03a20a5c09a856b21c6026209ac23f05ce28fc0cb8519052e30ec22180c91bb203b409a43318e221c6c574872485fb274c4ed8f0d13c90ba646688d315d2237a0cbc19700530bf475280288447162c854419785fa00a4174819703a606bc15c822309520cc47c08616866312341f2422385d20bf40cb81d11c0a088c28a80c50661088e17e802905d2065c0e881c30806274414c85790446162c5ad812f1ef216dc2164223891a12a417e82e91c0a02d40cb81d3035e0a6456882b9087e431410a8222891b0bf4174819703a2070c20184691971100e17e8403091a00a2201c2b905fa0ba414c8ad1032e38143e18215035e18ea111c4030446298c753840e895707e416c4403880626cc3968f5b0f5912a617e8dff05d30bf401482e9091b3e045b183e485d30ba415c8447091e06bc0e986168143028465d42e988360bf40148c3b091e070c0e882e90b1603142548dd3091a0b12254c0c50b160a5c16f80f304522f4c246c0990b6a118a174c2fd00520ae44618447091e06bc24681c30ec20ba2247c2fd198a00a2246c0090dfe298c5728a70888f036420d444383d618e220dc2fd1c2200a2207ca2313de2ba45264405891e270a201c4bd0a96126420789f6800331546428000836f24ac48f81b7124500e63998039188d0a76369829c86df39fc33341359aee04d21aac1d10386384406280990192006a198c09905c50c562208a1285f7121c2cb42b9847e0ae437e82c183de16347b442bb852e0b6c00386da835b07ac116833d04d206b215cc23f056f121c33d42ad850e082a14ec4870b350a6e0e190f3052327444544245989e3fca11fc2fd005106de49381b70ed506f66f88e0c82e7429c20e41659fb21f2a09fc44f0a210196050806509e61012068cdc510b502be37188a511aa05cc47540a581de044a014c029014a1d34057829915a600a2057c029018e00a405783fb0e9102be05780a5005203442288e2e815f06f405780070cce0cec3b740af814a00a406380131f9a03440c486e500f61892052c029115a00a406380a50ec202bc568829121660ab2057c029014a02bc0358a0d0ec2199c09f837102ca29c45d48a7c846336746c883ad184d04fe00c822f000e199c19d88590f0a02bc5068ae114e241542298d851a7a0de411f40a5800e00a41f28e53037a0c640528371046204fc0e58853048a13dc2768a7a846323ac472823109da22920e5c61314dd02961f28029014a06f4003833b0632394c0e58a6f0c2635820e5c8590032394c0e58c4b000e0cec14d8853005e0de46c38d3909da13dc3d98a728537001c09fc33b1ac10296014885907ca394c18c81bd000e199c57088eb11ca233c24c88d50b0602941f48e13027e1542122c4bf035e20fa11fc9fd0c6623320e5c1cb0e1908c64728ba711d506f601481659f3a2b4a09fc0b51bd904de26984d11a3d04c62d48de2814b10d4052826681e310445d9840a819b031c25780c9989617f2057ce0f014b158c56a407f91c22474195888a80fb12ac38b402f94063bb44ff4029805e00a421f8007002e0a643ad873880f3123452a406589e613e44f4402f805200bc21f80170532001c75587391fd6415a017c0291eee001c1f2802f1c1e157c85780a4805f00a4017843f002e065c7bb82990ea2001c2bc87390b1e2d6c052402f832e37fc003845309c207e40c7800480530194568856d1ff2019456885630052099c0328ad1005e01947ce8ad0805f0a6c5c681cb020e1f2a014c07d07ba01940e5877b00ca2e3405a81cb1f6e001c19d838d141a02bc0178667014200a40048bf91b5100a6568829b0ac615a42b781cb0ea215e415584cf00f200a46834079819a0cc2014c23300f208c463b8d39005206540de861f09b2396c2f1807f0bb634740fe8c20805f001c03281cb1f6e2e3405a8a0d015e0e3403e848115a20a6c19d8751056e04dc064823300121f2c6848cd91b0e2a9408080f1005e31ec67981650bd1033631082128193146c314407d80ca2b4403e80070ea20a6c36f81cb1f6e2e3405a833b141a02bc064866708a641541f98d9481931d441aa807c815f23944678245212501f603281cb15a20a6c3a8807d0f760f92050c7bd0fbe27ba03ec0650a360a745684065819a028457680c9014203341f180070ea2033409880af141a0e3403e833b047e199c09f8ae10f7a019463b82b9035e0bea15cc7bd177615e415c8d070ade0a242b18b1f0eae34e411c8bc50f7108fe06680af047e04c45068a7113e2111c49f423f800e28340668131071a028428a80af0ea2) (ReplayFast.packedGroup 6 0x108c48c41e3906629c45be87c080470b0c6ae8d811a0233ac0b4826b066618fc2f28bd703c6345c0fe8e7f1afe306c243875300461ff22cec0dd1b8916662cb857f12b516560d784679b82165a073c0e708ce04344de459396062be411e45458b123f0a20cc425085e33021e0c30908310e863f682f995ee22ea0edc1db038e006a165c4351bed067e69284271955033602680611ca900fe16580cd0b3500ee091822c806b00d423a85c7161e16ac5a7858f031221ca01ac19f045200ec035803f07be00a401d819f035e163c7d6803505f211e450583a108a6010a1d0c02920aa442c4a580a101e225d217cc19f007e00a475183c10eda163c01a803b07be21cc0bc80291f5a1454171856b093e114c021905510d2122c17c8da2807f048c70c403b80762c3c28e857307422a2a01dc58f007e00ec587854502460e8628a83090742383a2c7c19f0052077a2c1cb0f0bb915a61818ade8acb15947fc454b9f0e08f22a2c1890c49104e36984128a5332dc459429b92ee0a6c49d42f985f2258a289c047009a3052285c3f30de9141600a800f03bd031605980c489f7214c4348d8083e308840f844f586a20e0c85844f39a66006c0ed882689d715ac76b8dc489b3085482044bb88ea034c1c28fec80ef01dc007803b104d12d62d385170cbd064e0d7819289632a0c4e7878b14f90e2628e8fd907120c6400d44af89464032254c58b2065127e0ef8fad1f89123e23d80fa891b1cbc41280bb13e1111e1f380b510b511163c680bb0d9d0f6e1ed83e486c30a7c4db8651095e04a404c86f100de311a150c5b506c1070615081c0888739ec7c4443f8efa06e43f642a9938e0dec50241c183820aa220dc13514f91066227847e881f2f0c25f8ba7105a06e43d84403889e3cba1e0c03f03bd04e62d38b2a80e701bc09c404580e6035c1c3804486df2cd44164355867a2d2a1a9c2511c6208221a0c03707250cc60948326865721ec2b58c4c863704340838af085ff307406d8c7285fb04a4061815c85e30d041ae42eb9cfa0f0458c42e780520b9a174cd8f09b63482173c2e70cce0ba478b865d09f2215462287ec85d343f432e42e78cba13e425986f682df0894706409f852a027c0b78487201e2892169c2a505a505be14a809f02de219c7cc897682df0a54512809f805205bc04f89af1c2a268a04fc16f05ce11c404f848705d2166c1658fe91dfd0ba6243900f0fe10b9e014816f013e121c16582e705d23bfc05d85970afe2632174c7ef1dbe1fc2173c6d50e06409c77f41978c9a3e546d2416f8052065c04f816f090e0b2c77f8371016a0b9c2cb859b0afe10d41af835308e215bc50e8fe70e3a430c7ba42e7890e0b2c1bd875e832f027c2438ee90b2d05be0cb809f090e3d2c2cb409f85ce027c014866705d213d417582f105fa0bfc0b78f6d06360cc401c84f51c060cac47943319c2a1e5a18dc4f50d9a146c01c8f530dd105be27a82ff0b0216440b78a910e1d0bfe27a8a5a85fb13d424f42f1832e13d448942eb89ea206a04fc2e909d6065c33382e7052a0bac04f82f109d6199c7b68a0b0cce164452a87370f6e380c882831a85e3065c5058924813f0b9c04f42eb80523cfa174c2e71686027a173c2e700520bc417584f50fe613d4430870505fa2654238881905d10bf6477899e85d70bac178c02905e213d440c82fd08e20bfc17484f511410bfe27a883085fb13d417e8a0306f61cf476d90ad10f10bf6401837b22310bc614a82cb06ee1dd2174c28b1f8e0f9c25a85a085cf0ba43338a0b09d6199c17882fd220a0b9c44c42fd89f20a5437b42f1805220a2177d0eb10990bae5a1886485d3199c50587d4853b12647924197832e0a5414e875485cf3db43db429d832e07442cd848709ea0b9c4174197832e2bac14e41ad850a321a0cbc02915d60ba414a81970eea13e427d882313da1cac76d888e832f2bac14a8325032e0bac4f881ad0e5d0bae8008eff0f1e02ec36841978052065a174c65d05cf045c00642d38962426a0f8c4ad03e10aee184813e857312bc2fe42ad86061662099c57321ad033621a908880731ccc0668039001e2364328856d026626da14dc37b06ee2532070c5a702da038214ac36f206a0a52130d05508a6098214bcf2720050a56063867a852304bc730426185e635ea065c56b019633220e8cf3b03a225b209cc479001e037409c41f1854207c2122c03d034508fe10981a3006e107a0e9c2ef18b107462208a1c83873ebc23c889d1b8a29e400d41b788f20efc0658eae835b02ec77f41979d62165a064c0c90892410a06dc5130bb5035646a88a5072e23aa066c733007a311a064c80b08821f8a063ce7f001903162d38c3e814700ec222407d814235aa014c579005203142d58299047e0b9c2c681ef1f12384466280a30386168c03e8812818b00a4003823f052e07bc19e886a805300a40638e090189031e01482ff1f56065c062823f18760bc47c0858b177e0bac05a80db035e070c11180cd04ce10d406480c7005e384c20683eb0e860a5451d40c79b0609846c040c580523eac0cb8579047e30ec14b858b018a03648798f790b5a3c5431540c58052106411f4029805208fc1738c3b032e03147bf80d5018e394c09140d5847e0b9c0148c3b032e33140e881c31c220a6406a82910489031601482990c2a)) (q (ReplayFast.packedGroup 6 0x3413040859b4a08cc5fc850b1a0a354c6b0812f04ba09e460f8059010a03363328ff681830f947b990fa817f11dc3bc40a98612357a04ec5890b820b1428e8ebc8127171403f4087810e3ef4394408789da13c43954083956e02065ea83a7179501b6544814a80cf3894232405383621f4a028c01502e1011e08d8f28807b24b452e817f0e7d00ee2e6860a806304741948c88803311ec03a84b504a9004e00c801303bd00b60378252804f0c1474380e6804b40ec1b74021804a338401380f51a22301c279861f191e00840168d130c223442016cd11005a17a468a402d804a338407c80279a2200946708ca9004e00b4214810d1a2900b60138ca91a263444016839b004a33840868632805b187c647809b0c9637a471a8d16804f32a46888d130c3e323c6038021018214a41cd864b0c9e37a42f5808115c500960188025004e345c0b58d130c3e323c688803b019a00b47388046805b009430f8c8f004e343c0168d1702d6344c01d80cd16621794029839b007a301a023cb9b01fa176c31c403b8062009c6878d170c3e323c0498c0701fa32a468c809b074a00ea018c0270c2e343a012c031004a301c688803d8bb6345a012c0271a1e3444041802502363462018c0271a1e00c46038b9912b500c60188ca9004e343c688895b074603f468a4031810e344c0138d0f06ce187c647802d1a2e05ac030809b185617643038b59007a301c05f8c610c4200c40c88d13040633e40ca8d0b048e2c5411583c709fe0f0a01ecde90bce0492013cd170c3e323c0138ca9008e30ac6f485e7007a3c74603403d804e32a430f8c8f1a2e011c6158e710c36060401e80832116120468980bf18c20f5c72c83e50502188201ecd17004e32a4023861f191e026c689816b02f201845af8b6111ce38dc04780931a1a3184603803107ae396401e85d105020142023c42f1a21009e01385291a2203f468a85f3004f06040138d1500da019c6898d1702d6187c64780470042024c02985e10bce3944287862f09ce060c68d8d1106d20e6c1ce847d0a5e0f12036c0c112b5009e0c08d1702d605e430f8c8f086a120c0df8c07006e04540138183011e025c6308d0d0c620f5c10d8e59050201b41f280a91941009e0c08d1702d6344c30f8c8f0c32395c04e86190bde009c1eb861f191e345c0b58181090606fc6038037086a086c0bc8115015201b668c820b0ba22c5416b8b931ffe046c4bc402783023184036861f191e18b40c08026837f00843fe8b871c8d060630f8c8f0276050c314406d83023462033c0fd180d00ee71a842f0c1e193c2fa40278076009c68c403b99f208ec6868063058e187c01d853f07c606fc10780cf006e068c1c6403b84660a1c4368700804f187c6478027030233e468d80671a1a018c03682c70466187c5af8b6100760f9414384e102360f4c1ea835702c61bea01dc23319f22d7c5b0853f007606fe119802918fa39fc811406d8c3e323c013818119f2346c0338d0d16be2d840368281037e1b24132803b1a1501b630f8c8f004e0f94688811b078e344c1ce860500d906fe0148cf90c3e323c0138b5f16c20a04364803b1a1609ec2598b93037d09ee21f8772807700ec73f81d70a81019e11d825f0a6a019a0c0c61f191e009c0c08c070406343468d825f0a6a019c4c485e30e01060664585e11ca2346c6898d1106d209ea0b3c5c116e103067858ca8817f059c30f8c8f013601240a1802700c230ac3038e711bd217bc301861b1c56030405f83c7079210046878037071e0d8c0c084cc8c7330ac65441258c3e3c74647409d999a027422b81248bb7109421785db1a2918ce2f98d148c5318c463046219a36097c686461f9a22188468a8d17084a187a310c107180e03cc6548d111a2e346421783ad12b5187e2f9895a8c2f345c6888d15074610944ad4615801a29f2309c23b01b517ce1d48d188bd3109468b45e3846608dc11d8d0b006a33e22edc0fd195114a66038d1109e70eb468c448f8aea123a1c0cc4d0ad60e0225acde102c10e0623d842286bb1a3c1ae807508f614940e78d3309e63c44745435d870212947df433386920d1c0bc826d15e23b4c45842b7856e0d22175caf7035e0d1c2eb826d042a078a15bc17905d509ae2ba84b484d308542ee421f80463e2a10bcd81109232d20d8c6e1017621ba061c5290ec500f608a803d07ae18c472c80c301a60e343328ff8830317cc030808f0c5a087c0c081b1042e263c11e40b38ad615b405941a7834e38320f1c52104a106360c687e709d21f920c6c4f709e220820a2c0230245021682a8453196501f60c6832505da008c03e82a1035501f60c6832516c6172c1768023050a2bac1ee81ab11b616f424a843505820e34004859b00f9008e19c82ed12d6021481c8d2b1ef60bb47b0833906160d0c0a2835d06b216d40f1867b06860c2c69583391ef63d841768085207205141ac835d0b6a008a0f1c48700470b8c13481f507e6008a0a2c187010b0bb419c814517de021419941459a563dec0148af5042a40c47b1833904da05141f2826b1e0a3b340fa8e7f03c505160a2848705da35fa0a2cf610bb60adc0a2426b85da09aa0a2cf6302f200a408e8d2b07e6198c0a2426b88da09ac6264445888a1d1a0a2c73f028a20ca2edc2ed06720d742da85b706670b8c135c56b0abe) (ReplayFast.packedGroup 6 0x107a072c3f701c9038627581c703e10186243859b0da600a424382fb0afe2044030879b01c228942cd803f086a07443d78bb9035e027c0e090fa81c30bec2be84870afe28a42cd803f086a03840ed8ac303a1018624382fb0afe40045128295035e01820fac1f5008d016e02d8bd084cb016c727426180b638da12ec05b099108de02d8e848453016c2cf41a980b614c20cdc4ad09c5048609082690c91055627584f50839054e5b885b5180104560dc80f080e701cc66440e792c2054c0aa8a4901ce045451d819b148e06a45208b1b11b629120d4c309172223fc48b8dbf0f4104560aa8a4903520f0408a89dc835329040aa8a490612054c08a89dd089e284c1cb8d6e81cf0554524830901ce28ec27b84ed148e059c52040e782aa2924509830902a6066c52384f114822dc41e084a10b6a277407384208337284c18482bb1c1e27742af83e9157e36c20aac15302aa121c35b41558b36054e21a831514920c242628a35087a284a08ac11502aa054c2e08029102e06e433087a082ab05540a9ca4902a626a44c38a1282ab04540148f81102e1684440415382a628d417384871e35054e1f18115822a00a440b4115948e25841bc84f7097e06bc0dc87a102aa054c4d48bc5022a29120aacf4d0e41054e27b86bb116105460a8823904762dda0a8cb45046e2d220a4cb750e8208e467e40fb8b8a2b7c56c810d1a562e4413f839081db11b407d405f9da2153c76c405d816a006202dc05b00be1a4c02d805d0d7e391435e815501da016a02ec14900b6017478b867d02aa3db407686bc80bf0bec2bf86ac80bb00a402e805f02a219fc3408293062d054674d8694810b073c042414980b6003401f859a80c3121c233405b80b61acc02e806108be0fc4356405b82aa066c0a886990c821ae4155805b02a6099432281488337054c33a415580521a420a4c4691e31016e13081510d2e054c339805d00b6052432080b50d6a2e84351865704b9054e363815121460c2411486b3035205540cd805d00b61ab423e8c7119a6054c0a7905c83370174030819a8353113c114883482ab018402d82f9052206a4183831d0052191434c827b0b5601840aa814f156a0a1c17a8d5919ce0d146a5429185ea018402f8d30845300a40d4827b02460cac34c82290c8e19da114c6451f26016c02f829083530a5c2c5827b00c2017c163832905ea34c46e982db035208a2183c05d00c20bdc66842c7867a018417b8d58852f1a5434c805d21721a4a148c6590d8509ee13d82c7052109ee13d835d159a0a5a17cc2f518d90b1e13d835d07020a5e030805f0d7a18dc36042918d660174030805f08be1da434a427b80c2016c1e6869e84f301bc094822505ad05460a88b830d8d09967268b2284c31ac402e806108be0fc4355415184c2054413286b100c236e435542658d662b64227805d00c218d46dc86a084c3054402e80610d5e066e35383f108bd05463638265005217142b9827904c20544098846d04f619b4338819b0cd509ee237846b0cdd09e62e2864502a23fd423682791e721a9213cc6870d0a1a240cd868284cb00a434a8e9b0d210986014864484bb00a4346425b8a3a2a2c01a85dc80e715ac1fc83f507ee05b432880730035094e747853c848b1c1c482817f135908fe03a83da840b281c54141dd9d3a095a0e4c01b1f5e3ff20dfcce319da12dc66f41b1840a12aa0cacd491aae0d14672417188f20d7c01b90dc824f161c51940d982e23f4206bc737017627e2068c4e909da262201fc66701ae00fc0068655024e0a540d78467102203640ee81c901a1032615f84bb0191049e06b803f086a00345168a2517862cd41b881af21a241cc05a8eff1021035e32a9020807f00fc09340c988ee1f841c2852301ae155201fc03f016a00a40068eff019100fe21a800d1e7606fc11f81af052e06545e18371007e06c211fc0291e7608fc40f41bf80523cec40f800d037d08fe006846683b70fe41fb81db0529086e4bb8449032906fe2ca82948363316c04f41959fba25da0c1c479091212140bc843502c6436c03187cc83032bdc470413d963204f473e4171802a43ec22c41158a360452049c5c3012505462d58ac8824b12cc12d40ed8b0216840d78180816325dc028c8550322049414f85ab0aea2d8c2c58f7905ea16d47ec8051094639fc2fd8fc100ce328c2d18415015a21a448780b1192a32c40fc81f519a6306c2638d4e80a30bd47bc84a90b6a3e045b1817100a2443c14884fa80a301447bc85b502e211942b5841f1f020bd425485b716c60aac0c1800f1bea0d740768ebb085a13ea076c17116c63e0417a84a9030603b40a884fa8307209c1f240519ef216d40b88f8105ea12a46958b63030601444138287047d060e887805180a213ea0b8cf8105ea2624695858b039e0c1c194890116061df2092c1831a563de42da817113122404254897f080622ec1468fd9129a04944c290411da20ac457b82190e0202d40d7877d1d92107c1228e8a8323262c24385988307262c45d8af7035e0a520b8c171035e0be20b8cf8102e10606063859682e30a544c5414b8a3a3f640e78e410c623a2a092d01b1cfd046e7598371203a0ad208acfbb092e0b8a073c3e9157d03060dc8b3c810b09fc6d283431a563d8c57a8f611ef60ce4176822106b60d642e580c1010a)))) (q (q (q (ReplayFast.packedGroup 6 0x138c5b28aef02c62cdc26a81430d9500462ab85770b720044171822a80bf00642ba85570aa615cc2bb805f00e602c41d680c703fa138c08c800d16ce29f2063ca9d04722a5202fc01900be01cc1d280b196ae08e45c5407396a608e45c0405f96a208e45bf405195322aac26d8aba8033031c85180d10032100c063401981a200a402f805112ee01cc058869b103e25744f382c30032031c17a81ef08fe008421a819917e22c940f3837d06e602e412e86268163034402f8073018e0bd423f84350f11014600c80b101a200a43f382c300a102c606884a9018d017e06880c705ea031c02f80d10952017c25980d100520b0c00c80b10fcd017e00c897f01f6031c0ac847f086a044c02f89e68227031c06880fb022605640f78f790b6e429c480894d0176156a089c0fb0052031c56c843500323a1c3f3805f128903ee4bb80d1018e00a400c897f0e0207bc23f846f214e110c07980f901fa21ec0b19075041e092c08940d1818e01cc74389010052031c06889890a8a01ca068c7ed10aa0a2c15780730fda0344380813101f625dc42a8ef7087d04c629983e481f72154145807301f641da068c8550516031c76883c1129901ce00c897e807311c40aa4019807221542c280730032261424e80290fda031c72183e71bfa25341f4895a80e71c0401c885500e625dc0688989018e00a43f68edb05762532068c019130a13a486c407382b200644c280c7006a00e442a85850e0212741458b410aa23b4405a83e7129a1f8483183e480730b0c01487ed0162006426780c71f02262406888530a6d006609f8131120200e400c829f032e00e40a48977018e06bc7538136803300e401487ed029225dc09f80c711760a347c089891d4e3be415881af06e202d40c6801900e60a6a0c6c0290fda031c3808ed1129a2f3422785b706bd00e642a80290fda0a2c09889010b0a05244bb813f01f606344c48ea71df22b9c5a081af06e2101c1f380b51ea6253445d8cc91c7200e20c6c0290fda03ec2d081af220a3d4c45d4131818e2b6421a85c50292169c07d8573031a064438081310c1620720c8c14912ee04fc0c6893b000e1fb40638ad9086a169c07d8ac90b8a3d3c4a68283060a11c44c480d103a225b20c6c0070fda031c6e590170e02253405d8b411a5621520a4c68f027f04fc0a484b300521fb473f8f57016104fe0638149006a262409f877d04ea03ec0c88855031a1c042bd85ab0f92048a0c8c4b3058600a405887ec829325dc06381590efa05247c089c082b300a43f6413f920204fc00387ec827f24043be813f01f6031c0a48977016207045b5414981a20a7209fca9301f700a43f680fb120216f406385af027e25dc77589890b6a34a428b877d130a05240c6870102b2388445d418d818e3e34851896c82b304fc4bb80c70b6a16bc2de8d290a2e1e920a4c0b1027f04fc3be89c10b6a052209fc527018e16bc2de9059027e0f920a4cf79018d04fe85180c681f716f42da85af018e03ec09f90590a361494293897702923a1c4bc41499312031c56c84351df20c1456f893502f2251c245844b12cd04fe07d8149018e2b6421a80070b7a16d47438305032226240ac882d1f22145c4bb818d027e074440f413f818e2b64225813f12b505660a480c71d0e05644bb82ef02b225dc0a481911312132c3be415981f6145c4c240fb8292001c06381591d0e0c140c8898901f6071c29189770f0e063406890ea838f05240c880c7060a2bb41f24159829205644c48191804e031a0acc53309fe031c1828e8710a6360a0a4cd2b018d04fe0638ad9086a001c3ed8f430fb904de7c08988822710fc1d040c7818e25dc4c5819105cd031e4c58061131600a442a8b43018e06bc3c1410f8442071c82340ed851a0ac46748af7016a04740d7850914fa300480c85bd0a46412a075c175085e03aa071c2a50dcd028e5ba814918be319a04ec425102901e60618a2900ef04dc46040358b8215d401a85a901da1704129807904020b142af8db10ac201dc01a8f81050a00a41f0866303d21d2457e818f16e6044a03cc2530a3a01dc7ec8f81013a07cc184820e80ef170410182070c0233ea01ac5c1006a094c1848e890abe33ec1018d711f02147404e8fd906121f2c12983e1013a07d403c40358a3a3f641298f81013a07cc2e080e3006a043c12982850a3a00d41f080771f26063a03bc253050a3e0428e85c1006a080419f82c50aba080c7ec809d03e636342c883e10aea12cc29980a300ee07c406a8fb5031d01de2ba815900ed028e12982030a3a3f647c0809d03e60a146c6859107c212cc29980a3027e0cec06a81f0827f094c6c68035050a0f842ba825b031d038e55382011bbd00d601a8253050a3e0419f4035861204fc13483890a3a0f840148fd904a63e042e082c50abe019c67d8203027e09a42b0809d03e636342c884b30a6601ec01a80ef0226038c3a481f183e208c409b807904f507c643481f0806b094c2e082c50abe363401482851f0236c467d8203027e09a404e80d5006a2dcc052403587c200d42ee812284f7308c1d68d9884d31704162855f1b620f7c6fa42538b821e520f8cc79184613f46cc414b83b601ac0a541db9ff210ec0ed84a51a660af477e41db85060cfc21d8f8100d50746129848a826f04dc17441c18abe3a0a051c0a3172a) (ReplayFast.packedGroup 6 0xe4646810e80db05fc036403f807e29c2068c03f01a103de01f80f681db00fc0764053807e014a093c03f024d081601f8204848b00fc1224415807e111201ec03f0079101e01f8a7c880b00fc20d43f9807e12c21fac03f0bfd0aa601f82a887e700fc3e843db807e40f209ac03f02690f5601f8404814300fc05043d3807e0fca1e7c03f0f210f3601f8f2c879300fc5fc43c5807e2b821dac03f0ddd087601f821c876700fc7c743b1807e1a2a1d6c03f0d510eae01f86c4874700fc51743a1807e234a1cec03f14350e6e01f880e872700fc4534391807e246a1c7c03f12550e2601f8862870f00fc3bf4381807e1fd21bfc03f13410de601f890486eb00fc4e1436f807e1c921b4c03f0fad0d9e01f87d286c700fc402435f807e21ba1adc03f0f190d6601f87a686af00fc3b54339807e2962196c03f11110cae01f892c862f00fc5424315807e271a183c03f11e90bee01f8a3285f300fc52e42f5807e228a177c03f14090ba601f88c485cf00fc3b342e5807e23c216dc03f10750b1e01f88cc857b00fc3ae42ad807e1baa152c03f0e7d0a6e01f8798852f00fc3a34295807e1b62149c03f0e350a4601f86e084f700fc3884269807e15648168a7084c300fc541425b89da0062032c065003104960bf828b056202d484380e71f922a8208dc03f00520a14129827f0406046c53881b9140a00641bc8124840700fc3e0411b807e0a14502820317f21284014811b04a5080e01f828517f240d4014825304fe02d405d873f030e096c0ea82030559096e60090190b7a148c8284253807e20ca125c31d067908e666c8d9908ae364a11acaaf01cd08c61fa80e684570474730421b8b560a7c07f40618ace051201fc061007d083646c80e683830dfc0e042078846039a100ce6101cd07ee138832c83eb0dd400c41f1887200620f3cab90031042e28f85c9021507362e5818b0ad1071e2d3822d16f5070e45f8af683830e1c0e14119844216c2070c29f0b56038457f40d181a2281408c80b501763c7c39f41198b5604645028a5d15d228ca08cc52708e604620b7cd691aca115c66740b381661992043c087003104e603a8225188e0d8415c81cd1f5e05ba02ecaf71cfa06bc02e400d801a04e2062c00d018906a60068b048333003438f4197801a197a0c8c00d0ee106360068c2e82b3003479a4155801a3c520a8c00d0e4505260068fd682870034286413f801a2a2a09bc00d0bbd04ce0068ee0826300348024119801a2f72089c00d0a81042e00685be81ff00342b840fb867601e446a807f11d611f469340f790660a3447a40d1805220ca067c46d01cd00fe01f88db0ccd00fe173801901f6034401f80f7019e160400c8f0f1b8e110451040fb981621da07bc019139a3fba068c21b1b8d032e2c582c4818f13c400c40b186ee006204fc05d1cf9020e5a084470f3902061e78d4c80e70de400c4065887a122a021c17f091100fe16182e7168600fc30483e30ea900fe16182e7013e06bc01485a11049004625180cb094a129c1c59014801b004400685750ae615dc0398065008600dc1c683931ca63e7c0ff803f0105010e039800d0aea155c2a985730102010c0044081803200445e583a317a9010e0ff84de802300442d985b90a86010c00680fd001a15d42ab85530ae62f9400484df03fe2ec2021c07300220034088810b00862f9c5ce8b0d17c62cec04d825f04c210bc5834073802216e42d985430aea155c2a98573176a13740044043801a04440828af2801b00342ba85730aee010c00c80c71bd60e341f19055179e0eb40994065802240aa021cab300862a340328ab1084e4092032c5730aee114c00685750aee0f8c00c838d00e62ada021caa30b7616cc2b9857701fe03dc558849520a90036063808100ca00442ab85b90032083402180d101620f5c171800c81a30ebc1d98ab081632aa41da8bc8808715d400c80c70aee0e34021400d8b72004412b85750ae6003472e80b0818f020400c80c700e502c605882e4818f15d42bb838d0ae60f7422940b1802205445678ac5046a2b2a040c06501622adc5ab808117c902c655b80b100ca00445d18b57167e084c5f680ff04be06a458840b18ae615dc24884528103006400885750aee0ec41d58bc7172e0e341eb83c70c262b5a032c5570aa615cc03281f709c60204041ca7d16ce2dba040c06503ee154c2ab84e30102003433d40818aae16e4171406595462ed45d5805f875a0062028c3b30031004602f801103fa07ec55140119f3e004400c85750ae601440048b67050229f427c87aa80a302c42ab85b900a20b8c02f800d156d01467cf805f0ae6014453e405f802200642ba857700be0e341e3806507ae036c56e40658aea15dc1c683c7002200641d683d701b62b5a02fc04f00e60202008c0190aea15dc2bc82330022004c1018fb301050046119801100be00640328e590107020c039c0731c5a2aaa039c3a5075a2aa2032cadd15ae0eb4543405f83fa081c2a9855709c615cc2dc8bb516ce0b8c30a401180be08cc03980c7003215d42ab85530ae615dc0088bc707660ebc5558bcf03fa114c271800907c60192063cbd500e7006403983ad074e00445e5407380e62adc058c207176901ce00c83a9074a018c2dd85750aae154c2b985770af200445548b51179207f422981070922)) (q (ReplayFast.packedGroup 6 0x94c19583170cd23db458180091ed60bd2102c01b03c7089c16b41a5834a0b4a0e4c27507fa14f20cfce7f007d06462da802d0a3209a20c6c3230492047409682151d4105c602d82ee817300b4101405b805a080c02d80b9065205ba05cc0b91eda06442da805b065205bc17a40b9837216841c4837b0729016e0dc85a105ea039c0dc85a107d60a7c0b78349068e0e5415a82af02f2025c137837d06e602d405c84090a920a3c0b88327023a2c2c31a816b0e96016c1328433075905c610a831d1a462ab20b7c29f01ce00b409d83230492047410a816f007e06e41ca8b7d056a0dec1be837304e6102431a8aad048201a427f87d882df05b4035831682db0a7c13a8b030652092410a8b7d007e05b4203904104c2128c2a5416d9eca36da0b0c02d030e37445d7802d0246026617e80991899057e1ab838f09960da2068c11d1d2204b2053c3f1014e0ef422d84d708fa0cb2053c4d70711028624d8637077a05c2016c02d039a029c050826106c20cfa050c02904a600b40e6832b014204b417d83f1023a373c18a80a706520cca053c02d014e03441f390a481a30d3c01f80d104920a242b6829f024e3c24328826081a300b4050812d069e00fc10a822504c2126c1ee816c814f029c326802d014204b410e8261023a373c1ee8314814f0284096821d0532094c050831f051204b408e80a704c20abc6e781af04aa0c52053c29904a60a240508f490a3609e462340a1805a0d3c01f80d10142096410a822504c2126c0af816c814300b405090a5005a057c0168189005a11d40ae80b5069e00fc014825305523acc17740a18ade26dc19382150ad6158406885ab005a06340e6834f1d560f74053836b07ee0584050816f059e137a0b0c03f07920812053c0d10ade00b4193822108ea029c03781c903123732053c47502c2167405383fa81a300b423a8b27005a11d4037823507ea0f4c0e4402d805a0dfc0cf80d1062a0be417d83f5069e00fc1f3823105de10dc5aa402d81a20be401681e304c1095e17d81271e79078e18a83bd1b720bea016cf170059067e0168f17025a0474068831505f209840f1825681a305641ef85cd209a0342016c19f06fe04b4203834f007e0f6418b802d079223da1ecc095064615bc1fa419f833e098401681c1812a39a2016c34f062e002411281c10a3614f4136802d1d59067e1a784ff07b20c541ef83c9080e04d40cf43d989fe0be41ec81e383c60bea1ecc2ef07d60edc6ea434f81ce353433c826106ba0dc421d43439802101a073c12d06fe039a0afc18902bd00ce08e8032864b00a4129801d007e0c94665820285a301cc01f418b84a6080c0dc843e806741b4096401d970600cc00e802900f906160398df680fb094c05d82a480672bac177401d816a073423a818b02ba007408e8ddd00661cc41a781c6803b02d4436818b039a04ec57583430902065c1ec8e3b00f6007422082ed00fa0b445b1811b19de061460f4441816a21b423a81cd032e0f6471d8642887f09841018d5b060d075e0eb8162887b126c25e8bc307fa0fca21dcfe1062910e61bb8206885b15441f882fa852b0a5c57d8294885304741fa4427848a0aba212ca2904b62882211c23106ee107220cc40704b600fa1dbc2f908fa0bea1c3c029070e02c425c4387870219a41c34019876e00621d3c3a700310ea61d48018874b0e9400c43af875e00621cbc39700310ffe21e801887fb13dc00c43fb88aa0ffa073c46101cd0fd621680e683d307a4073412f825e039a096c12d01cd0f4e1fd80e6873b0ff4073437f88de039a1bbc46b01cd0cc623480e6834f16a407341a5834a069a0e3c5ab038d06ae28c81aa81cb0e0c07241eb806a01aa0d3c1eb034d00ee292806b00750c3e00c84f7201a00fa16dcedb05e90a9e4be853c80633b040188e02852702d45df428da01200fa140c02904a5067e0048db2813b0274140819f19790a062688418813b027465e84271b59067e0cf842709a636aa06ac01911aa03544678d9f11c909ee503803e848b0a3414582da82e30dfc4848388812b05c404a83e100520a0c089832a812b0254290832082e302542908f5507be02540b8867918a6101c01f8499035e0aa425e417187c20a0c0d7802907be0254194826103b605c4122811d025a039c12bc2ef20da0c52122c32705120776157825283830a9c1984171807e070473c8170812b0a0404a417193ce2444701827a812b0c741f0809506520a0c0ee815f02e1077618a8019044a076c01f837704c2413c29087c504ad0706122834906f105c617c832b1c060a920b6cb2f06290256140809505e60a0c19f409583820a0c0c781dd115a0254080810d1d3e0fd482a810f02da05c204ac1c10506063c0ee88ad03b614841ef833f0586025454f810e812b0064050838d1a8e358c6b68d69061e304c12f80f9020602546568c91013603aa0eec283067907062e385210a85044e17c810f0686070400c8113087a12120e0c66307a5044e48a8043873a010c149410f8a4211e40878075084616ac3cf811303ba0702211c41b021d04ae09580e688370c1c115c05d04a5078e1308b4d02971a74073410f84a609840a5803f0936043c07b8307062a0abc0d7828103c6085459786490456039a087c26105f61a7407383d307e2375418a40c98b9a00e6292844d0192) (ReplayFast.packedGroup 6 0x1061f0804105de0bec6fb843705f10106014805b06d201041ab8021072601b41da8e7c80db00a402d804106ae00841b48911014e02fc1bc404180b600a41b4837100da01041c9807d15ed01b6014805b12220ed448a8ae907c20e4202dc2ef0502016c020806d014e0c5405fc52106e20dec01f841f20360c1a053c35d05a101b6014805b00da010405383e10301029e1b881af2102028601f80958372080a036c2030902007c1b8806d00fb06bc0dc9081007d01b607b82ae80b7016c17783e106e2080c014807d04a601b4152407d8052207c1b783591f063b3c01f81af2101016e17780210052094c04a807d00b62ba41d0407d8052094c73e802900f90256010802904a6025403e8e7c812b0f84470406d817601b2046caf700b60ad200cc397018e0062042c3fd0fd1020659c835880ab13642034039835e06e40cf401f80c200b4091401385ee2d8c2c58d2b08063de42da85c1003e30746b983a71ad60f941e383d718e601546a880391a06004c26082e31aa200e468181cf05fe37c45c2401387ae00a41888fb303520db40098211053e329202ac3e5078e020201ccc7304760bfa00fcf790b822d8c17b8d2b07ca0f1c01c8c151ae201446b183d718d6007c6ba80811a9214d412f805504fa05dc0b5834881030a1c11980da80ab097c046403996c63de42e083e5078e0bdc79783a500be304c60d83d717ea305c7898039145200c42178bf317fa015407980f90bee2fec7158c048073134460f4031a21228a2011cf611a560a0c57a80230792098410a808504f500860108039010200c4041c231087102061988198806300a417c80bf065600b41528031052601f201cc02107be008404a8039053e092410a80a1023a02041308ea1062900e6014802d04a6020c1298039007e0204130849b004216ac38c83df014e044c48a40a1810209840108095007200fc2f88c8904b2094c10a83df0141020e03e812881030704010cacd0042049c0404021853e0082040c08104c20bd401482fb005a0cac1528039007e094c041812505f1008601c802d007e0cac1528081062e0984161802904a6032410a8a0720820f2429681ef1f9e0ca41a3834904ee05ec1148020819300e401f802d06560a9419382490dba04741948347069209b401e84711bce216c0d790c080430bcc0104081805200e401f802d04a60bbc03e80731d6500e614080810802076c01c4081805a0a9404082ee817f04cc177403985de00a41298679062e098401682a50656149415580bf053e046407084eb080e410410a814705f211c401c40bf826600b412982a505de0bd414582fb0cf2098409485a1016a06bc05f83150192095c1f883bd092e373c1df81410ca5032601685ab06ee08c40648d28826700b412982db054904a65a082f482172d04155807c80a70aac029829106be04a41c4810b019e0fac1d9840c82530af43b28eee81cf06bc0dc90d3007d01f603e82ee81c70a2c17a40df9aaa0e9c6ab40dd81622e9a068c0151fbe068205ccb0904c100ce030826100660572038cb39007d01ae15880b50305019e06f81d880c3001c28b800880b70ab405d82c6802311d4008805b05f22564242405b88f20bba008c475076e0dfa004c0090082004400382f500522c04129400980820044073800905de0fac003826105ea00a412985a1051606bc5bc8342808301ac0034011853e0044191832901723d8c0b840118052047400482ef000e02e4020801100d6008c0b8832904a605bc195404180b6010418c800680b704a408e829f000e128c332850700e20042020c02d000e16ac020848f00d601841ee85cc808304a4003804100ce0812020c11d00520046016813f0b56048c0cb826101ce002417783eb0172373c1bc838102da0dd2004c007001206bc01684650ada0042004c0290b5600240cb847902c2047407383b71b6a207c068839a8013001c0f580b904a60cac18b85a105ea0a7c0994007817200fc00480e301ce00a4003805b05f203741a583b701ba11e422e811d1ba201040bc8ffb21b5016e113803e800f00a405c803f000e016c25e814583720a0202dc54d02bd001e0a582ef00520514003803f07b60dec02d8378829700a401680070012048c28a80b9007e052c1db817105f60ca41f8845d023a0c8c144815e8297051405c803f0296094c0dc82a9072905c618b8b030655038e01680090246038c28a814507c9057e12981b903b9038e01680070012048c071815f073e282c2e6415f805205c2071c02902be06bc01f8407001200b409181df01c6047409681e31d4e145419c8e910745057e004802d024600a40af851503c606940b8c007007e094c0b8832a83c700540f141a5807e02e41298dc51ecd057e0168007005200240918221034a057a110c009028a001c01f80b90b9a0e7c112415f805a001c0148407017200fc2de82411b8a057c1108f2b10610906014802d007e101c24c814504820fcc1ea84bc8483001c203803f017225f414e822106d1089620382251d4e089e0dc8252844b20c41ea8f70844309d41534145800e00240ac83df0b99001e004802d028a0bd401f80b91eda001c12940098052094c01f80b9037200240c8831501620e5210ec3fd2075002605c803f00120bd47b6828080130a7c0148008826709d42c94009826616ac0cb80b9007e))) (q (q (ReplayFast.packedGroup 6 0x16c17a400d80ba009414082ab00460044202800d0582043a006c00300ba008c012801108f200fc2e6800d04c20bec18a82f9062e2d341fe801e80bb004401187af004901560118007060d00960118007060e080c0388280804700a4001832b054a008c129802500ba015203ecf37058206bc05c405d8006008457b8053035e0f1479b840480ab008c0018021060d00960018023004201340148253054a0c1c01f800305f60c5c0fd805306520f1419782f308560092029c13d06910136001832a808b39dc00840238006008c195802b80520a9401f8055062d0096026840712fa0e640124023804600ac01f4033862a02c401f402b862a00b4058802a805b080c0a2803e805700fc05c8a0b0bf2101a011c02b004600fc01982808047008c015c3a9007e0ff4001831707c600f424582f8804b40ec0da81bb008202dc13240238006008409a840700460ca478383c4804704d420380110046357c11983c7004a00ac61283a701b631ec3188d86805711dc088810502e500961198477078e07b40ff81f7184a011406d8dc5021231ea011c00300420cf200fc01104623f6c74b400380222bac17d8003076e017417c4003803e008c029802d00520044012802b00060984129824500fa0dc41c2843d007d01f6008820d016a0acc0d78a3d01410096016808f00a6009418a80b1062e0f441fe84bf00c62f0c0d7830104c100960d3802d00220b84001802904a6007c0118245002208c41bb826109363f2c0d7827f09de085418384290c91007e0118053005a00a4008802504a601f478b808304c20044093801f147a00fc24d80e30859007e1db8261003e06bc0688081007e02e459a83af090a0f3a040c0110fc20394858407d80fa009478b802c80fb098417d831500f60edc186407b81060042012c02b002200942af8053005a00a4129831704060c3c03d828c804b00a4029802d004a00fc0158253062e080c1fe807b9f46000c130402b80a60f92012c02d0b560044250802503aa071401584171b8a3ebc07f402b804a07140ea81af0052008c2de84c30022094c17a8b8f219d009601680112012300480c8e7f0b7a0dc41c5838303ca09840f683151fc208c40154023805a16340128023043d009603e802500f6146c1308527005a40d401f83fd178602c418a407d80a60c5a03dc02d00a640d401f802900f620c41f98af705c901ee0128029005a40d401f82ed07fa01f41cd807b103d01f61fe807d00f619a414d407d8102238203dc5b507fe074202ec3ff0909009602983e5005a40d4016805303de0bb402e8003005209fc129803f004a06bc0458353042a074c19485d7060d017601f8203005a014c160802904a606e4012c02515ee0f32029c02d00520044141805d214211dc029858d035a07bc732819b093d014e02e802d00221394850803f00a600a412981b9084d017608b8fb100520a0c166803f00a60c5405880b903720a52029c283040500b601682830406014c166802c80a700a401f840704a6106414e402d860600b41e48053108a012e025801080a70f945758010806719a4101402d805a00cc00884af0832004404183b7080a36ba019c01107760c92016c01115d60f94166803f0832101c24c8283070d00ae00d812f07e900461408011054a0aac019401180a600b4183805300ba014c0158533002207341f240538022014c03d826b190609b408d853b005501ee17782f900a6007c03e8085094200447c28eb5016a02340ea807b08420dc46fb82fa80f7061c2de852300f6058a046c1870606300480c85bd0a4609341504085805614cc037407d80a6235c57b801f060d01be1e483f880a70284015821d007d00ae0158303002100ae029802b00de0a040d7808c80a70c5c008828300de0a042d58f7b205e042c029406f80223ec418b402b80220c5c8178011062e0b3401f802900560d8c141835b037241542298cfe80570c5c00882cd007e01cc03790551bee00aa037c317205e0042015c31700220b3401f807305063ec4014828508221054078840b0fd200ac0dc81b30a8e153c1f683ef08320ec412e820b035a181c0f082c906cd01a657b85a100d101b67c2806180e60212020c27702fa0d32008c01100820a9202ac2530182080a020c02900670bbc17d8253082622e2008c041006601f4036832b05de0c54008820300aa0984581832900c20c1c14f818c80c30cac008820304c209d4185802904a6062c076803e80ab00cc030830700aa2bdc752825280ab01b403e804105de0c54008820300720a02008c01100420c1c014825301ee2bdc73e81af016a01bc136805504c200342e785cd042a43a46504055817e00fc29288ff00aa0942037c021060e00a41298e7d016a2bdc0d7832b00220d340bc816302ba018c037811d017a0984836812b017e033401f40bf87fa202205ec68f1bca00fa047c8ff007d01b60148253011e0254251806d0a323e1c57b4095817a00fc04a8af700d902f6014822b00d9023e014806d04560984014806d00fa080c10c8253011e0cac0738db6811f0984284840680db01b4183406982d20ad411e8243017a098c0478069066e18f42f640a7818e35ca03ec041062d01b60c88008806701b40048191003e0a0400882ef062a04a40c480b5006501b619583c5060e0a0400882b680b702d42ea87a30691) (ReplayFast.packedGroup 6 0x10c01480550b6a00fc2af8465035e35846978d590a0620b457b85a11071027602a85b5007e157c7fc858308c901e60218079010a027c04e8d26817303bc05c40bf88fa0072006c08300e60232005c00d001502be00680d48027003405740038026000a05ec0cb000502e600680fa806b00d400140b782a6000a05ac00d049502c6006818e8153059c00140938126000a053c00d06a9029600681bc8143088c001409f801a235204ace0f0005023e2888002811b00344724085801a23aa041c00d119d02067bc800280ff3cbc001407d9f52000a03dc00d067901c66fe800280df0034755406b9df6000a034cef50005019e006833e80cb00347394063898a000a02ec47f0005016e228800280ab377c00140538b16000a026c5890005012e2e08002808b003448a4043801a0cea020c2c5000500fe1338002807b0034490403b801a249201cc44f000500ce0068286805b0064387402b8612000a012c1cb00e600ba011c0030a2a2ad200ec003003a170401a8a4f0046096c7468a548047000c00e82bb0006008c00e8035149e279c0398029103e17047c0888b1eda1ea409883090a0235aa011c00d000600747c0807f067602a200ec02914b60074011813b103e296c4f3802500560dc483081f506ba148c3d48bad14aa031c0068a5b123a09d45818c570a5638cc52b819300d100ae4f38a1d03e237da012c003001a279c011881f14b6293c03983fd178612fc52b81af03721ea41848d6b071a027c09c88e08047207c3938023003202ec75a81f11439007600e80028047000c52d801d943a0f041848a55072e029a00cc00d13aa006400e89e680430e5c00fc25b1ae500761ff8da1122100668518002801b000c182802b001a00640bc8038801b000c56c802b086a007400f80211bee0dc40fa8073001a293a010c02b143a01b4512401f8006007456c8025086a29bc0c28a30803b000c012801f00462b6421a802106e2007475c873c803b000c0198ad90032040c015802d003a295450e80c7072e327a016c003003205e47cb8ad88043000c56c8023086a00b40fa8eb90041006600c803d00e607d41b8803b001b003400f8029005a12345748a24805b000c00f802315b210d401687091172268a01ec00300320dc42e28adf004a0034019803d13f21e3c063803f13e217ec0178536807f00cc00689f9018e0a74011403d804a00fa00cc019001a00f40128a02807f00345014019801a00f44ea8003007a00340198ad9086a00644fc403d807a008600f871d0042000a01ec00300462b6421a8eb8807700ec0158025007a0dc401683e4807b000c015800d13ce007475b8ad88077000c015800d13ce007456c84350075009601280028077079c20880731429007600e801f004600344f380bb0e4d00e6001800d15b210d424589e6804f2fec649805f192d00060008bf7074e188a00fc1871f62007c01583e4803f000c2e28b8302b2007c1784023804600a40068027100d008e014800d004607d440340238052008c3fb40339d0e000a011c029001a201c0138371004600a4412802d80062dac2af900a80572e0c001402780062b6421a80291bee2042011c003004600967c080268047000c014800d1706207c011806d100d008e014800d100601cc001800d0052200c406802185962b6200fcd2b0005004600a85050f95003680380028017063c052400987fe35ba003ca2913460374512400380160be40148007001a0024001801100420a941838253089a0afc18a8007002201141f3823114220484130400d80160024003834f06ba0c5418382f90022001c004806704a60d3c80d8e7d036e02d42b2837111a20f44031909709261892005c009000e000c00884810016019c1a7835d062a00ec17d825301ee069c23e806a8017000c240802305f50026014800306560034003800b07c20044004831504060a9418b82750055002e00482fb05f20a941ff8da08013002400680110016034c008837720a20832005c0090022000c003823103d6007c005814d029e108c086865b0e15007e00482010021002e00880090462001c00583831d2d002e0048235222a001a004c00700120f840f583b7003e001c0f583e1008500260068203062e09d4005800700220bec18a8b030652009400482a50057427c19a8afa804b0fc4003851704c2373c08e8dfa803f0f8417c82a507fe3c0a006c04b000d002e1018007060e002c1f082fb076e07ac1f88be10549002e183800704a6070c57b82f5206a00e40374007809a007c01f8003001600341fe802b05f60c5417c831707fe02c40148253091600f40038025060d00ae015800d083200fc1fe801f062a00b418b80b1141602e2015c00d083200fc1fe800300420f1401580b100fa0c5a015c01f06290036015800b00f60edc006803f09720bec17c83ff086100ae00f803280170f840054025872a0bac016400b8006002c010800700560132005c029004a0104005802d15ed0106026803f052e0724418400b803e00fc17382e9079a02c400540258022094c3d7801f009a00fc00882a5016e0eac18a8307062e02c457b8053008a07ec02081b503760cbc11883b90795007e001801f07ba0bec17c8023807a019200fc0950501003601180070502009400682ab083500360118007000600341e280550502004423c8e7d0656)) (q (ReplayFast.packedGroup 6 0x33bc04d80971b06000465a8d81058635d410b80eb008a09c421240078012001400082c3000e306c1048c0f04be002c07c82d5180a304404b816b0a260d1411b80890121002e0008053012a001401c8bfd0016304c01284ff0002304c0ba82c3182a0f941b2842f078e03a43038b590786305a005c17500920004161838d182a10bc0748e7118c60f5c5fa4007801200040298095000a00e407e8059021a002c006800f002216ac14f8da5026e0b740e58025006202d465381bf000e333c6b4842f012e2c72008c005020e016407e800100a6025400880bd0b6e0f9418d8e53014e183449480c4802300040298e3105be0c4c16c400f8016003400084ef01790036002810d00b203f40048e3b0dae003423d8005021a016407e800100a6025401c8435017a16d4007807b0ff617f40e58025005e01843f4840b07d21092007c2fd0109003623d800d1ba6026472e400d8002014c7808d7704360542005c005021a041c02c80fd001200e400582330146000402980950019002e004800100a60254005800f115e0f92007c005021a041c02c80fd0002014c04a8039001b0f94006800100a608540e3800f053e04dc31580bc801f00040298215038e029c0a4400d80ae05640d5822c8017001408681070002014c04a83e50016015c05e400b849e0024002810d020e03f40008053012a00e4005800d004a1464190400d80020b0c6568c9118d2055c671400b805200040298095000a00e421a837106820ae40e5801d005e01b4208874501761b32004c00100a602540028039086a0204001807d1cfe16d42db80fd00b2041c086841f08ca0b740d18371104e02cc03d80b505fa04bc04586d7014614e4004840b005d002600082c3196a3264677815718e9001e6a88d47096e33f2000c001015200d40258005005200e4006800904b600840038810801300340008009000a03f407980a9004e00e4014882913f2035c039800b007d00360008009000a03f407980a9004e00e401a8029144a29942468397001635cc60a8051007d002e004800501e603e457e815b000203f401c80a9006a00a483e838d0f962bc475140018016001402d801b07ca00042918211003200ca000c009000a016c077803908b202ac5f583e500ce003400580f901e62bf400d80290422083c00880650f3e01bc000801303d2021c11c400d89c2002e033801f009a001400480f901e6016c57e801b008216dc0ae800b0012001400f804d008216b401c801b002a003c00b80ab015a3d0407f84a108b200fc006803a803f0024077801503e5006e00480fd000900660e780b702c9002600c802303aa071400f8009006a001421a83e50632006c00e802d017e1212016c0cf073a081a011c019004611942af80410b6e107c05b8fd90f9600dc2b5801f0012001408380b3023a019c10381f3017e3a4408f8d271105008e00c8009006a148c1f2401f803201ac5148019006a21f45188019006a00241f280c70a463f6403381f320250066021803d0032001400f8a2504b6008c0258039000f275443e8073000a10d47b68bb70f36001c0a18eb90e39008e21a803913aa0184518401f800a00e40028435003e224c0c28870803f00f41cb8023003e27c2011c03d072e00640118d73018e3c82011c0430012007457480bb07d20a2c01e8397012a1574016872f008e0dfc5bc802314d5011e05f8d708087001421a8029104a00e44038185102100f600c8005086a299401c89f9030a28a2016c005086a061200cc00901520f940028039003202a4004804d008216dc2da80470b5a001421a802d00ea08fc7ce81550ba6075a016c009009a01042db8047000a10d401680690ad6081c242803d017e0ff4512403d8a7a121405f804504ea1e6a016c0290152001421a8831140629bc3df8073022900660548005086a00a4021801914de01540164019808e010c0028435003200f4245817f0e5d0156039873d1d7220c200cc005086a018400c8712808f002400e40438072001201fcd6b1ac6017c609403b81be3042004c05b000b01fc002805d00760014022839700c600140228009003900c66ba80251ac500160338071000a06543e783a90f8d0016047800500c60f92002c05d0086023c00281fd00aa00fc03185b50b6e15842af8033040e0b8c02c804707ae091c1a88759015e020c03b809300623652023c0550b6e00fc2b082070ac60174021861d01b203bc03c8323023a011a002c0710009021616b812280e30234042803f0ac201542db85b500fe018c021805d011e0f940588207047e01c406c907d03e602e2046c06300fe00fc2b1806700ba0c8c124811d1b7602c4096804780c601740238a291d222952042c07f00ce00fc2b1807f00860174047808504920c8c6dd8afd011a00cc105408d987a163a042c08f006601fc0218029010a14140778029008601fc02e8c3d03be067403c4085805200fc2af856100aa16dc2da807f02f2010c02e8213041603d40808dd3083a118c04e808d001a021412d840e813b018c02a85b5007e157c23180c3143a122c0498082808701fc01f856300aa010c2da855f1ff2119417180a4812716941d48d408107362c6c48d911a76140c2d2404380aa16d401f855f0842018c047884b007e157c7fc80550b6a10841b88fd900fe027411780430126027c4eb80828087) (ReplayFast.packedGroup 2 0xac00080a10002000c002800100a607bc02c82a2800b0004002804f000500160008053000a001c00580fd036207e47808d770011002e0018000800f000400380030002014c00280fd03fa3c046bb82d90013086c03d40078002014c04a80050012001c60f8d5301fa041c0868cb51932))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27223 : (runProg 6 (evenMask 217) (s27223,get4 s27223 0) p27223).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h69 h76 h84 h94 h100 h103 h104 h107 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u39 := (R u103 Z1977 103)
  have u101 := (R u104 (R u103 (R u71 Z2007 71) 103) 104)
  have u99 := (R u104 (R u103 (R u71 Z2010 71) 103) 104)
  have u111 := (R u104 (R u103 (R u71 Z2012 71) 103) 104)
  have u119 := (R u104 (R u103 (R u71 Z2013 71) 103) 104)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s27223 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5378,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1007 84),Z5786,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2136,Z6764,Z2136,Z2136⟩,Z3388⟩,⟨⟨(R u7 Z304 7),(R (R Z5487 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1221 84),(R (R Z5870 u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2454,(R (R Z7020 u99 99) u116 116),Z2454,Z2454⟩,Z4259⟩,⟨⟨(R u76 Z583 76),(R (R (R Z5597 u63 63) u100 100) u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u76 Z1436 76),Z6192,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2731,(R (R Z7528 u28 28) u111 111),Z2731,Z2731⟩,(R (R (R Z5001 u63 63) u100 100) u127 127)⟩,⟨⟨(R Z779 u12 12),(R Z5702 u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1744,(R Z6466 u99 99),Z1744,Z1744⟩,⟨(R u57 Z3022 57),(R (R (R Z7767 u28 28) u111 111) u119 119),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5403,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1054,(R Z5804 u107 107),Z1054,Z1054⟩,⟨Z2187,Z6848,Z2187,Z2187⟩,Z3489⟩,⟨⟨(R u1 Z398 1),(R (R Z5507 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),Z5988,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2535 121),Z7173,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4555 u107 107)⟩,⟨⟨Z609,(R (R Z5642 u63 63) u127 127),Z609,Z609⟩,⟨(R Z1495 u94 94),(R Z6268 u99 99),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 Z2813 126),(R Z7603 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z5035 u63 63) u127 127)⟩,⟨⟨(R u65 Z845 65),(R Z5723 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1791 u39 39),(R Z6524 u111 111),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z3120,(R (R Z7801 u99 99) u116 116),Z3120,Z3120⟩,(R (R Z5291 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5443 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5831 u63 63) u127 127),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2250,Z6888,Z2250,Z2250⟩,Z3611⟩,⟨⟨(R Z462 u12 12),Z5535,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1340 u94 94),Z6040,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2596,(R Z7288 u116 116),Z2596,Z2596⟩,(R (R Z4719 u63 63) u127 127)⟩,⟨⟨Z657,(R Z5665 u100 100),Z657,Z657⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R Z6344 u116 116),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R u104 Z2924 104),(R Z7658 u116 116),(R u104 Z2924 104),(R u104 Z2924 104)⟩,(R Z5196 u100 100)⟩,⟨⟨(R u84 Z891 84),(R (R Z5749 u63 63) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1893 u39 39),(R Z6592 u111 111),(R Z1893 u39 39),(R Z1893 u39 39)⟩,(R u126 Z3301 126),(R (R Z5312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5461,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),Z5854,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2342 u101 101) u111 111),(R Z6961 u28 28),(R (R Z2342 u101 101) u111 111),(R (R Z2342 u101 101) u111 111)⟩,Z3823⟩,⟨⟨Z486,(R (R Z5571 u63 63) u127 127),Z486,Z486⟩,⟨Z1392,Z6108,Z1392,Z1392⟩,⟨(R (R (R Z2662 u99 99) u116 116) u119 119),(R Z7413 u28 28),(R (R (R Z2662 u99 99) u116 116) u119 119),(R (R (R Z2662 u99 99) u116 116) u119 119)⟩,Z4964⟩,⟨⟨(R Z703 u94 94),(R (R (R Z5686 u63 63) u100 100) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1658 u94 94),(R Z6412 u28 28),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2956 121),(R (R Z7740 u28 28) u119 119),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z5227⟩,⟨⟨Z917,Z5770,Z917,Z917⟩,⟨(R u104 (R u103 Z2064 103) 104),(R (R Z6672 u101 101) u119 119),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,Z3351,(R Z5355 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5382 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1017 84),(R Z5790 u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2151,Z6810,Z2151,Z2151⟩,Z3425⟩,⟨⟨(R u7 Z314 7),Z5492,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1235,Z5956,Z1235,Z1235⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z7072 u28 28),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,(R Z4279 u107 107)⟩,⟨⟨(R u76 Z588 76),Z5610,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z6208 u99 99),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7537 u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R (R Z5011 u63 63) u127 127)⟩,⟨⟨(R u76 Z797 76),(R (R (R Z5706 u63 63) u100 100) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1757,(R Z6484 u111 111),Z1757,Z1757⟩,⟨(R u121 Z3046 121),(R (R Z7776 u99 99) u101 101),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z5272⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5411 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R (R Z5810 u63 63) u107 107) u127 127),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2198,(R Z6856 u99 99),Z2198,Z2198⟩,Z3501⟩,⟨⟨(R u65 Z424 65),(R (R Z5520 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1282,Z5998,Z1282,Z1282⟩,⟨(R u121 Z2544 121),(R Z7217 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R Z4613 u107 107)⟩,⟨⟨Z631,(R (R Z5649 u63 63) u127 127),Z631,Z631⟩,⟨Z1553,(R Z6292 u119 119),Z1553,Z1553⟩,⟨Z2821,(R (R Z7630 u111 111) u116 116),Z2821,Z2821⟩,Z5042⟩,⟨⟨(R u65 Z854 65),(R (R Z5731 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1826,(R Z6536 u28 28),Z1826,Z1826⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7817 u116 116) u119 119),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z5297 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5447 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,(R (R Z5837 u63 63) u127 127),Z1108,Z1108⟩,⟨Z2259,(R Z6895 u101 101),Z2259,Z2259⟩,Z3645⟩,⟨⟨Z472,Z5545,Z472,Z472⟩,⟨(R (R Z1363 u28 28) u155 155),Z6052,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R Z2610 u116 116),Z7299,(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R Z4925 u100 100)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5669 u100 100),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6358,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2941 57),(R (R Z7690 u28 28) u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z5207 u63 63) u127 127)⟩,⟨⟨Z899,(R Z5753 u107 107),Z899,Z899⟩,⟨Z1931,Z6614,Z1931,Z1931⟩,(R u126 Z3305 126),Z5319⟩⟩,⟨⟨⟨Z269,Z5467,Z269,Z269⟩,⟨(R u7 Z1148 7),Z5858,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2377 126),(R Z6993 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3868⟩,⟨⟨(R Z518 u12 12),Z5578,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u76 Z1423 76),Z6128,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2667,(R Z7449 u28 28),Z2667,Z2667⟩,Z4976⟩,⟨⟨(R u7 Z713 7),(R Z5690 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),(R Z6424 u99 99),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2960 121),(R (R Z7745 u28 28) u111 111),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z5234 u63 63) u127 127)⟩,⟨⟨(R Z942 u20 20),Z5774,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u57 Z2086 57),(R (R Z6704 u111 111) u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3357,(R Z5360 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5389 u63 63) u107 107) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5794 u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6839 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3443⟩,⟨⟨(R u7 Z337 7),Z5497,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1245 57),Z5968,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u104 Z2498 104),(R Z7129 u28 28),(R u104 Z2498 104),(R u104 Z2498 104)⟩,(R (R Z4311 u63 63) u127 127)⟩,⟨⟨(R u76 Z592 76),(R (R Z5616 u63 63) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1464,(R Z6226 u116 116),Z1464,Z1464⟩,⟨(R Z2770 u101 101),(R (R Z7590 u28 28) u99 99),(R Z2770 u101 101),(R Z2770 u101 101)⟩,Z5019⟩,⟨⟨Z811,Z5712,Z811,Z811⟩,⟨(R Z1761 u100 100),(R Z6496 u28 28),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z3071,(R (R Z7781 u99 99) u119 119),Z3071,Z3071⟩,(R Z5278 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5416 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1075 u69 69) u87 87),(R (R (R Z5815 u63 63) u107 107) u127 127),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R Z2210 u171 171),(R (R Z6867 u99 99) u116 116),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3517⟩,⟨⟨(R u65 Z431 65),(R Z5525 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6014,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2551 121),(R (R Z7254 u28 28) u111 111),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4643⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5656 u100 100),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1558,Z6308,Z1558,Z1558⟩,⟨(R (R Z2850 u39 39) u63 63),(R (R Z7646 u28 28) u101 101),(R (R Z2850 u39 39) u63 63),(R (R Z2850 u39 39) u63 63)⟩,Z5047⟩,⟨⟨Z869,Z5738,Z869,Z869⟩,⟨Z1833,(R Z6554 u28 28),Z1833,Z1833⟩,⟨(R u126 Z3198 126),(R (R (R Z7831 u99 99) u111 111) u119 119),(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z5303⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5451 u100 100),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1124 u94 94),Z5844,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u76 Z2287 76),(R Z6900 u119 119),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3661⟩,⟨⟨(R u76 Z478 76),(R Z5553 u107 107),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1373,Z6060,Z1373,Z1373⟩,⟨Z2619,(R (R Z7356 u28 28) u101 101),Z2619,Z2619⟩,(R (R Z4936 u63 63) u127 127)⟩,⟨⟨Z682,(R (R Z5673 u100 100) u107 107),Z682,Z682⟩,⟨Z1638,Z6370,Z1638,Z1638⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7695 u28 28) u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R Z5213 u107 107)⟩,⟨⟨(R u84 Z904 84),(R Z5758 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R Z6642 u99 99) u111 111),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,Z3319,Z5324⟩⟩,⟨⟨⟨Z291,(R (R Z5472 u63 63) u127 127),Z291,Z291⟩,⟨Z1191,(R (R Z5862 u63 63) u127 127),Z1191,Z1191⟩,⟨(R u126 Z2386 126),(R (R Z6998 u28 28) u111 111),(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R Z4087 u107 107)⟩,⟨⟨(R u76 Z574 76),Z5584,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1427,(R Z6148 u101 101),Z1427,Z1427⟩,⟨Z2672,(R Z7458 u111 111),Z2672,Z2672⟩,(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R u7 Z720 7),(R Z5694 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,(R Z6444 u116 116),Z1712,Z1712⟩,⟨(R u121 Z2964 121),(R (R (R Z7751 u28 28) u99 99) u111 111),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z5251 u100 100)⟩,⟨⟨Z958,(R (R Z5778 u63 63) u127 127),Z958,Z958⟩,⟨(R u57 Z2095 57),Z6715,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3375,(R Z5364 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5399,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,(R Z5799 u107 107),Z1032,Z1032⟩,⟨Z2180,(R Z6844 u28 28),Z2180,Z2180⟩,Z3470⟩,⟨⟨Z387,(R (R Z5502 u63 63) u127 127),Z387,Z387⟩,⟨(R u121 Z1268 121),Z5978,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2509 57),(R (R Z7136 u28 28) u119 119),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R u76 Z597 76),Z5635,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1484,Z6248,Z1484,Z1484⟩,⟨(R u126 Z2806 126),(R (R Z7595 u28 28) u116 116),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z5026 u107 107)⟩,⟨⟨(R u1 Z825 1),(R (R Z5716 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1779,(R Z6508 u99 99),Z1779,Z1779⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z7794 u111 111) u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,(R Z5283 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5427,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,Z5826,Z1082,Z1082⟩,⟨Z2244,(R (R Z6883 u116 116) u119 119),Z2244,Z2244⟩,Z3546⟩,⟨⟨Z450,(R Z5530 u100 100),Z450,Z450⟩,⟨(R Z1336 u94 94),(R Z6024 u116 116),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7261,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R (R Z4671 u63 63) u127 127)⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5661 u100 100),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1580,(R Z6328 u101 101),Z1580,Z1580⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7652,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,Z5052⟩,⟨⟨Z882,Z5744,Z882,Z882⟩,⟨Z1876,(R (R Z6568 u28 28) u119 119),Z1876,Z1876⟩,(R u126 Z3204 126),Z5308⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z5455 u107 107),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u7 Z1132 7),Z5850,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2313,(R Z6936 u28 28),Z2313,Z2313⟩,Z3706⟩,⟨⟨(R u76 Z482 76),Z5564,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1388,(R Z6080 u101 101),Z1388,Z1388⟩,⟨Z2631,(R Z7368 u116 116),Z2631,Z2631⟩,Z4950⟩,⟨⟨Z693,(R (R Z5678 u100 100) u107 107),Z693,Z693⟩,⟨(R Z1653 u94 94),(R Z6400 u119 119),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2952 121),(R (R Z7735 u28 28) u101 101),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z5218⟩,⟨⟨Z908,Z5764,Z908,Z908⟩,⟨(R u104 Z1966 104),(R (R Z6650 u99 99) u119 119),(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3323,(R (R Z5351 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5478 u107 107),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1203 u20 20),Z5866,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u126 Z2393 126),(R Z7006 u111 111),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z4239⟩,⟨⟨(R u76 Z579 76),(R Z5591 u100 100),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u84 Z1431 84),Z6176,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2680,(R Z7491 u28 28),Z2680,Z2680⟩,(R Z4996 u100 100)⟩,⟨⟨Z758,(R Z5698 u100 100),Z758,Z758⟩,⟨Z1726,Z6452,Z1726,Z1726⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7763 u28 28) u111 111),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z5255 u100 100)⟩,⟨⟨(R u84 Z999 84),(R (R Z5782 u63 63) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u121 Z2119 121),Z6733,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3382,(R Z5373 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5379,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1008 84),(R (R Z5787 u63 63) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2138,(R Z6777 u116 116),Z2138,Z2138⟩,Z3413⟩,⟨⟨(R u7 Z305 7),Z5489,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1223,(R (R Z5871 u63 63) u127 127),Z1223,Z1223⟩,⟨Z2461,(R Z7058 u28 28),Z2461,Z2461⟩,(R Z4267 u100 100)⟩,⟨⟨(R u76 Z585 76),Z5598,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z6196 u28 28),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2735,(R (R Z7529 u28 28) u116 116),Z2735,Z2735⟩,Z5002⟩,⟨⟨(R Z780 u12 12),(R Z5703 u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1746,(R Z6468 u99 99),Z1746,Z1746⟩,⟨(R u57 Z3032 57),(R (R (R Z7768 u28 28) u116 116) u119 119),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z5268 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5405,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1056,(R Z5805 u107 107),Z1056,Z1056⟩,⟨Z2188,(R Z6853 u111 111),Z2188,Z2188⟩,Z3491⟩,⟨⟨(R u65 Z415 65),(R (R Z5508 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R Z5990 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2538 121),Z7179,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z4583⟩,⟨⟨Z620,Z5645,Z620,Z620⟩,⟨(R Z1496 u94 94),(R Z6272 u101 101),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2815 126),(R Z7604 u119 119),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z5037⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1820,(R Z6526 u116 116),Z1820,Z1820⟩,⟨(R Z3121 u116 116),(R Z7812 u111 111),(R Z3121 u116 116),(R Z3121 u116 116)⟩,Z5293⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5444 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5833,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2253,Z6890,Z2253,Z2253⟩,Z3613⟩,⟨⟨(R u76 Z467 76),Z5536,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1341,Z6044,Z1341,Z1341⟩,⟨Z2605,(R Z7289 u119 119),Z2605,Z2605⟩,(R (R Z4727 u63 63) u127 127)⟩,⟨⟨Z663,(R Z5666 u100 100),Z663,Z663⟩,⟨Z1606,(R Z6348 u119 119),Z1606,Z1606⟩,⟨(R (R Z2926 u116 116) u119 119),(R Z7659 u119 119),(R (R Z2926 u116 116) u119 119),(R (R Z2926 u116 116) u119 119)⟩,Z5200⟩,⟨⟨(R u84 Z892 84),Z5750,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1894 u39 39),(R Z6596 u116 116),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u126 Z3302 126),(R Z5315 u100 100)⟩⟩,⟨⟨⟨Z247,Z5462,Z247,Z247⟩,⟨(R u7 Z1143 7),Z5855,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2345 u101 101) u111 111),(R Z6972 u28 28),(R (R Z2345 u101 101) u111 111),(R (R Z2345 u101 101) u111 111)⟩,Z3824⟩,⟨⟨Z491,Z5575,Z491,Z491⟩,⟨Z1393,Z6112,Z1393,Z1393⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z7445 u28 28),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R Z704 u94 94),(R Z5687 u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1659,Z6416,Z1659,Z1659⟩,⟨(R u121 Z2957 121),(R (R Z7741 u28 28) u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z5228⟩,⟨⟨(R Z938 u20 20),Z5771,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z2070 104),(R Z6690 u111 111),(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3352,(R Z5356 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5383 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5791 u107 107),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6811 u99 99),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3427⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R (R Z5493 u63 63) u127 127),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R u57 Z1239 57),Z5960,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z7074,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,Z4305⟩,⟨⟨(R u76 Z589 76),Z5611,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1447,(R Z6212 u101 101),Z1447,Z1447⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7568 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z5012 u107 107)⟩,⟨⟨Z800,(R (R (R Z5707 u63 63) u100 100) u127 127),Z800,Z800⟩,⟨Z1758,(R Z6486 u116 116),Z1758,Z1758⟩,⟨(R u121 Z3048 121),(R Z7778 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z5273⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5413,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5812 u107 107),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2200,Z6859,Z2200,Z2200⟩,Z3503⟩,⟨⟨(R u65 Z427 65),(R Z5522 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,(R Z6002 u99 99),Z1288,Z1288⟩,⟨(R u121 Z2547 121),(R Z7220 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4615 u107 107)⟩,⟨⟨Z632,Z5650,Z632,Z632⟩,⟨Z1554,Z6296,Z1554,Z1554⟩,⟨Z2826,(R (R Z7631 u111 111) u119 119),Z2826,Z2826⟩,Z5044⟩,⟨⟨(R u65 Z856 65),Z5733,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1827,(R (R Z6542 u28 28) u99 99),Z1827,Z1827⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7828 u99 99) u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z5298⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5448 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,Z5838,Z1114,Z1114⟩,⟨Z2280,Z6897,Z2280,Z2280⟩,Z3647⟩,⟨⟨Z473,Z5546,Z473,Z473⟩,⟨(R (R Z1364 u28 28) u155 155),Z6054,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2611,(R Z7300 u99 99),Z2611,Z2611⟩,Z4932⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5670 u100 100),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6360,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2945 57),(R (R Z7691 u28 28) u101 101),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z5210 u100 100)⟩,⟨⟨(R u84 Z901 84),(R Z5754 u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z6622 u116 116),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,(R u126 Z3306 126),Z5320⟩⟩,⟨⟨⟨Z270,Z5468,Z270,Z270⟩,⟨(R u7 Z1149 7),(R (R Z5859 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2380 126),(R (R Z6994 u28 28) u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R Z4075 u100 100)⟩,⟨⟨Z519,(R (R Z5580 u63 63) u127 127),Z519,Z519⟩,⟨Z1424,(R Z6132 u28 28),Z1424,Z1424⟩,⟨Z2668,(R (R Z7450 u28 28) u111 111),Z2668,Z2668⟩,Z4977⟩,⟨⟨(R u7 Z714 7),(R Z5691 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),(R Z6428 u101 101),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2961 121),(R (R Z7746 u28 28) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z5245⟩,⟨⟨(R u84 Z945 84),Z5775,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u57 Z2089 57),(R (R Z6708 u111 111) u119 119),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3359,(R Z5361 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5390,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R (R Z5795 u63 63) u107 107) u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2164,(R Z6840 u28 28),Z2164,Z2164⟩,Z3445⟩,⟨⟨(R u7 Z339 7),(R (R Z5498 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1248 57),Z5972,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2499,(R (R Z7130 u28 28) u99 99),Z2499,Z2499⟩,(R (R Z4367 u63 63) u127 127)⟩,⟨⟨(R u76 Z593 76),(R Z5622 u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6232 u119 119),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2771 u101 101) u119 119),(R (R Z7591 u28 28) u101 101),(R (R Z2771 u101 101) u119 119),(R (R Z2771 u101 101) u119 119)⟩,(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R u1 Z814 1),Z5713,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u100 100),Z6500,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z3079,(R (R Z7785 u101 101) u116 116),Z3079,Z3079⟩,(R Z5279 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5417 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1076,Z1076⟩,⟨(R Z2213 u171 171),(R (R Z6872 u101 101) u116 116),(R Z2213 u171 171),(R Z2213 u171 171)⟩,Z3519⟩,⟨⟨Z436,(R Z5526 u100 100),Z436,Z436⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z6018 u111 111),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2560,(R (R Z7255 u28 28) u116 116),Z2560,Z2560⟩,(R (R Z4647 u63 63) u127 127)⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5658 u100 100),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1574,(R Z6312 u28 28),Z1574,Z1574⟩,⟨Z2878,(R Z7648 u28 28),Z2878,Z2878⟩,Z5048⟩,⟨⟨Z871,Z5741,Z871,Z871⟩,⟨Z1834,(R (R Z6560 u28 28) u111 111),Z1834,Z1834⟩,⟨(R u126 Z3200 126),(R (R (R Z7832 u99 99) u116 116) u119 119),(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z5304⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5452 u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1126 u94 94),Z5845,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6922 u28 28),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3663⟩,⟨⟨(R u76 Z479 76),(R Z5557 u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1379,(R Z6064 u28 28),Z1379,Z1379⟩,⟨Z2620,(R (R Z7359 u28 28) u111 111),Z2620,Z2620⟩,(R Z4940 u100 100)⟩,⟨⟨Z683,(R (R Z5675 u100 100) u107 107),Z683,Z683⟩,⟨Z1640,(R Z6374 u99 99),Z1640,Z1640⟩,⟨(R u121 Z2949 121),(R (R Z7696 u28 28) u119 119),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z5214⟩,⟨⟨(R u84 Z905 84),(R Z5759 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u104 Z1961 104),(R (R Z6644 u99 99) u111 111),(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z3320,Z5325⟩⟩,⟨⟨⟨Z292,(R Z5473 u107 107),Z292,Z292⟩,⟨Z1196,Z5863,Z1196,Z1196⟩,⟨(R u126 Z2388 126),(R (R Z6999 u28 28) u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z4115⟩,⟨⟨(R u76 Z576 76),(R (R Z5585 u63 63) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6154,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2674,(R Z7459 u116 116),Z2674,Z2674⟩,(R Z4992 u100 100)⟩,⟨⟨(R u7 Z722 7),(R Z5695 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1720,(R Z6446 u119 119),Z1720,Z1720⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z7752 u28 28) u99 99) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z5252 u100 100)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5779,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2105,Z6716,Z2105,Z2105⟩,Z3376,Z5370⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5400,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1038,(R Z5800 u107 107),Z1038,Z1038⟩,⟨Z2183,(R (R Z6845 u28 28) u111 111),Z2183,Z2183⟩,Z3471⟩,⟨⟨(R u1 Z389 1),Z5504,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),Z5980,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2512 57),Z7137,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4485 u100 100)⟩,⟨⟨(R u76 Z598 76),Z5636,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1485,Z6252,Z1485,Z1485⟩,⟨(R u126 Z2807 126),(R (R Z7596 u28 28) u119 119),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z5027 u107 107)⟩,⟨⟨(R u1 Z827 1),(R Z5718 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1787 u39 39),(R Z6512 u101 101),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z7795 u111 111) u119 119),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,(R (R (R Z5284 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5429,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,(R (R Z5827 u63 63) u127 127),Z1088,Z1088⟩,⟨Z2245,Z6884,Z2245,Z2245⟩,Z3547⟩,⟨⟨Z459,(R (R (R Z5531 u63 63) u100 100) u127 127),Z459,Z459⟩,⟨(R Z1337 u94 94),(R Z6026 u119 119),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7262 u111 111),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R (R Z4689 u63 63) u127 127)⟩,⟨⟨Z652,(R (R (R Z5662 u63 63) u100 100) u127 127),Z652,Z652⟩,⟨(R (R Z1602 u79 79) u127 127),Z6334,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z7653 u99 99),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,Z5054⟩,⟨⟨Z884,Z5745,Z884,Z884⟩,⟨Z1877,Z6572,Z1877,Z1877⟩,(R u126 Z3205 126),(R (R Z5309 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5457,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5851 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6938,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3754⟩,⟨⟨Z483,(R (R Z5565 u63 63) u127 127),Z483,Z483⟩,⟨Z1389,(R Z6092 u111 111),Z1389,Z1389⟩,⟨Z2632,(R Z7375 u116 116),Z2632,Z2632⟩,(R Z4954 u100 100)⟩,⟨⟨(R Z699 u94 94),(R (R (R (R Z5679 u63 63) u100 100) u107 107) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1654 u94 94),Z6404,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2953 121),(R Z7737 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z5219⟩,⟨⟨Z909,Z5766,Z909,Z909⟩,⟨(R Z1975 u101 101),(R (R Z6652 u99 99) u119 119),(R Z1975 u101 101),(R Z1975 u101 101)⟩,Z3325,(R Z5352 u100 100)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5479 u107 107),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1205 u20 20),(R (R Z5867 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u126 Z2394 126),(R Z7007 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,(R (R Z4249 u63 63) u127 127)⟩,⟨⟨(R u76 Z580 76),(R Z5593 u100 100),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u76 Z1432 76),Z6180,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2683,(R Z7502 u28 28),Z2683,Z2683⟩,(R Z4997 u100 100)⟩,⟨⟨Z761,(R Z5699 u100 100),Z761,Z761⟩,⟨Z1729,(R Z6456 u28 28),Z1729,Z1729⟩,⟨Z3018,(R (R Z7764 u28 28) u116 116),Z3018,Z3018⟩,(R Z5256 u100 100)⟩,⟨⟨(R u84 Z1001 84),Z5783,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u121 Z2126 121),(R Z6738 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3384,Z5374⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5380,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1010 84),(R (R Z5788 u63 63) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2140,(R Z6783 u28 28),Z2140,Z2140⟩,Z3422⟩,⟨⟨(R u7 Z308 7),Z5490,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1226 84),(R (R Z5872 u63 63) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z7060,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,Z4271⟩,⟨⟨(R u76 Z586 76),Z5606,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u84 Z1438 84),Z6200,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2738,(R (R Z7530 u28 28) u119 119),Z2738,Z2738⟩,Z5009⟩,⟨⟨(R Z784 u12 12),(R (R (R Z5704 u63 63) u100 100) u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1755,(R Z6472 u101 101),Z1755,Z1755⟩,⟨(R u57 Z3033 57),Z7772,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z5270⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5407 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1058,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1058,Z1058⟩,⟨Z2194,(R Z6854 u116 116),Z2194,Z2194⟩,Z3498⟩,⟨⟨(R u65 Z418 65),(R Z5509 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),(R Z5992 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2541 121),Z7193,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z4587 u63 63) u127 127)⟩,⟨⟨Z621,(R (R Z5646 u63 63) u127 127),Z621,Z621⟩,⟨(R Z1497 u94 94),(R Z6284 u111 111),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u126 Z2816 126),(R Z7614 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z5040⟩,⟨⟨(R u65 Z849 65),Z5728,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1821,(R Z6528 u116 116),Z1821,Z1821⟩,⟨(R Z3123 u116 116),(R Z7813 u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩,Z5294⟩⟩,⟨⟨⟨Z87,(R (R Z5445 u100 100) u107 107),Z87,Z87⟩,⟨Z1103,(R (R Z5834 u63 63) u127 127),Z1103,Z1103⟩,⟨Z2254,(R Z6891 u28 28),Z2254,Z2254⟩,Z3642⟩,⟨⟨(R u76 Z469 76),Z5540,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1352,Z6046,Z1352,Z1352⟩,⟨(R Z2607 u116 116),(R Z7297 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R (R Z4729 u63 63) u127 127)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5667 u100 100),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1614,Z6354,Z1614,Z1614⟩,⟨(R u57 Z2939 57),(R (R Z7687 u116 116) u119 119),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z5205⟩,⟨⟨(R u84 Z894 84),(R (R Z5751 u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1897 u39 39),(R Z6600 u119 119),(R Z1897 u39 39),(R Z1897 u39 39)⟩,(R u126 Z3303 126),Z5316⟩⟩,⟨⟨⟨Z267,(R (R Z5463 u63 63) u127 127),Z267,Z267⟩,⟨(R u7 Z1145 7),(R (R Z5856 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2346 u101 101),(R Z6976 u101 101),(R Z2346 u101 101),(R Z2346 u101 101)⟩,Z3854⟩,⟨⟨(R Z514 u12 12),(R (R Z5576 u63 63) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1421,Z6120,Z1421,Z1421⟩,⟨(R (R (R Z2664 u99 99) u116 116) u119 119),(R (R Z7446 u28 28) u99 99),(R (R (R Z2664 u99 99) u116 116) u119 119),(R (R (R Z2664 u99 99) u116 116) u119 119)⟩,Z4972⟩,⟨⟨(R u7 Z707 7),(R Z5688 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),Z6418,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2958 121),(R (R Z7742 u28 28) u101 101),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z5229⟩,⟨⟨(R Z940 u20 20),Z5772,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R (R Z2082 u72 72) u100 100) 104),(R Z6694 u116 116),(R u104 (R (R Z2082 u72 72) u100 100) 104),(R u104 (R (R Z2082 u72 72) u100 100) 104)⟩,Z3353,(R Z5357 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5387 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5792 u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6816 u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3428⟩,⟨⟨(R u7 Z335 7),Z5494,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),Z5962,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u104 Z2491 104),(R Z7075 u99 99),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z4307⟩,⟨⟨(R u76 Z590 76),Z5612,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1459,Z6218,Z1459,Z1459⟩,⟨(R (R Z2766 u101 101) u119 119),(R Z7578 u28 28),(R (R Z2766 u101 101) u119 119),(R (R Z2766 u101 101) u119 119)⟩,Z5016⟩,⟨⟨(R u76 Z803 76),(R Z5708 u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1759 u100 100),(R Z6488 u116 116),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z3059 121),(R (R Z7779 u99 99) u111 111),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z5275⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5414 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1073 u69 69) u87 87),(R (R (R Z5813 u63 63) u107 107) u127 127),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2206,(R Z6861 u116 116),Z2206,Z2206⟩,Z3505⟩,⟨⟨(R u65 Z428 65),(R (R Z5523 u100 100) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1296,(R Z6004 u99 99),Z1296,Z1296⟩,⟨(R u121 Z2548 121),(R Z7249 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R (R Z4619 u63 63) u107 107) u127 127)⟩,⟨⟨Z635,(R (R Z5652 u63 63) u127 127),Z635,Z635⟩,⟨Z1555,Z6300,Z1555,Z1555⟩,⟨Z2829,(R Z7633 u28 28),Z2829,Z2829⟩,Z5045⟩,⟨⟨Z859,Z5736,Z859,Z859⟩,⟨Z1828,(R (R Z6544 u28 28) u99 99),Z1828,Z1828⟩,⟨(R u126 Z3195 126),(R (R Z7829 u99 99) u119 119),(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z5301⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5449 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1118,Z5841,Z1118,Z1118⟩,⟨(R u76 Z2281 76),(R Z6898 u111 111),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3649⟩,⟨⟨Z476,Z5549,Z476,Z476⟩,⟨(R (R Z1365 u28 28) u155 155),Z6056,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R Z2612 u116 116),(R Z7322 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4934⟩,⟨⟨Z679,(R (R (R Z5671 u63 63) u100 100) u127 127),Z679,Z679⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6364 u28 28),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2946 57),(R Z7693 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z5211⟩,⟨⟨(R u84 Z902 84),(R Z5755 u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R Z6632 u99 99) u101 101),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,(R Z3315 u127 127),Z5322⟩⟩,⟨⟨⟨Z272,Z5469,Z272,Z272⟩,⟨Z1182,Z5860,Z1182,Z1182⟩,⟨(R u126 Z2382 126),(R (R Z6995 u28 28) u101 101),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z4079⟩,⟨⟨(R u76 Z522 76),Z5582,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u84 Z1425 84),Z6136,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2669,(R (R Z7451 u28 28) u116 116),Z2669,Z2669⟩,(R (R Z4978 u63 63) u127 127)⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5692 u63 63) u100 100) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),(R Z6440 u111 111),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2962 121),(R (R Z7747 u28 28) u119 119),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z5248 u100 100)⟩,⟨⟨(R u84 Z947 84),Z5776,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u57 Z2091 57),(R (R Z6710 u116 116) u119 119),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3372,(R (R (R Z5362 u63 63) u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5395,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R Z5796 u107 107),Z1023,Z1023⟩,⟨Z2171,(R (R Z6841 u28 28) u99 99),Z2171,Z2171⟩,Z3446⟩,⟨⟨(R u7 Z340 7),Z5499,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1251 57),Z5974,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2503 u111 111),(R (R Z7134 u28 28) u111 111),(R Z2503 u111 111),(R Z2503 u111 111)⟩,(R (R Z4419 u63 63) u127 127)⟩,⟨⟨(R u76 Z595 76),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6236,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2800 126),(R Z7593 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z5022 u107 107)⟩,⟨⟨(R u1 Z817 1),Z5714,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1764 u100 100),Z6504,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7791 u111 111),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,(R Z5281 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5418,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1077,(R (R Z5822 u63 63) u127 127),Z1077,Z1077⟩,⟨Z2242,(R Z6879 u116 116),Z2242,Z2242⟩,Z3521⟩,⟨⟨Z440,(R Z5527 u100 100),Z440,Z440⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6020 u111 111),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2564,(R (R Z7256 u28 28) u119 119),Z2564,Z2564⟩,Z4667⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5659 u100 100),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R Z1578 u63 63),Z6316,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2885,(R (R Z7650 u28 28) u116 116),Z2885,Z2885⟩,Z5049⟩,⟨⟨Z873,(R (R Z5742 u63 63) u127 127),Z873,Z873⟩,⟨Z1838,(R (R Z6562 u28 28) u116 116),Z1838,Z1838⟩,⟨(R u126 Z3201 126),(R (R (R Z7852 u111 111) u116 116) u119 119),(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z5305⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z5453 u63 63) u100 100) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1127 u94 94),(R (R Z5846 u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2295,Z6924,Z2295,Z2295⟩,Z3665⟩,⟨⟨(R u76 Z480 76),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1384,Z6068,Z1384,Z1384⟩,⟨Z2623,Z7362,Z2623,Z2623⟩,Z4941⟩,⟨⟨Z687,(R (R Z5676 u100 100) u107 107),Z687,Z687⟩,⟨Z1641,(R Z6380 u101 101),Z1641,Z1641⟩,⟨(R u121 Z2950 121),(R Z7733 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z5215⟩,⟨⟨(R u84 Z906 84),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u104 Z1962 104),(R (R Z6646 u99 99) u116 116),(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z3321,(R (R Z5326 u63 63) u127 127)⟩⟩,⟨⟨⟨Z293,(R Z5474 u107 107),Z293,Z293⟩,⟨Z1197,Z5864,Z1197,Z1197⟩,⟨(R u126 Z2390 126),(R (R Z7000 u28 28) u119 119),(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R u76 Z577 76),(R (R Z5586 u63 63) u127 127),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u84 Z1429 84),(R Z6168 u119 119),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2677,(R Z7466 u116 116),Z2677,Z2677⟩,(R (R Z4993 u100 100) u107 107)⟩,⟨⟨(R u7 Z723 7),(R Z5696 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1723,(R Z6448 u119 119),Z1723,Z1723⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R (R Z7753 u28 28) u99 99) u119 119),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z5253 u100 100)⟩,⟨⟨(R u84 Z997 84),Z5780,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u121 Z2115 121),(R Z6721 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3378,Z5371⟩⟩⟩,⟨⟨⟨⟨Z35,Z5401,Z35,Z35⟩,⟨Z1046,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1046,Z1046⟩,⟨Z2185,(R (R Z6846 u28 28) u116 116),Z2185,Z2185⟩,Z3472⟩,⟨⟨(R u1 Z392 1),(R (R Z5505 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),Z5982,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2518 57),(R Z7142 u111 111),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4539⟩,⟨⟨Z599,(R (R Z5637 u63 63) u127 127),Z599,Z599⟩,⟨Z1487,(R Z6256 u28 28),Z1487,Z1487⟩,⟨(R u126 Z2809 126),Z7597,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R (R Z5028 u63 63) u107 107) u127 127)⟩,⟨⟨(R u65 Z840 65),(R Z5719 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1788 u39 39),Z6518,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z3118 u116 116),(R (R Z7796 u116 116) u119 119),(R Z3118 u116 116),(R Z3118 u116 116)⟩,Z5285⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5431 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5828,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2247,Z6886,Z2247,Z2247⟩,Z3606⟩,⟨⟨Z460,Z5532,Z460,Z460⟩,⟨Z1338,(R Z6028 u119 119),Z1338,Z1338⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z7276 u99 99) u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R (R Z4691 u63 63) u127 127)⟩,⟨⟨Z653,(R (R Z5663 u100 100) u107 107),Z653,Z653⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R Z6340 u111 111),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z7656,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,(R (R Z5055 u63 63) u127 127)⟩,⟨⟨(R Z885 u20 20),(R (R Z5746 u63 63) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1879,(R Z6576 u99 99),Z1879,Z1879⟩,(R u126 Z3207 126),Z5310⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5458,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5852 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6939 u99 99),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3756⟩,⟨⟨Z484,Z5566,Z484,Z484⟩,⟨Z1390,(R Z6094 u116 116),Z1390,Z1390⟩,⟨(R (R (R Z2660 u99 99) u116 116) u119 119),(R (R Z7381 u99 99) u116 116),(R (R (R Z2660 u99 99) u116 116) u119 119),(R (R (R Z2660 u99 99) u116 116) u119 119)⟩,(R Z4957 u107 107)⟩,⟨⟨(R Z701 u94 94),(R Z5680 u100 100),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1655 u94 94),Z6408,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u121 Z2954 121),(R (R Z7738 u28 28) u111 111),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z5220⟩,⟨⟨Z910,(R (R Z5767 u63 63) u127 127),Z910,Z910⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R Z6664 u101 101) u111 111),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,Z3326,(R Z5353 u100 100)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R (R Z5480 u63 63) u107 107) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1207 u20 20),(R (R Z5868 u63 63) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2402,(R Z7013 u111 111),Z2402,Z2402⟩,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R u76 Z581 76),(R Z5595 u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6184,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R Z2692 u20 20),(R Z7512 u28 28),(R Z2692 u20 20),(R Z2692 u20 20)⟩,(R Z4999 u100 100)⟩,⟨⟨Z772,(R Z5700 u100 100),Z772,Z772⟩,⟨Z1732,Z6460,Z1732,Z1732⟩,⟨(R u57 Z3020 57),(R (R Z7765 u28 28) u119 119),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z5257 u63 63) u100 100) u127 127)⟩,⟨⟨(R u84 Z1002 84),Z5784,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u121 Z2128 121),(R Z6754 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3385,Z5375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5381 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1013 84),(R Z5789 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2145,(R Z6808 u28 28),Z2145,Z2145⟩,Z3424⟩,⟨⟨(R u7 Z312 7),Z5491,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1232 u72 72) u87 87),Z5954,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7061 u99 99),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4275⟩,⟨⟨(R u76 Z587 76),(R (R Z5607 u63 63) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u76 Z1439 76),(R Z6206 u99 99),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7531,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z5010⟩,⟨⟨(R u76 Z796 76),(R Z5705 u100 100),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1756,Z6480,Z1756,Z1756⟩,⟨(R u57 Z3034 57),(R Z7774 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z5271⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5409,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1067,(R Z5808 u107 107),Z1067,Z1067⟩,⟨Z2196,(R Z6855 u119 119),Z2196,Z2196⟩,Z3500⟩,⟨⟨(R u65 Z422 65),Z5519,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),Z5996,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2542 121),(R Z7205 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4595 u107 107)⟩,⟨⟨Z625,Z5648,Z625,Z625⟩,⟨(R Z1498 u94 94),(R Z6288 u116 116),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2818 126),(R (R Z7615 u99 99) u111 111),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z5041 u63 63) u127 127)⟩,⟨⟨(R u65 Z851 65),Z5730,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,(R Z6532 u119 119),Z1822,Z1822⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z7815 u111 111) u116 116),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z5296⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5446 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,(R (R Z5836 u63 63) u127 127),Z1105,Z1105⟩,⟨Z2256,(R Z6894 u99 99),Z2256,Z2256⟩,Z3644⟩,⟨⟨(R u76 Z470 76),Z5544,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1358,Z6048,Z1358,Z1358⟩,⟨(R Z2608 u116 116),Z7298,(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R (R Z4731 u63 63) u127 127)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5668 u100 100),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6356,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2940 57),(R Z7689 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z5206⟩,⟨⟨Z897,(R (R Z5752 u63 63) u127 127),Z897,Z897⟩,⟨Z1924,(R Z6602 u99 99),Z1924,Z1924⟩,(R u126 Z3304 126),Z5317⟩⟩,⟨⟨⟨Z268,Z5466,Z268,Z268⟩,⟨(R u7 Z1146 7),Z5857,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2347 u101 101) u111 111),(R Z6982 u28 28),(R (R Z2347 u101 101) u111 111),(R (R Z2347 u101 101) u111 111)⟩,Z3866⟩,⟨⟨(R Z515 u12 12),Z5577,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u84 Z1422 84),Z6124,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2665 u99 99) u119 119),(R (R Z7447 u28 28) u101 101),(R (R Z2665 u99 99) u119 119),(R (R Z2665 u99 99) u119 119)⟩,Z4973⟩,⟨⟨(R u7 Z710 7),(R Z5689 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),(R Z6422 u99 99),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2959 121),(R Z7744 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z5233⟩,⟨⟨(R Z941 u20 20),(R (R Z5773 u63 63) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2083,(R Z6698 u119 119),Z2083,Z2083⟩,Z3355,(R Z5358 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5388 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5793 u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6829 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3430⟩,⟨⟨(R u7 Z336 7),Z5496,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1244 57),Z5964,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u104 Z2497 104),(R Z7097 u28 28),(R u104 Z2497 104),(R u104 Z2497 104)⟩,(R (R Z4309 u63 63) u127 127)⟩,⟨⟨(R u76 Z591 76),Z5615,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1461,(R Z6224 u111 111),Z1461,Z1461⟩,⟨(R (R Z2769 u101 101) u119 119),(R Z7589 u28 28),(R (R Z2769 u101 101) u119 119),(R (R Z2769 u101 101) u119 119)⟩,Z5018⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z5710,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R Z1760 u100 100),(R Z6492 u119 119),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z7780 u99 99) u116 116),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,(R (R Z5276 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5415,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1074 u69 69),(R Z5814 u107 107),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2207,(R Z6865 u99 99),Z2207,Z2207⟩,Z3506⟩,⟨⟨(R u65 Z430 65),(R Z5524 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6008 u101 101),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2550 121),(R (R Z7251 u28 28) u101 101),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4623⟩,⟨⟨Z644,(R (R Z5654 u100 100) u107 107),Z644,Z644⟩,⟨Z1556,Z6304,Z1556,Z1556⟩,⟨Z2838,(R Z7643 u28 28),Z2838,Z2838⟩,(R (R Z5046 u63 63) u127 127)⟩,⟨⟨Z864,(R (R Z5737 u63 63) u127 127),Z864,Z864⟩,⟨Z1832,(R (R Z6548 u28 28) u101 101),Z1832,Z1832⟩,⟨(R u126 Z3197 126),(R (R (R Z7830 u99 99) u111 111) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z5302 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z5450 u100 100),Z141,Z141⟩,⟨(R Z1123 u94 94),(R (R Z5842 u63 63) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u76 Z2284 76),(R Z6899 u116 116),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3651⟩,⟨⟨(R u76 Z477 76),(R (R Z5550 u63 63) u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1372,Z6058,Z1372,Z1372⟩,⟨Z2613,(R Z7354 u28 28),Z2613,Z2613⟩,Z4935⟩,⟨⟨Z680,(R (R Z5672 u100 100) u107 107),Z680,Z680⟩,⟨Z1637,Z6368,Z1637,Z1637⟩,⟨(R u57 Z2947 57),(R (R Z7694 u28 28) u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z5212⟩,⟨⟨(R u84 Z903 84),(R Z5757 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6638 u99 99),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z3318,Z5323⟩⟩,⟨⟨⟨Z290,Z5471,Z290,Z290⟩,⟨Z1184,(R (R Z5861 u63 63) u127 127),Z1184,Z1184⟩,⟨(R u126 Z2384 126),(R Z6997 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z4083⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R (R Z5583 u63 63) u127 127),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨(R u76 Z1426 76),Z6138,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2671,(R (R Z7452 u28 28) u119 119),Z2671,Z2671⟩,Z4989⟩,⟨⟨(R u7 Z719 7),(R Z5693 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1706 u99 99) u101 101),(R Z6442 u116 116),(R (R Z1706 u99 99) u101 101),(R (R Z1706 u99 99) u101 101)⟩,⟨(R u121 Z2963 121),(R (R Z7750 u28 28) u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z5249 u100 100) u107 107)⟩,⟨⟨(R u84 Z952 84),Z5777,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u57 Z2093 57),Z6713,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3373,Z5363⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5396 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1024,(R Z5798 u107 107),Z1024,Z1024⟩,⟨Z2177,(R (R Z6842 u28 28) u101 101),Z2177,Z2177⟩,Z3469⟩,⟨⟨(R u7 Z342 7),Z5500,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1265 121),Z5976,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2507,(R (R Z7135 u28 28) u116 116),Z2507,Z2507⟩,Z4463⟩,⟨⟨(R u76 Z596 76),(R (R Z5631 u63 63) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6244,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2803 126),(R (R Z7594 u28 28) u111 111),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z5023 u107 107)⟩,⟨⟨(R u1 Z823 1),Z5715,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1773,(R Z6506 u99 99),Z1773,Z1773⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7793 u119 119),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,(R Z5282 u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5419 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1079,Z5825,Z1079,Z1079⟩,⟨Z2243,(R (R Z6881 u111 111) u116 116),Z2243,Z2243⟩,Z3545⟩,⟨⟨Z446,(R Z5529 u100 100),Z446,Z446⟩,⟨Z1322,(R Z6022 u116 116),Z1322,Z1322⟩,⟨Z2576,(R Z7258 u99 99),Z2576,Z2576⟩,(R (R Z4669 u63 63) u127 127)⟩,⟨⟨(R Z650 u69 69),(R Z5660 u100 100),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1579 u63 63),Z6318,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R Z7651 u28 28) u119 119),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩,(R (R Z5050 u63 63) u127 127)⟩,⟨⟨Z881,Z5743,Z881,Z881⟩,⟨(R (R Z1839 u40 40) u164 164),(R (R Z6564 u28 28) u116 116),(R (R Z1839 u40 40) u164 164),(R (R Z1839 u40 40) u164 164)⟩,(R u126 Z3202 126),(R (R Z5306 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z5454,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1128 u94 94),(R (R Z5849 u63 63) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2310,(R Z6925 u99 99),Z2310,Z2310⟩,Z3670⟩,⟨⟨(R u76 Z481 76),Z5560,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1385,(R Z6074 u99 99),Z1385,Z1385⟩,⟨Z2626,(R Z7367 u111 111),Z2626,Z2626⟩,Z4947⟩,⟨⟨Z689,(R (R Z5677 u100 100) u107 107),Z689,Z689⟩,⟨Z1652,(R Z6394 u116 116),Z1652,Z1652⟩,⟨(R u121 Z2951 121),(R (R Z7734 u28 28) u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z5217⟩,⟨⟨Z907,Z5761,Z907,Z907⟩,⟨(R u104 Z1963 104),(R (R Z6648 u99 99) u116 116),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3322,Z5350⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5475 u107 107),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1202,(R (R Z5865 u63 63) u127 127),Z1202,Z1202⟩,⟨(R u126 Z2391 126),Z7001,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z4211⟩,⟨⟨(R u76 Z578 76),(R Z5588 u100 100),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u76 Z1430 76),Z6172,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2678,(R (R Z7472 u99 99) u116 116),Z2678,Z2678⟩,(R Z4995 u100 100)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5697 u63 63) u100 100) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1724,Z6450,Z1724,Z1724⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R (R Z7757 u28 28) u101 101) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z5254 u100 100)⟩,⟨⟨(R u84 Z998 84),Z5781,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u121 Z2117 121),Z6732,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3380,(R (R Z5372 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5402 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1049,(R Z5802 u107 107),Z1049,Z1049⟩,⟨Z2186,(R (R Z6847 u28 28) u119 119),Z2186,Z2186⟩,Z3488⟩,⟨⟨(R u1 Z396 1),Z5506,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1274 121),Z5984,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2524 57),(R (R Z7156 u99 99) u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R (R Z4551 u63 63) u127 127)⟩,⟨⟨Z606,Z5641,Z606,Z606⟩,⟨Z1490,Z6260,Z1490,Z1490⟩,⟨(R u126 Z2812 126),(R Z7598 u99 99),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z5031⟩,⟨⟨(R u65 Z843 65),(R Z5722 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1790 u39 39),Z6520,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R Z3119 u116 116),(R Z7799 u99 99),(R Z3119 u116 116),(R Z3119 u116 116)⟩,Z5290⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5442 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5829,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2248,Z6887,Z2248,Z2248⟩,Z3609⟩,⟨⟨(R Z461 u12 12),(R Z5533 u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1339 u94 94),Z6036,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z7277 u99 99) u119 119),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R (R Z4707 u63 63) u127 127)⟩,⟨⟨Z654,(R Z5664 u100 100),Z654,Z654⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R Z6342 u116 116),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨(R u104 Z2920 104),(R Z7657 u111 111),(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R (R Z5056 u63 63) u127 127)⟩,⟨⟨(R Z887 u20 20),Z5748,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1888,(R Z6580 u101 101),Z1888,Z1888⟩,(R u126 (R Z3210 u94 94) 126),(R (R Z5311 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5459,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),Z5853,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6949 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3800⟩,⟨⟨Z485,Z5570,Z485,Z485⟩,⟨Z1391,(R Z6100 u119 119),Z1391,Z1391⟩,⟨(R (R Z2661 u116 116) u119 119),(R Z7401 u28 28),(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩,Z4961⟩,⟨⟨(R Z702 u94 94),(R Z5682 u100 100),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1656 u94 94),(R Z6410 u28 28),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2955 121),(R (R Z7739 u28 28) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z5221 u63 63) u127 127)⟩,⟨⟨Z915,Z5769,Z915,Z915⟩,⟨(R u104 (R u103 Z2059 103) 104),(R (R Z6668 u101 101) u116 116),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,Z3327,(R (R Z5354 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u7 Z302 7),Z5483,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1219 84),Z5869,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2427 u39 39) u63 63),(R Z7014 u116 116),(R (R Z2427 u39 39) u63 63),(R (R Z2427 u39 39) u63 63)⟩,Z4255⟩,⟨⟨(R u76 Z582 76),(R Z5596 u100 100),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u84 Z1435 84),Z6188,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2719,(R Z7527 u28 28),Z2719,Z2719⟩,(R Z5000 u100 100)⟩,⟨⟨Z774,(R (R (R Z5701 u63 63) u100 100) u127 127),Z774,Z774⟩,⟨Z1743,Z6462,Z1743,Z1743⟩,⟨(R u57 Z3021 57),(R (R (R Z7766 u28 28) u111 111) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z5266⟩,⟨⟨(R u84 Z1004 84),(R (R Z5785 u63 63) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z2131 u107 107),(R Z6762 u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3386,Z5377⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27223 ok27223)
