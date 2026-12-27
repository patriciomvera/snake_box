import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s25947 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 128653330300956) (lf 155653) (lf 155653)) (node (lf 1450149) (lf 8634103157169387765832) (lf 1450149) (lf 1450149)) (node (lf 114912455614601) (lf 7453367395972985421850) (lf 114912455614601) (lf 114912455614601)) (lf 132507191877809)) (node (node (lf 918828892453707914) (lf 7822257255745224917044) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7583834161) (lf 9150612001129799385178) (lf 7583834161) (lf 7583834161)) (node (lf 62127843418185) (lf 7969903263730184568880) (lf 62127843418185) (lf 62127843418185)) (lf 16577847487)) (node (node (lf 12416376981) (lf 109963377180726) (lf 12416376981) (lf 12416376981)) (node (lf 136902151184565) (lf 1103512765085892696) (lf 136902151184565) (lf 136902151184565)) (lf 51683154083914) (lf 3244363)) (node (node (lf 1318945) (lf 7822320312737077985344) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 6272613637970259607564) (lf 15235326147) (lf 15235326147)) (lf 1876169) (lf 1117009265149542484))) (node (node (node (lf 1597579) (lf 9150395803058917769260) (lf 1597579) (lf 1597579)) (node (lf 102816082665643) (lf 125358016593996) (lf 102816082665643) (lf 102816082665643)) (node (lf 129206509478091) (lf 7969885240535582031904) (lf 129206509478091) (lf 129206509478091)) (lf 2023669)) (node (node (lf 401417) (lf 7822338320538517733428) (lf 401417) (lf 401417)) (node (lf 12148170915) (lf 9150666049822886068324) (lf 12148170915) (lf 12148170915)) (node (lf 14698586323) (lf 972891881070067792) (lf 14698586323) (lf 14698586323)) (lf 3227907)) (node (node (lf 972865490509791368) (lf 1035927976699150390) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 105015911211163) (lf 7305586267904576503816) (lf 105015911211163) (lf 105015911211163)) (lf 122610177917086) (lf 10470121500)) (node (node (lf 12013854883) (lf 12885606464) (lf 12013854883) (lf 12013854883)) (node (lf 112713432342723) (lf 1071957875780075532) (lf 112713432342723) (lf 112713432342723)) (lf 131407411962059) (lf 1117019160754192486))) (node (node (node (lf 13221568645) (lf 8633977040986658373676) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 126458065109076) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 7453277330577507614758) (lf 42336231399437) (lf 42336231399437)) (lf 8121147495)) (node (node (lf 14161240211) (lf 1116991671688151092) (lf 14161240211) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 1103478675124649996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 117112149942421) (lf 3277079)) (node (node (lf 120409073901723) (lf 7527172404258653405242) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575583) (lf 828759097586614280) (lf 12953575583) (lf 12953575583)) (lf 15772442787) (lf 12214951990)) (node (node (lf 12148121765) (lf 112163608428616) (lf 12148121765) (lf 12148121765)) (node (lf 8412634141899923931268) (lf 909828289731313684) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906676941) (lf 9150395794262824747036))) (node (node (node (lf 1646729) (lf 126455380754476) (lf 1646729) (lf 1646729)) (node (lf 1062946280693858444) (lf 15435874390) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 936861435992506508) (lf 936849888971980842) (lf 936861435992506508) (lf 936861435992506508)) (lf 991320)) (node (node (lf 12147925125) (lf 9150620987438333214772) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651925142) (lf 1103489672657010736) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1777753) (lf 3244331)) (node (node (lf 88521223348365) (lf 1026922976333447226) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691323553) (lf 7453376393276635529224) (lf 106115691323553) (lf 106115691323553)) (lf 531485236082262054) (lf 13422911560)) (node (node (lf 12282355879) (lf 1026930672914841672) (lf 12282355879) (lf 12282355879)) (node (lf 1646665) (lf 7674737329858134196246) (lf 1646665) (lf 1646665)) (lf 131407411994799) (lf 8486403079600620503068)))) (node (node (node (node (lf 548899) (lf 8634103132980131954716) (lf 548899) (lf 548899)) (node (lf 12416589961) (lf 9150620998433449492552) (lf 12416589961) (lf 12416589961)) (node (lf 13490495625) (lf 7674593220167616217120) (lf 13490495625) (lf 13490495625)) (lf 17248952529)) (node (node (lf 1302663) (lf 9150422829054728552500) (lf 1302663) (lf 1302663)) (node (lf 16174686383) (lf 126459138850916) (lf 16174686383) (lf 16174686383)) (node (lf 132505178595533) (lf 891820490707484740) (lf 132505178595533) (lf 132505178595533)) (lf 140753999085758)) (node (node (lf 14563942551) (lf 8855337975369133785142) (lf 14563942551) (lf 14563942551)) (node (lf 1581241) (lf 7305541231908302716936) (lf 1581241) (lf 1581241)) (lf 122610245066955) (lf 3318163)) (node (node (lf 12953329823) (lf 8412616123096857378880) (lf 12953329823) (lf 12953329823)) (node (lf 14161633475) (lf 7674566187574735667212) (lf 14161633475) (lf 14161633475)) (lf 2040009) (lf 125353654517846))) (node (node (node (lf 7158066364012550996100) (lf 9150404810258172526636) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167038635) (lf 9150621000632472748108) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410416439491) (lf 828753601907441700) (lf 120410416439491) (lf 120410416439491)) (lf 2023651)) (node (node (lf 663601) (lf 8486421107193269551156) (lf 663601) (lf 663601)) (node (lf 12282388627) (lf 1103469878763061256) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 7674755366246876266558) (lf 14698569875) (lf 14698569875)) (lf 3211529)) (node (node (lf 972878685320413320) (lf 9150566945342316298294) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 104466155389082) (lf 7305604282303086018568) (lf 104466155389082) (lf 104466155389082)) (lf 7181492323) (lf 864785695783780396)) (node (node (lf 8338730055520019054755) (lf 119859653066816) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182403) (lf 6272613642368306118676) (lf 125908377182403) (lf 125908377182403)) (lf 1071986469458690250) (lf 8412490002516081475612))) (node (node (node (lf 11074183301) (lf 9150503889449974857772) (lf 11074183301) (lf 11074183301)) (node (lf 26391299309580) (lf 8486529211176512684116) (lf 26391299309580) (lf 26391299309580)) (node (lf 42336164282380) (lf 909828290939273254) (lf 42336164282380) (lf 42336164282380)) (lf 7986798647)) (node (node (lf 46732801122309) (lf 8634058110177997701172) (lf 46732801122309) (lf 46732801122309)) (node (lf 30239992635415) (lf 1103478675661520916) (lf 30239992635415) (lf 30239992635415)) (lf 9002984002601856041108) (lf 3195163)) (node (node (lf 8043618172539944263818) (lf 109963645616186) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819292335) (lf 882806691161735176) (lf 12819292335) (lf 12819292335)) (lf 6778798116) (lf 1080966174479351866)) (node (node (lf 15369412773) (lf 8855355999663247949896) (lf 15369412773) (lf 15369412773)) (node (lf 56629748359235) (lf 7969885233938512265236) (lf 56629748359235) (lf 56629748359235)) (lf 1957999) (lf 8412535038512355262492))) (node (node (node (lf 1663115) (lf 8634112148975479734316) (lf 1663115) (lf 1663115)) (node (lf 16040468655) (lf 1035953265466703958) (lf 16040468655) (lf 16040468655)) (node (lf 14027448523) (lf 891813893100847152) (lf 14027448523) (lf 14027448523)) (lf 9445854497302812229816)) (node (node (lf 117108525670533) (lf 8412553067204515938358) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288719541) (lf 1103500667773452336) (lf 106115288719541) (lf 106115288719541)) (lf 66526426865737) (lf 3309887)) (node (node (lf 86321998758028) (lf 9150566947541339553850) (lf 86321998758028) (lf 86321998758028)) (node (lf 869299194036617376) (lf 7674755336560062316552) (lf 869299194036617376) (lf 869299194036617376)) (lf 9076870067985174806694) (lf 1080973871060746312)) (node (node (lf 8486322024707295297670) (lf 119860189937736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852103) (lf 828750302701420570) (lf 48933703852103) (lf 48933703852103)) (lf 16040911023) (lf 8486421093999130017820)))) (node (node (node (node (lf 1204357) (lf 8855473069064303984668) (lf 1204357) (lf 1204357)) (node (lf 828759099600830600) (lf 954875276960628812) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14564270217) (lf 7453277327278972731424) (lf 14564270217) (lf 14564270217)) (lf 9445818464107209818288)) (node (node (lf 1695903) (lf 7527172400960118521908) (lf 1695903) (lf 1695903)) (node (lf 16174817457) (lf 128658296356966) (lf 16174817457) (lf 16174817457)) (node (lf 131955422773448) (lf 999906881764573252) (lf 131955422773448) (lf 131955422773448)) (lf 2105593)) (node (node (lf 12416458901) (lf 9150503894947532996662) (lf 12416458901) (lf 12416458901)) (node (lf 1531963) (lf 6493920521460625080328) (lf 1531963) (lf 1531963)) (lf 122060489244874) (lf 3252619)) (node (node (lf 2617548835) (lf 9150485886046581620800) (lf 2617548835) (lf 2617548835)) (node (lf 46734412161093) (lf 7453250294686092181516) (lf 46734412161093) (lf 46734412161093)) (lf 60480320979018) (lf 1117012563684425818))) (node (node (node (lf 1409392645) (lf 9150449846254446313516) (lf 1409392645) (lf 1409392645)) (node (lf 129205167022243) (lf 14227783764) (lf 129205167022243) (lf 129205167022243)) (node (lf 8043708269824413548682) (lf 936849888569327652) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1859763)) (node (node (lf 10134659219) (lf 116560312827956) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 134702523547656) (lf 1482805) (lf 1482805)) (node (lf 48933972369429) (lf 7969930297422576746566) (lf 48933972369429) (lf 48933972369429)) (lf 3178773)) (node (node (lf 1270064574820999186) (lf 136351656640566) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 1432179870104240182) (lf 7453205256490795139080) (lf 1432179870104240182) (lf 1432179870104240182)) (lf 15504023779) (lf 954862086109429812)) (node (node (lf 55528894341157) (lf 136352327729216) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377215173) (lf 7453205263087864905748) (lf 125908377215173) (lf 125908377215173)) (lf 1071985919098699946) (lf 6715425576528734748700))) (node (node (node (lf 1122439) (lf 9150539918246993887276) (lf 1122439) (lf 1122439)) (node (lf 97318390292621) (lf 8634112170965712289876) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082829) (lf 1071957877524906022) (lf 114912724082829) (lf 114912724082829)) (lf 16712130743)) (node (node (lf 12147925139) (lf 126455917625396) (lf 12147925139) (lf 12147925139)) (node (lf 105015777091735) (lf 134702523744288) (lf 105015777091735) (lf 105015777091735)) (lf 52232775720983) (lf 3309861)) (node (node (lf 18143888236557) (lf 8855337977568157040698) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356162593) (lf 972878683709308936) (lf 35738356162593) (lf 35738356162593)) (lf 125909316706469) (lf 12886007872)) (node (node (lf 125906229436549) (lf 116561655005256) (lf 125906229436549) (lf 125906229436549)) (node (lf 1468229558448218178) (lf 7674566193072293806102) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 16175194347) (lf 9150422815860589019164))) (node (node (node (lf 9887797121271134789636) (lf 7379517383576880857140) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 12819226791) (lf 1117021358502264918) (lf 12819226791) (lf 12819226791)) (node (lf 13893198023) (lf 1071957878195994672) (lf 13893198023) (lf 13893198023)) (lf 17181868268)) (node (node (lf 1237015) (lf 7822284278442500816950) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 134704134553680) (lf 12953526455) (lf 12953526455)) (lf 136903762026697) (lf 3227973)) (node (node (lf 12819112095) (lf 136351925076026) (lf 12819112095) (lf 12819112095)) (node (lf 1153027619828400288) (lf 7969930263337716285448) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 1974503) (lf 1026932874287022156)) (node (node (lf 1368229) (lf 8855419050058031251528) (lf 1368229) (lf 1368229)) (node (lf 44535120437257) (lf 7453223280784909303834) (lf 44535120437257) (lf 44535120437257)) (lf 7584202800) (lf 9150539909450900865052)))) (node (node (node (node (lf 1335431) (lf 7379508371979579588652) (lf 1335431) (lf 1335431)) (node (lf 1342104577746755618) (lf 9150539935839179931724) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 1486237360156401730) (lf 936849888300892192) (lf 1486237360156401730) (lf 1486237360156401730)) (lf 811091)) (node (node (lf 270349) (lf 8412616116499787612212) (lf 270349) (lf 270349)) (node (lf 3959857203) (lf 136355146301546) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 999907981276201030) (lf 6107603027) (lf 6107603027)) (lf 17249018049)) (node (node (lf 12416458889) (lf 8855392018564662329398) (lf 12416458889) (lf 12416458889)) (node (lf 34088820293658) (lf 7453151213295266594824) (lf 34088820293658) (lf 34088820293658)) (lf 1826911) (lf 864776899690758172)) (node (node (lf 11476967587) (lf 8486457142587358347328) (lf 11476967587) (lf 11476967587)) (node (lf 97926681115943860034904130) (lf 891813890684928012) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 495454789460115498) (lf 15704580202))) (node (node (node (lf 4630814725) (lf 8043681230626878980140) (lf 4630814725) (lf 4630814725)) (node (lf 8633913990596238000266) (lf 1117009263874195540) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8634058124478159274122) (lf 7969903257133114802212) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2007269)) (node (node (lf 10403111059) (lf 8855392017465150701620) (lf 10403111059) (lf 10403111059)) (node (lf 3557064724) (lf 1103496267042521096) (lf 3557064724) (lf 3557064724)) (lf 46734747664404) (lf 3326229)) (node (node (lf 102814874558611) (lf 9150639002936354357302) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953575611) (lf 7453223270889304653832) (lf 12953575611) (lf 12953575611)) (lf 15772475619) (lf 1116991672963498036)) (node (node (lf 12148056227) (lf 9150666030031676768320) (lf 12148056227) (lf 12148056227)) (node (lf 125907840311429) (lf 7231916391796985692180) (lf 125907840311429) (lf 125907840311429)) (lf 15906726061) (lf 8412526031313100505116))) (node (node (node (lf 1122313) (lf 1116987273641639980) (lf 1122313) (lf 1122313)) (node (lf 792728653582860428) (lf 9150666041026793046100) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724033677) (lf 828759099868315690) (lf 114912724033677) (lf 114912724033677)) (lf 2039929)) (node (node (lf 117110136283283) (lf 8486529193584326639668) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642742935) (lf 134702523793446) (lf 105015642742935) (lf 105015642742935)) (lf 65427317907479) (lf 3260711)) (node (node (lf 17594132365324) (lf 8634031091878768312378) (lf 17594132365324) (lf 17594132365324)) (node (lf 35738289045536) (lf 7305793433487435923464) (lf 35738289045536) (lf 35738289045536)) (lf 1892455) (lf 954873081225707592)) (node (node (lf 161635054706722) (lf 8855392028460266979400) (lf 161635054706722) (lf 161635054706722)) (node (lf 8486430125394151096454) (lf 909828289865531414) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16175194319) (lf 7822320292945868685340))) (node (node (node (lf 112711552966797) (lf 100067638165556) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 131956025983066) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 7453376415266868084784) (lf 16040714439) (lf 16040714439)) (lf 17248936159)) (node (node (lf 12282159251) (lf 7527172402059630149686) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 1103512763743715396) (lf 16711622839) (lf 16711622839)) (lf 136354006204616) (lf 3260743)) (node (node (lf 14966579355) (lf 9150620990736868098106) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 6272586616372495335436) (lf 5033746499) (lf 5033746499)) (lf 16712081637) (lf 14228217940)) (node (node (lf 1515687) (lf 128656283091016) (lf 1515687) (lf 1515687)) (node (lf 119310502125765) (lf 891813891624452122) (lf 119310502125765) (lf 119310502125765)) (lf 17248952559) (lf 8634058096983858167836))))) (node (node (node (node (node (lf 548869) (lf 131951865233436) (lf 548869) (lf 548869)) (node (lf 12416491657) (lf 8855464086054305038408) (lf 12416491657) (lf 12416491657)) (node (lf 14027399365) (lf 7453376403172240179226) (lf 14027399365) (lf 14027399365)) (lf 16175177937)) (node (node (lf 1302667) (lf 102266661453876) (lf 1302667) (lf 1302667)) (node (lf 11879702701) (lf 9150621008329054142554) (lf 11879702701) (lf 11879702701)) (node (lf 7583965261) (lf 7969930285327948841008) (lf 7583965261) (lf 7583965261)) (lf 16577716415)) (node (node (lf 14563860629) (lf 8412616117599299239990) (lf 14563860629) (lf 14563860629)) (node (lf 1515701) (lf 1103512765488545886) (lf 1515701) (lf 1515701)) (lf 51683154083866) (lf 3178841)) (node (node (lf 4362346525) (lf 900825484362317888) (lf 4362346525) (lf 4362346525)) (node (lf 13624729795) (lf 828750301761896460) (lf 13624729795) (lf 13624729795)) (lf 16712081609) (lf 119855827861590))) (node (node (node (lf 1335443) (lf 7379517379178834346028) (lf 1335443) (lf 1335443)) (node (lf 129204361732267) (lf 136353133035596) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410282221763) (lf 7674755349754201849888) (lf 120410282221763) (lf 120410282221763)) (lf 2007267)) (node (node (lf 663561) (lf 918833285802065972) (lf 663561) (lf 663561)) (node (lf 12148170899) (lf 9150639029324633423974) (lf 12148170899) (lf 12148170899)) (node (lf 14295916739) (lf 999913478834339920) (lf 14295916739) (lf 14295916739)) (lf 3260675)) (node (node (lf 972878685320429716) (lf 1080963973643943990) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 102816351084699) (lf 7453160220494521352200) (lf 102816351084699) (lf 102816351084699)) (lf 1859683) (lf 1080949681804935196)) (node (node (lf 15235080355) (lf 1026926274868330560) (lf 15235080355) (lf 15235080355)) (node (lf 117111478853827) (lf 6272586620770541846548) (lf 117111478853827) (lf 117111478853827)) (lf 131407411962027) (lf 1080992562758418538))) (node (node (node (lf 10000375941) (lf 8855337969871575646252) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 128657088397396) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 855785095410728998) (lf 44535388872717) (lf 44535388872717)) (lf 8121147479)) (node (node (lf 7748434236364146507923) (lf 119858847760436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098977826827436180) (lf 134702523580428) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 119311307415701) (lf 3293463)) (node (node (lf 120409073868947) (lf 7822320309438543102010) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325111) (lf 7453277314084833198088) (lf 12819325111) (lf 12819325111)) (lf 8634112179769926238370) (lf 1116992772475125814)) (node (node (lf 11611185285) (lf 8412634141893413404744) (lf 11611185285) (lf 11611185285)) (node (lf 8412670170696942895236) (lf 936849887495585812) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906676909) (lf 7379517370382741323804))) (node (node (node (lf 1155211) (lf 128654404042796) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 15704342614) (lf 11879702699) (lf 11879702699)) (node (lf 1062963875027697804) (lf 1071957877793341482) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 16712130777)) (node (node (lf 14295408773) (lf 9150639001836842729524) (lf 14295408773) (lf 14295408773)) (node (lf 9076626847213796245654) (lf 1103490772168654896) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 48934106603593) (lf 3260715)) (node (node (lf 720662262378037388) (lf 1053944574500323386) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 141300197744817) (lf 7674737322161552801800) (lf 141300197744817) (lf 141300197744817)) (lf 531481387455791142) (lf 1026930675263766600)) (node (node (lf 15503581351) (lf 1035937872303800392) (lf 15503581351) (lf 15503581351)) (node (lf 44535120453701) (lf 7674755344256643710998) (lf 44535120453701) (lf 44535120453701)) (lf 16040943823) (lf 8855337961075482624028)))) (node (node (node (node (lf 1161964990027153412) (lf 8855464061865049227292) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1515697) (lf 8855491107652069310536) (lf 1515697) (lf 1515697)) (node (lf 14564335817) (lf 828755800662294560) (lf 14564335817) (lf 14564335817)) (lf 17248952497)) (node (node (lf 1433735) (lf 7379562419573154644020) (lf 1433735) (lf 1433735)) (node (lf 12953460909) (lf 128658162139236) (lf 12953460909) (lf 12953460909)) (node (lf 132505178579145) (lf 909834889216999492) (lf 132505178579145) (lf 132505178579145)) (lf 140753998954686)) (node (node (lf 14563860617) (lf 9150485880549023481910) (lf 14563860617) (lf 14563860617)) (node (lf 16711688377) (lf 7453115184498247565320) (lf 16711688377) (lf 16711688377)) (lf 122610245066907) (lf 3342687)) (node (node (lf 12953329821) (lf 8486403099391829803072) (lf 12953329821) (lf 12953329821)) (node (lf 15235375299) (lf 828752500785184780) (lf 15235375299) (lf 15235375299)) (lf 1117024664420122824) (lf 126452897726550))) (node (node (node (lf 1409359877) (lf 7379535393577343860780) (lf 1409359877) (lf 1409359877)) (node (lf 102816082649251) (lf 9150639015030982262860) (lf 102816082649251) (lf 102816082649251)) (node (lf 129206509461699) (lf 828755800930730020) (lf 129206509461699) (lf 129206509461699)) (lf 2023635)) (node (node (lf 1543675923) (lf 8633995059783214399540) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 1103472077786349576) (lf 12550824099) (lf 12550824099)) (node (lf 981901281160872082) (lf 7674737355146901635140) (lf 981901281160872082) (lf 981901281160872082)) (lf 3227913)) (node (node (lf 1269787) (lf 125356540198966) (lf 1269787) (lf 1269787)) (node (lf 102816283967642) (lf 7453178234893030866952) (lf 102816283967642) (lf 102816283967642)) (lf 6913024067) (lf 1035922481624170540)) (node (node (lf 1351717) (lf 9150566950839874437184) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 828750302298767380) (lf 117111747322053) (lf 117111747322053)) (lf 1071986469458690218) (lf 8486276978811053899804))) (node (node (node (lf 13221666949) (lf 954857684774584364) (lf 13221666949) (lf 13221666949)) (node (lf 24741830492172) (lf 8634103163766457532500) (lf 24741830492172) (lf 24741830492172)) (node (lf 43985633050636) (lf 936849888703545382) (lf 43985633050636) (lf 43985633050636)) (lf 7986667575)) (node (node (lf 10182836931262867980292) (lf 8855419039062914973748) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34638307581975) (lf 1103489670777962516) (lf 34638307581975) (lf 34638307581975)) (lf 1098995421161226388) (lf 3277083)) (node (node (lf 8043618172539877081226) (lf 8412616119798322495546) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819292319) (lf 891813890416492552) (lf 12819292319) (lf 12819292319)) (lf 55531914428452) (lf 1116994971498381370)) (node (node (lf 15369281669) (lf 9150503904843137646664) (lf 15369281669) (lf 15369281669)) (node (lf 56630687899719) (lf 7969930269934786052116) (lf 56630687899719) (lf 56630687899719)) (lf 62129856929895) (lf 8633895967397272535068))) (node (node (node (lf 1155085) (lf 9150620983040286703660) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 1053967664244621398) (lf 11745452199) (lf 11745452199)) (node (lf 14027448519) (lf 909828291610361904) (lf 14027448519) (lf 14027448519)) (lf 2105589)) (node (node (lf 117110136348821) (lf 9150422830154240180278) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639157) (lf 134703329247300) (lf 12416639157) (lf 12416639157)) (lf 1549287205854937160) (lf 3350935)) (node (node (lf 87971467526284) (lf 125356808634426) (lf 87971467526284) (lf 87971467526284)) (node (lf 1153027620231119024) (lf 7969903241739952013320) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15504023753) (lf 1117002667811340360)) (node (node (lf 11879637157) (lf 8412697192288196706376) (lf 11879637157) (lf 11879637157)) (node (lf 44535120453641) (lf 7010483408616565243930) (lf 44535120453641) (lf 44535120453641)) (lf 8855513644349823500462) (lf 9150503880653881835548)))) (node (node (node (node (lf 1335429) (lf 9150620974244193681436) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 116561923440716) (lf 1400875) (lf 1400875)) (node (lf 7969930299079227113608) (lf 882806692772347936) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 974947)) (node (node (lf 1695919) (lf 7822320306140008218676) (lf 1695919) (lf 1695919)) (node (lf 1080969475564880044) (lf 131956831289446) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 131955422757064) (lf 909835988728627270) (lf 131955422757064) (lf 131955422757064)) (lf 2105585)) (node (node (lf 14563942549) (lf 116560447045686) (lf 14563942549) (lf 14563942549)) (node (lf 34638576050203) (lf 828743704423596040) (lf 34638576050203) (lf 34638576050203)) (lf 122060489244826) (lf 3187075)) (node (node (lf 2885984291) (lf 9150503900445091135552) (lf 2885984291) (lf 2885984291)) (node (lf 55530505183301) (lf 828759097855049740) (lf 55530505183301) (lf 55530505183301)) (lf 60480320978986) (lf 15301927012))) (node (node (node (lf 4630618117) (lf 7527172396562072010796) (lf 4630618117) (lf 4630618117)) (node (lf 6862972516324592599178) (lf 1026937269984608340) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634004080183119200394) (lf 7969849213937586257956) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1728691)) (node (node (lf 10403094675) (lf 8412670159695316156468) (lf 10403094675) (lf 10403094675)) (node (lf 3557179428) (lf 1103489669972656136) (lf 3557179428) (lf 3557179428)) (node (lf 48933972254741) (lf 8191327255104513048646) (lf 48933972254741) (lf 48933972254741)) (lf 3195157)) (node (node (lf 1270064576834265106) (lf 8486529194683838267446) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 174826644299834) (lf 7674566185375712411656) (lf 174826644299834) (lf 174826644299834)) (lf 15772459235) (lf 98965106901044)) (node (node (lf 10773132750418740527108) (lf 8634103152771341254720) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111478853765) (lf 7453223277486374420500) (lf 117111478853765) (lf 117111478853765)) (lf 16175177963) (lf 7379508363183486566428))) (node (node (node (lf 1237127) (lf 11543429164) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 8855473099850629562452) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 7969876236634862157862) (lf 112713566560397) (lf 112713566560397)) (lf 2023655)) (node (node (lf 14295408787) (lf 128654940913716) (lf 14295408787) (lf 14295408787)) (node (lf 105015642841255) (lf 134702523777060) (lf 105015642841255) (lf 105015642841255)) (lf 48934106488855) (lf 3162407)) (node (node (lf 15944730714125) (lf 9150485882748046737466) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362584112) (lf 999900281473581064) (lf 4362584112) (lf 4362584112)) (lf 15906676933) (lf 1053947875249963072)) (node (node (lf 8412526040113556504708) (lf 8412670170690432434248) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1468229559387742274) (lf 828753600967917590) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 132507192090831) (lf 105563585773596))) (node (node (node (lf 95118293049477) (lf 7527091336166825705524) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452263) (lf 1117024657037197398) (lf 16040452263) (lf 16040452263)) (node (lf 14966972619) (lf 7453340386469849055280) (lf 14966972619) (lf 14966972619)) (lf 17249001711)) (node (node (lf 152835740327954) (lf 864791189785149494) (lf 152835740327954) (lf 152835740327954)) (node (lf 12953526455) (lf 134704671424600) (lf 12953526455) (lf 12953526455)) (lf 14564368585) (lf 3342661)) (node (node (lf 14966595743) (lf 8486529196882861523002) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 6272559594774731063308) (lf 1597507) (lf 1597507)) (lf 16711999689) (lf 1117004867103031372)) (node (node (lf 12416589991) (lf 9150566955237920948296) (lf 12416589991) (lf 12416589991)) (node (lf 48933166948361) (lf 828753601236353050) (lf 48933166948361) (lf 48933166948361)) (lf 62129789599792) (lf 10469687324)))) (node (node (node (node (lf 1597575) (lf 98967589650476) (lf 1597575) (lf 1597575)) (node (lf 1342130966025822242) (lf 13690912844) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 1486246156249423938) (lf 7453340377673756033056) (lf 1486246156249423938) (lf 1486246156249423938)) (lf 811059)) (node (node (lf 401421) (lf 8486403092794760036404) (lf 401421) (lf 401421)) (node (lf 3959873587) (lf 136355548954736) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 936859785516154954) (lf 6107619411) (lf 6107619411)) (lf 17248952513)) (node (node (lf 14563942537) (lf 9150539923744552026166) (lf 14563942537) (lf 14563942537)) (node (lf 32438948806682) (lf 7674512142180183867400) (lf 32438948806682) (lf 32438948806682)) (lf 192420910940246) (lf 900805696441352220)) (node (node (lf 12013838499) (lf 8634031095177303195712) (lf 12013838499) (lf 12013838499)) (node (lf 97926090784102505085681668) (lf 909828289194442764) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 131407546245323) (lf 16644104312))) (node (node (node (lf 9463472261) (lf 109962706092076) (lf 9463472261) (lf 9463472261)) (node (lf 8633913991695749628042) (lf 8634058127770183745620) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1679437) (lf 7969930278730879074340) (lf 1679437) (lf 1679437)) (lf 2007253)) (node (node (lf 12013723795) (lf 9150539922645040398388) (lf 12013723795) (lf 12013723795)) (node (lf 99517816152213) (lf 1103500665089097736) (lf 99517816152213) (lf 99517816152213)) (lf 48384216432660) (lf 3162391)) (node (node (lf 120407060603027) (lf 9150666024534118629430) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691372703) (lf 828753600028393480) (lf 106115691372703) (lf 106115691372703)) (lf 15504007363) (lf 954863185621057590)) (node (node (lf 15369281699) (lf 7822338331533634011208) (lf 15369281699) (lf 15369281699)) (node (lf 125908377182341) (lf 7453277320681902964756) (lf 125908377182341) (lf 125908377182341)) (lf 16175177957) (lf 8486313007608072929308))) (node (node (node (lf 145140366778372) (lf 119858310889516) (lf 145140366778372) (lf 145140366778372)) (node (lf 1062946280693907620) (lf 14630469718) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130306155323533) (lf 7453277332776530870314) (lf 130306155323533) (lf 130306155323533)) (lf 8121139288)) (node (node (lf 10537312389) (lf 8634103146174271488052) (lf 10537312389) (lf 10537312389)) (node (lf 135802505322647) (lf 1103500667102363686) (lf 135802505322647) (lf 135802505322647)) (lf 65426780905495) (lf 3309863)) (node (node (lf 88521223397525) (lf 8855392020763685584954) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362469408) (lf 7453367386077380771848) (lf 4362469408) (lf 4362469408)) (lf 65428391780423) (lf 954873081494143048)) (node (node (lf 11745419427) (lf 9150539933640156676168) (lf 11745419427) (lf 11745419427)) (node (lf 1035937878814244998) (lf 936849887629803542) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16175194287) (lf 900805693153017884))) (node (node (node (lf 774704907278172292) (lf 8633895980591412068404) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362477613) (lf 136354072559706) (lf 4362477613) (lf 4362477613)) (node (lf 16040845519) (lf 7674737344151785357360) (lf 16040845519) (lf 16040845519)) (lf 17248936127)) (node (node (lf 819742003734659206) (lf 7822320307239519846454) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16711622839) (lf 1103500669249847366) (lf 16711622839) (lf 16711622839)) (lf 1794139) (lf 3293511)) (node (node (lf 12819095703) (lf 9150639005135377612858) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 828747003226963980) (lf 13356277955) (lf 13356277955)) (lf 16175112393) (lf 1026937272601968724)) (node (node (lf 1368201) (lf 131954818023496) (lf 1368201) (lf 1368201)) (node (lf 110514274869385) (lf 909828290133966874) (lf 110514274869385) (lf 110514274869385)) (lf 16175194321) (lf 9150566931048665137180))))) (node (node (node (node (node (lf 286739) (lf 136349911810076) (lf 286739) (lf 286739)) (node (lf 1515685) (lf 9150611991234194735176) (lf 1515685) (lf 1515685)) (node (lf 114912455598217) (lf 7674755346455666966554) (lf 114912455598217) (lf 114912455598217)) (lf 16175177905)) (node (node (lf 1433739) (lf 8412553066105004310580) (lf 1433739) (lf 1433739)) (node (lf 132503030849709) (lf 9150639022727563657306) (lf 132503030849709) (lf 132503030849709)) (node (lf 7583965257) (lf 909831590682116158) (lf 7583965257) (lf 7583965257)) (lf 16040845503)) (node (node (lf 10805764233) (lf 8486403093894271664182) (lf 10805764233) (lf 10805764233)) (node (lf 16711622837) (lf 5460866824533992112136) (lf 16711622837) (lf 16711622837)) (lf 51683154018330) (lf 3211609)) (node (node (lf 10805829789) (lf 8043681241621995257920) (lf 10805829789) (lf 10805829789)) (node (lf 14161600707) (lf 7010483400919983849484) (lf 14161600707) (lf 14161600707)) (lf 2040049) (lf 1106006))) (node (node (node (lf 1597587) (lf 7822239236948668891180) (lf 1597587) (lf 1597587)) (node (lf 102815948431523) (lf 9150611993433217990732) (lf 102815948431523) (lf 102815948431523)) (node (lf 129206375243971) (lf 7969930276531855818784) (lf 129206375243971) (lf 129206375243971)) (lf 2007251)) (node (node (lf 401441) (lf 112162266251316) (lf 401441) (lf 401441)) (node (lf 12550856883) (lf 9150666053121420951658) (lf 12550856883) (lf 12550856883)) (node (lf 14295916691) (lf 1071971072872398928) (lf 14295916691) (lf 14295916691)) (lf 3318163)) (node (node (lf 972878684649324680) (lf 1116992771199778870) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 104466155454634) (lf 7969669054559328321544) (lf 104466155454634) (lf 104466155454634)) (lf 6913040483) (lf 1116978478555529244)) (node (node (lf 12013887651) (lf 1053947873035206720) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289283) (lf 7010456383720266088468) (lf 117111747289283) (lf 117111747289283)) (lf 131407411765419) (lf 1117021359777448042))) (node (node (node (lf 11074117765) (lf 9150485875051465343020) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 131955623329876) (lf 26941055082509) (lf 26941055082509)) (node (lf 43985633099844) (lf 882806693175001126) (lf 43985633099844) (lf 43985633099844)) (lf 8121147447)) (node (node (lf 1220629) (lf 8412697181293080428596) (lf 1220629) (lf 1220629)) (node (lf 1098979476296204436) (lf 1103490769752735756) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1098997070630109380) (lf 3326231)) (node (node (lf 6862900449933387776138) (lf 900822185827434554) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325103) (lf 7969786148149640167432) (lf 12819325103) (lf 12819325103)) (lf 1876069) (lf 864793392365174842)) (node (node (lf 15369347237) (lf 8486421118188385828936) (lf 15369347237) (lf 15369347237)) (node (lf 8412670172895966150788) (lf 7305793440084505690132) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906480301) (lf 7527091322972686172188))) (node (node (node (lf 1269899) (lf 136350985551916) (lf 1269899) (lf 1269899)) (node (lf 11879702695) (lf 16107044950) (lf 11879702695) (lf 11879702695)) (node (lf 1062962225558880396) (lf 7969849217236121141290) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 17249018073)) (node (node (lf 14295670933) (lf 9150666023434607001652) (lf 14295670933) (lf 14295670933)) (node (lf 9076653869361651826838) (lf 1103492971191943216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 66526426882133) (lf 3309867)) (node (node (lf 87971467575444) (lf 1080966172667199546) (lf 87971467575444) (lf 87971467575444)) (node (lf 141300197744801) (lf 7969885227341442498568) (lf 141300197744801) (lf 141300197744801)) (lf 16040911047) (lf 1026930675532202056)) (node (node (lf 15503646887) (lf 1080973869248593992) (lf 15503646887) (lf 15503646887)) (node (lf 48933166964805) (lf 7969930271034297679894) (lf 48933166964805) (lf 48933166964805)) (lf 16040943791) (lf 9150485866255372320796)))) (node (node (node (node (lf 1106053) (lf 9150611967044938924060) (lf 1106053) (lf 1106053)) (node (lf 1450121) (lf 9150639012831959007304) (lf 1450121) (lf 1450121)) (node (lf 119311039013001) (lf 7674611234566125731872) (lf 119311039013001) (lf 119311039013001)) (lf 16174948529)) (node (node (lf 1695879) (lf 105565196386356) (lf 1695879) (lf 1695879)) (node (lf 16174686381) (lf 131956697071716) (lf 16174686381) (lf 16174686381)) (node (lf 114912791199944) (lf 936856486981271620) (lf 114912791199944) (lf 114912791199944)) (lf 140753462083774)) (node (node (lf 14564139159) (lf 112162400469046) (lf 14564139159) (lf 14564139159)) (node (lf 16711688377) (lf 5534689829625983565832) (lf 16711688377) (lf 16711688377)) (lf 122610245001371) (lf 3244399)) (node (node (lf 105563922088092) (lf 8633977051981774651456) (lf 105563922088092) (lf 105563922088092)) (node (lf 8338874188302428700867) (lf 828753600296828940) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1925227) (lf 126453166162006))) (node (node (node (lf 2483101701) (lf 9150422824656682041388) (lf 2483101701) (lf 2483101701)) (node (lf 129204361715875) (lf 9150666036628746534988) (lf 129204361715875) (lf 129204361715875)) (node (lf 129207314800843) (lf 828759099465662500) (lf 129207314800843) (lf 129207314800843)) (lf 2023603)) (node (node (lf 1812111379) (lf 9150503893848021368884) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 1103473177297993736) (lf 12550824083) (lf 12550824083)) (node (lf 1744981) (lf 7969885260326791331908) (lf 1744981) (lf 1744981)) (lf 3260681)) (node (node (lf 50031738724379) (lf 128655075131446) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 828750301493461000) (lf 1564735) (lf 1564735)) (lf 7181459523) (lf 1080958477897957420)) (node (node (lf 29140078338083) (lf 125357211287616) (lf 29140078338083) (lf 29140078338083)) (node (lf 125907840344261) (lf 7010483405318030360596) (lf 125907840344261) (lf 125907840344261)) (lf 1071986469458493610) (lf 8633850931400998748188))) (node (node (node (lf 13221798021) (lf 116559775957036) (lf 13221798021) (lf 13221798021)) (node (lf 26391299260428) (lf 8855464092651374805076) (lf 26391299260428) (lf 26391299260428)) (node (lf 114912724082885) (lf 972878685722574886) (lf 114912724082885) (lf 114912724082885)) (lf 2040055)) (node (node (lf 10182981046450943836164) (lf 9150566944242804670516) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 65424633159703) (lf 1103492969715548186) (lf 65424633159703) (lf 65424633159703)) (lf 1098997070629994644) (lf 3293467)) (node (node (lf 1286173) (lf 8486403096093294919738) (lf 1286173) (lf 1286173)) (node (lf 7084410014100092207262) (lf 909828288926007304) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 6778552356) (lf 918839886428602432)) (node (node (lf 125906229502117) (lf 954873077937373256) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687883331) (lf 7453178242589612261398) (lf 56630687883331) (lf 56630687883331)) (lf 201218144985194) (lf 9150404801462079504412))) (node (node (node (lf 42333143932933) (lf 9150638997438796218412) (lf 42333143932933) (lf 42333143932933)) (node (lf 12819226795) (lf 1117018059967332438) (lf 12819226795) (lf 12819226795)) (node (lf 14966989007) (lf 936849889374634032) (lf 14966989007) (lf 14966989007)) (lf 2105581)) (node (node (lf 117110136283269) (lf 7379562420672666271798) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416639157) (lf 134703463465030) (lf 12416639157) (lf 12416639157)) (lf 12691900403601495457864) (lf 3178821)) (node (node (lf 10805829787) (lf 126456320278586) (lf 10805829787) (lf 10805829787)) (node (lf 1153027620231119008) (lf 8191264170624869285896) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1892581) (lf 1117002668079775816)) (node (node (lf 12416508069) (lf 8486484168583169130568) (lf 12416508069) (lf 12416508069)) (node (lf 48933166964745) (lf 7453205266386399789082) (lf 48933166964745) (lf 48933166964745)) (lf 1974385) (lf 116558702215196)))) (node (node (node (node (lf 1597573) (lf 9150638988642703196188) (lf 1597573) (lf 1597573)) (node (lf 58826892337187) (lf 8634031101774372962380) (lf 58826892337187) (lf 58826892337187)) (node (lf 1663051) (lf 891813892027105312) (lf 1663051) (lf 1663051)) (lf 974931)) (node (node (lf 927837191354269830) (lf 8043681235024925491252) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 1466419) (lf 136354877866086) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 936857586492899398) (lf 1728595) (lf 1728595)) (lf 2105537)) (node (node (lf 14563844233) (lf 8412670160794827784246) (lf 14563844233) (lf 14563844233)) (node (lf 32439015923739) (lf 7231790284410349322248) (lf 32439015923739) (lf 32439015923739)) (lf 122060489179290) (lf 3219847)) (node (node (lf 3422855203) (lf 954868679890862144) (lf 3422855203) (lf 3422855203)) (node (lf 55531042054213) (lf 7453277316283856453644) (lf 55531042054213) (lf 55531042054213)) (lf 60480320782378) (lf 15301959780))) (node (node (node (lf 2483200005) (lf 7822320301741961707564) (lf 2483200005) (lf 2483200005)) (node (lf 8633859947400709554314) (lf 1035944469373567060) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058124478226456714) (lf 7453367401470543560740) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1108019663920054450)) (node (node (lf 12013707411) (lf 8486457135990288580660) (lf 12013707411) (lf 12013707411)) (node (lf 3557179412) (lf 1103490769484300296) (lf 3557179412) (lf 3557179412)) (lf 48384216547396) (lf 3277077)) (node (node (lf 102815008792731) (lf 9150611981338590085174) (lf 102815008792731) (lf 102815008792731)) (node (lf 174826577150006) (lf 7969714090555602108424) (lf 174826577150006) (lf 174826577150006)) (lf 15369789635) (lf 12080701492)) (node (node (lf 10773348923200854310916) (lf 9150611986836148224064) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377247941) (lf 828753600833699860) (lf 125908377247941) (lf 125908377247941)) (lf 15906726117) (lf 7527082315773431414812))) (node (node (node (lf 1368199) (lf 1026915279752052780) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 9150621005030519259220) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871693) (lf 7969885243834116915238) (lf 130305886871693) (lf 130305886871693)) (lf 2023607)) (node (node (lf 99516339626131) (lf 131953475846196) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015642841239) (lf 1103489671851704356) (lf 105015642841239) (lf 105015642841239)) (lf 47834326425623) (lf 3211559)) (node (node (lf 18143888187405) (lf 9150503897146556252218) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362584096) (lf 1071957875511640072) (lf 4362584096) (lf 4362584096)) (lf 15369543845) (lf 1116998270033264704)) (node (node (lf 1368103) (lf 8486457146985404858440) (lf 1368103) (lf 1368103)) (node (lf 113812943986883) (lf 7453277321781414592534) (lf 113812943986883) (lf 113812943986883)) (lf 132507192090799) (lf 9150449837458353291292))) (node (node (node (lf 112710479093893) (lf 7822239241346715402292) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040583343) (lf 125358956118106) (lf 16040583343) (lf 16040583343)) (node (lf 16040714443) (lf 7969849220534656024624) (lf 16040714443) (lf 16040714443)) (lf 17249001695)) (node (node (lf 152837887811602) (lf 105565330604086) (lf 152837887811602) (lf 152837887811602)) (node (lf 136902151184567) (lf 1103490773510832196) (lf 136902151184567) (lf 136902151184567)) (lf 16711885013) (lf 3162439)) (node (node (lf 10671579287) (lf 8855464078357723643962) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 7010429357724455305228) (lf 4765294659) (lf 4765294659)) (lf 2040039) (lf 116557292945492)) (node (node (lf 11879637129) (lf 125357748158536) (lf 11879637129) (lf 11879637129)) (node (lf 48933703852041) (lf 7453277323980437848090) (lf 48933703852041) (lf 48933703852041)) (lf 7583957040) (lf 1035913683047989276)))) (node (node (node (node (lf 1204363) (lf 8486313016404165951532) (lf 1204363) (lf 1204363)) (node (lf 1342130966965346338) (lf 1117004865827684428) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 113813212455107) (lf 7453376406470775062560) (lf 113813212455107) (lf 113813212455107)) (lf 679987)) (node (node (lf 663565) (lf 8855337974269622157364) (lf 663565) (lf 663565)) (node (lf 12282405043) (lf 9150621013826612281444) (lf 12282405043) (lf 12282405043)) (node (lf 6107586627) (lf 972888582535184458) (lf 6107586627) (lf 6107586627)) (lf 3162371)) (node (node (lf 14564139169) (lf 12214517814) (lf 14564139169) (lf 14564139169)) (node (lf 105015911276715) (lf 7969660047360073564168) (lf 105015911276715) (lf 105015911276715)) (lf 14967070927) (lf 85770967367708)) (node (node (lf 15235063971) (lf 8855392024062220468288) (lf 15235063971) (lf 15235063971)) (node (lf 97926681079912863791333380) (lf 936849886958714892) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 131407546245291) (lf 16644137080))) (node (node (node (lf 10000343173) (lf 8412616112101741101100) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 9150566961834990714964) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 828755801064947750) (lf 44535388921925) (lf 44535388921925)) (lf 2007221)) (node (node (lf 14161207443) (lf 12080300084) (lf 14161207443) (lf 14161207443)) (node (lf 1098979476296319140) (lf 1103503963624030216) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 119311307530437) (lf 3211543)) (node (node (lf 120409073885339) (lf 7379562422871689527354) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953575607) (lf 7453232278088559411208) (lf 12953575607) (lf 12953575607)) (lf 15504007331) (lf 100064618528822)) (node (node (lf 125905692565667) (lf 918844280918343752) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172896167502018) (lf 7674638249566820237332) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16175177933) (lf 8633886960198017777692))) (node (node (node (lf 1122437) (lf 9150566939844758159404) (lf 1122437) (lf 1122437)) (node (lf 1062946280693907596) (lf 1117012562409111638) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130305886822541) (lf 891813892698193962) (lf 130305886822541) (lf 130305886822541)) (lf 991350)) (node (node (lf 12147990677) (lf 9150611980239078457396) (lf 12147990677) (lf 12147990677)) (node (lf 7010591510958326464662) (lf 134702523826218) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 4353854988144777773126) (lf 3162411)) (node (node (lf 88521223397517) (lf 9150539925943575281722) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691389105) (lf 7674728314962298044424) (lf 106115691389105) (lf 106115691389105)) (lf 61029808136231) (lf 109960223178824)) (node (node (lf 12282290339) (lf 981894675970048072) (lf 12282290339) (lf 12282290339)) (node (lf 1035941177416278150) (lf 972878684648833046) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16040943847) (lf 109961632350236))) (node (node (node (lf 918820095354028164) (lf 9150404814656219037748) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 62126769446957) (lf 8486529214475047567450) (lf 62126769446957) (lf 62126769446957)) (node (lf 8781650092566125297862) (lf 7969885249331675054128) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17248805055)) (node (node (lf 10805764245) (lf 900819986804178998) (lf 10805764245) (lf 10805764245)) (node (lf 12953526453) (lf 1103512763877933126) (lf 12953526453) (lf 12953526453)) (lf 52232909840411) (lf 3342663)) (node (node (lf 14966579351) (lf 9150666026733141884986) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 7010456379322219577356) (lf 13624713411) (lf 13624713411)) (lf 1974501) (lf 1035944471856726100)) (node (node (lf 12416589989) (lf 136352864600136) (lf 12416589989) (lf 12416589989)) (node (lf 119311039013063) (lf 936849887898239002) (lf 119311039013063) (lf 119311039013063)) (lf 16175194289) (lf 125354795368476))))) (node (node (node (node (node (lf 548883) (lf 8486529180390187106332) (lf 548883) (lf 548883)) (node (lf 1351817) (lf 8634112164368642523208) (lf 1351817) (lf 1351817)) (node (lf 14564270277) (lf 828753601639006240) (lf 14564270277) (lf 14564270277)) (lf 132507057660081)) (node (node (lf 1695883) (lf 8633913994989921583156) (lf 1695883) (lf 1695883)) (node (lf 12953460911) (lf 9150666044325327929434) (lf 12953460911) (lf 12953460911)) (node (lf 114912858317001) (lf 936853188446388286) (lf 114912858317001) (lf 114912858317001)) (lf 140753999085790)) (node (node (lf 12416458903) (lf 8633977046484216512566) (lf 12416458903) (lf 12416458903)) (node (lf 16711622837) (lf 828739306377019400) (lf 16711622837) (lf 16711622837)) (lf 50033282596890) (lf 3342681)) (node (node (lf 106113677910173) (lf 109964048269376) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235342531) (lf 7453205258689818394636) (lf 15235342531) (lf 15235342531)) (lf 1974473) (lf 1138774))) (node (node (node (lf 1597603) (lf 100067101294636) (lf 1597603) (lf 1597603)) (node (lf 129204227498147) (lf 8634112166567665778764) (lf 129204227498147) (lf 129204227498147)) (node (lf 129207314784459) (lf 8781587015776552484896) (lf 129207314784459) (lf 129207314784459)) (lf 2007219)) (node (node (lf 663585) (lf 8412634130898297126964) (lf 663585) (lf 663585)) (node (lf 12282388643) (lf 1103458883646619656) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 1071975470918910040) (lf 14698569923) (lf 14698569923)) (lf 3178761)) (node (node (lf 972878685320429704) (lf 119858981978166) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 104466155454618) (lf 828747002958528520) (lf 104466155454618) (lf 104466155454618)) (lf 7181475939) (lf 1116978478823964700)) (node (node (lf 15235113123) (lf 1116998268757917760) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311491) (lf 7453178241490100633620) (lf 125907840311491) (lf 125907840311491)) (lf 129207851638955) (lf 1117024658312331376))) (node (node (node (lf 13221601413) (lf 112161729380396) (lf 13221601413) (lf 13221601413)) (node (lf 26391299309604) (lf 136353669906516) (lf 26391299309604) (lf 26391299309604)) (node (lf 43985633099788) (lf 891813892429758502) (lf 43985633099788) (lf 43985633099788)) (lf 7986798679)) (node (node (lf 46732801187861) (lf 8486484157588052852788) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 1103500665357533196) (lf 1499191) (lf 1499191)) (lf 1098997070630109332) (lf 3162395)) (node (node (lf 8043492070650799079562) (lf 8043681238323460374586) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325087) (lf 855785093397463048) (lf 12819325087) (lf 12819325087)) (lf 6778798148) (lf 1053944576715079738)) (node (node (lf 12148056197) (lf 8633995070778330677320) (lf 12148056197) (lf 12148056197)) (node (lf 8412670172896167501956) (lf 7674737328758622568468) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 8855504637150434525356) (lf 100066027552796))) (node (node (node (lf 1400971) (lf 9150611975841031946284) (lf 1400971) (lf 1400971)) (node (lf 12819243183) (lf 16643981398) (lf 12819243183) (lf 12819243183)) (node (lf 1062963875027648652) (lf 882806693846089776) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 16711884985)) (node (node (lf 99516339626117) (lf 102266795671606) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 1103496269726875696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 66526426882121) (lf 3211583)) (node (node (lf 87971467575436) (lf 8634058113476532584506) (lf 87971467575436) (lf 87971467575436)) (node (lf 141300197630113) (lf 8191246156226359771144) (lf 141300197630113) (lf 141300197630113)) (lf 16577781959) (lf 1035937874518523976)) (node (node (lf 127005875298467) (lf 1117002666804428872) (lf 127005875298467) (lf 127005875298467)) (node (lf 40136939708425) (lf 6272613645666841002010) (lf 40136939708425) (lf 40136939708425)) (lf 16040911055) (lf 7822338307344378200092)))) (node (node (node (node (lf 1138821) (lf 8634112140179386712092) (lf 1138821) (lf 1138821)) (node (lf 1515657) (lf 9150666034429723279432) (lf 1515657) (lf 1515657)) (node (lf 14027399305) (lf 7305703374689027883040) (lf 14027399305) (lf 14027399305)) (lf 141303419117745)) (node (node (lf 1433759) (lf 9150449850652492824628) (lf 1433759) (lf 1433759)) (node (lf 132504104607917) (lf 136354743648356) (lf 132504104607917) (lf 132504104607917)) (node (lf 131955422773452) (lf 972885284000301124) (lf 131955422773452) (lf 131955422773452)) (lf 135255903944894)) (node (node (lf 10805747849) (lf 8412634131997808754742) (lf 10805747849) (lf 10805747849)) (node (lf 2039993) (lf 5903624711100845686792) (lf 2039993) (lf 2039993)) (lf 120410684874907) (lf 3285391)) (node (node (lf 1335331) (lf 8855337980866691924032) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 828755799320117260) (lf 1613893) (lf 1613893)) (lf 61030076604459) (lf 136348770959446))) (node (node (node (lf 4630585349) (lf 7379562415175108132908) (lf 4630585349) (lf 4630585349)) (node (lf 129205167055019) (lf 981901273039814740) (lf 129205167055019) (lf 129205167055019)) (node (lf 129207314768067) (lf 909828290805055524) (lf 129207314768067) (lf 129207314768067)) (lf 1859795)) (node (node (lf 1812127763) (lf 8043735278220454035508) (lf 1812127763) (lf 1812127763)) (node (lf 6863008549520194945170) (lf 1103478674856214536) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48933972369477) (lf 7969930296323065118788) (lf 48933972369477) (lf 48933972369477)) (lf 3195149)) (node (node (lf 1270046982634954770) (lf 131953610063926) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 35738356244535) (lf 7305631303900850290696) (lf 35738356244535) (lf 35738356244535)) (lf 7181459491) (lf 1116987274916986924)) (node (node (lf 29140078338053) (lf 128655746220096) (lf 29140078338053) (lf 29140078338053)) (node (lf 112713432342661) (lf 7305631310497920057364) (lf 112713432342661) (lf 112713432342661)) (lf 1062978719843958954) (lf 9150359765465805717532))) (node (node (node (lf 7231862348606289805445) (lf 8634031084182186917932) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390292645) (lf 9150611997831264501844) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323595) (lf 999900283486847014) (lf 130306155323595) (lf 130306155323595)) (lf 16712130791)) (node (node (lf 10537312403) (lf 125356405981236) (lf 10537312403) (lf 10537312403)) (node (lf 531458844581576742) (lf 1103478676466827296) (lf 531458844581576742) (lf 531458844581576742)) (lf 52232775721031) (lf 3227941)) (node (node (lf 18143888236565) (lf 8633977048683239768122) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581121) (lf 936849886690279432) (lf 1581121) (lf 1581121)) (lf 15369789637) (lf 981890281211904064)) (node (node (lf 125905692565637) (lf 8043735289215570313288) (lf 125905692565637) (lf 125905692565637)) (node (lf 1468220762355195970) (lf 828750302432985110) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 132507192090855) (lf 102265050841116))) (node (node (node (lf 42334217805837) (lf 9150666019036560490540) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452267) (lf 1080992560946430038) (lf 16040452267) (lf 16040452267)) (node (lf 16040730831) (lf 972878686393663536) (lf 16040730831) (lf 16040730831)) (lf 2007277)) (node (node (lf 7822230220957683957892) (lf 7527136373262611120182) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 136901614297269) (lf 134703731900490) (lf 136901614297269) (lf 136901614297269)) (lf 1549304248486494280) (lf 3195205)) (node (node (lf 10805829783) (lf 128655343566906) (lf 10805829783) (lf 10805829783)) (node (lf 1153027620231053472) (lf 8781559980984648679432) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 16712081639) (lf 13691347020)) (node (node (lf 11208532105) (lf 8634058121173113978952) (lf 11208532105) (lf 11208532105)) (node (lf 48933703852101) (lf 7674566195271317061658) (lf 48933703852101) (lf 48933703852101)) (lf 7584202832) (lf 8634031075386093895708)))) (node (node (node (node (lf 1204359) (lf 9150666010240467468316) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 8855392030659290234956) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979623499) (lf 909828290536620064) (lf 58829979623499) (lf 58829979623499)) (lf 974899)) (node (node (lf 106505) (lf 109963242962996) (lf 106505) (lf 106505)) (node (lf 3691421747) (lf 131957099724906) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 972886383511928902) (lf 5839167571) (lf 5839167571)) (lf 17249018097)) (node (node (lf 14564139157) (lf 8634031089679745056822) (lf 14564139157) (lf 14564139157)) (node (lf 34088820293674) (lf 7305577260705321746440) (lf 34088820293674) (lf 34088820293674)) (lf 120410617757850) (lf 819740903148535836)) (node (node (lf 2886000675) (lf 116561118134336) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 882806691430170636) (lf 55531042086981) (lf 55531042086981)) (lf 58830449360938) (lf 15436144742))) (node (node (node (lf 4630683653) (lf 900814489246040108) (lf 4630683653) (lf 4630683653)) (node (lf 8633913991695816810634) (lf 1053958868151484500) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8634058123378647646346) (lf 7674755351953225105444) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2040053)) (node (node (lf 14161191059) (lf 8634031088580233429044) (lf 14161191059) (lf 14161191059)) (node (lf 29140413874196) (lf 1103492968507588616) (lf 29140413874196) (lf 29140413874196)) (lf 48384216547348) (lf 3293461)) (node (node (lf 120407194837147) (lf 9150620988537844842550) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691405495) (lf 828752500516749320) (lf 106115691405495) (lf 106115691405495)) (lf 15369789603) (lf 1116991672695062580)) (node (node (lf 11611185315) (lf 9150639008433912496192) (lf 11611185315) (lf 11611185315)) (node (lf 117111747289221) (lf 828759098391920660) (lf 117111747289221) (lf 117111747289221)) (lf 15906726093) (lf 7822230220953321111580))) (node (node (node (lf 1630343) (lf 1080958476085805100) (lf 1630343) (lf 1630343)) (node (lf 130304007577741) (lf 9150639019429028773972) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323589) (lf 7969930279830390702118) (lf 130306155323589) (lf 130306155323589)) (lf 16577781943)) (node (node (lf 117108525670547) (lf 136351522422836) (lf 117108525670547) (lf 117108525670547)) (node (lf 100617327796375) (lf 1103492970386636836) (lf 100617327796375) (lf 100617327796375)) (lf 52232641372183) (lf 3227943)) (node (node (lf 15944663597068) (lf 116560715481146) (lf 15944663597068) (lf 15944663597068)) (node (lf 35738289045536) (lf 7453340364479616499720) (lf 35738289045536) (lf 35738289045536)) (lf 9003074083391570215076) (lf 918844284206678088)) (node (node (lf 161631833481250) (lf 8634031099575349706824) (lf 161631833481250) (lf 161631833481250)) (node (lf 927851487757353094) (lf 891813891356016662) (lf 927851487757353094) (lf 927851487757353094)) (lf 16175194343) (lf 7527172387765978988572))) (node (node (node (lf 112711552835717) (lf 8043600170231632674868) (lf 112711552835717) (lf 112711552835717)) (node (lf 8781505959783715651750) (lf 128657491050586) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966972615) (lf 7453367408067613327408) (lf 14966972615) (lf 14966972615)) (lf 17249001663)) (node (node (lf 10671546515) (lf 9150449851752004452406) (lf 10671546515) (lf 10671546515)) (node (lf 1515703) (lf 1103500669115629636) (lf 1515703) (lf 1515703)) (lf 16711885001) (lf 3211591)) (node (node (lf 12819095707) (lf 9150611983537613340730) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 7969669056758351577100) (lf 5033730115) (lf 5033730115)) (lf 1892553) (lf 14228185172)) (node (node (lf 1450151) (lf 126457259802696) (lf 1450151) (lf 1450151)) (node (lf 114912455614661) (lf 882806692369694746) (lf 114912455614661) (lf 114912455614661)) (lf 16175194349) (lf 1116978477548617756)))) (node (node (node (node (lf 1335435) (lf 8633886968994110799916) (lf 1335435) (lf 1335435)) (node (lf 96218878664867) (lf 9150566957436944203852) (lf 96218878664867) (lf 96218878664867)) (node (lf 120410416455883) (lf 7674737335355692335136) (lf 120410416455883) (lf 120410416455883)) (lf 64877763379250)) (node (node (lf 270345) (lf 9150485879449511854132) (lf 270345) (lf 270345)) (node (lf 12550840499) (lf 9150639028225121796196) (lf 12550840499) (lf 12550840499)) (node (lf 6107586579) (lf 999910180299456586) (lf 6107586579) (lf 6107586579)) (lf 3195139)) (node (node (lf 828750302433935496) (lf 1026920777310191670) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015911276699) (lf 828744803935240200) (lf 105015911276699) (lf 105015911276699)) (lf 14967070879) (lf 10470088732)) (node (node (lf 11476983971) (lf 9150539929242110165056) (lf 11476983971) (lf 11476983971)) (node (lf 97926681115943860034904068) (lf 972878683977744396) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 130307900137643) (lf 1117018061242564708))) (node (node (node (lf 11074084997) (lf 8486403088396713525292) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131685) (lf 125358553464916) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921869) (lf 828759099599880230) (lf 44535388921869) (lf 44535388921869)) (lf 2023543)) (node (node (lf 12013756563) (lf 1035926877187522612) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296319124) (lf 1103512759717183496) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 119311307530389) (lf 3227927)) (node (node (lf 102815008776339) (lf 9150449853951027707962) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953575599) (lf 7453250292487068925960) (lf 12953575599) (lf 12953575599)) (lf 15772442819) (lf 12214919222)) (node (node (lf 125906229436579) (lf 8043699260418551283784) (lf 125906229436579) (lf 125906229436579)) (node (lf 7822338331541218279556) (lf 891813891221798932) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16175177901) (lf 8855247889082935050268))) (node (node (node (lf 13490004101) (lf 125355869110316) (lf 13490004101) (lf 13490004101)) (node (lf 1062944631225090188) (lf 15301640278) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062963875027697860) (lf 909828291207708714) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 8121139288)) (node (node (lf 14295474325) (lf 8634112153373526245428) (lf 14295474325) (lf 14295474325)) (node (lf 9076653869361651925158) (lf 134702523875376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 4353854988144777773078) (lf 3195179)) (node (node (lf 86322065875085) (lf 12482953274) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691389089) (lf 7969876220142187741192) (lf 106115691389089) (lf 106115691389089)) (lf 531485236082262086) (lf 13422878792)) (node (node (lf 15503515811) (lf 13422477384) (lf 15503515811) (lf 15503515811)) (node (lf 1035941177349128326) (lf 7969876227838769135638) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 131407411994831) (lf 8412616103305648078876))) (node (node (node (lf 918828891447050372) (lf 7379535397975390371892) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7583703085) (lf 8855464095949909688410) (lf 7583703085) (lf 7583703085)) (node (lf 1712209) (lf 7674755358550294872112) (lf 1712209) (lf 1712209)) (lf 16577847519)) (node (node (lf 10134659209) (lf 8043681236124437119030) (lf 10134659209) (lf 10134659209)) (node (lf 12953526453) (lf 1103500669920936016) (lf 12953526453) (lf 12953526453)) (lf 50033349713947) (lf 3195211)) (node (node (lf 14966841503) (lf 7527172407557188288576) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 7453178237092054122508) (lf 14161584323) (lf 14161584323)) (lf 2040037) (lf 1117009264881107028)) (node (node (lf 11879620745) (lf 8486529204579442917448) (lf 11879620745) (lf 11879620745)) (node (lf 14027399367) (lf 7453340374375221149722) (lf 14027399367) (lf 14027399367)) (lf 141303419363537) (lf 126454307012636))))))
set_option maxRecDepth 524288 in
private def p25947 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26744cd85ff0b5930be59e8207185d327622d807e985f065c10d86e10d7e1b542ac80a9020a046c08c8bc117b2326c6178c9d015a00d407a84d109a61a8464f8c9306e611b41ef4db78b72096a6dac111169936ce598820f182d36c62db86709ad308fc6d846c19a7e1b046b44db1840e30ba6d7c555078536b626783ce9b570e041bf86349b3f1a446754b3d9b3e2cf26c1c2970565346625385168e2b06cc389c6cf0dc11c4624084448e171264384c39109690b960568d9685bb0b7431682e4893f127424f470780ae360a350c7110d411b3e38886ce8d3b1c4c34e46eb8dd61c2a379c6eb0e0d1bbe37586f28da31c24368469f8e2a1a7a351c7150ddd002e351800a8d431a84005469f8d3e002a34ec69d00150cc618983309a2f019c68c4d1580ce345267ec0671a2d337e02b8cde886301a4218407f80c601fa160c63d05810b0e31e82c2886701a4219443780d210da0f4c05503d108ee033823a8467019c119423580ce08d211bc067046d335e0338cd68473019c11c44c78c76131a1ecc05707b103ee02980fa80fb018c03e407b80c601ea040c0630101155e31c8556899b18ec26644c98c761322262c63b0989132e31d84ca857f18f415f42c58c7a0b1215ec63d057919a631b8668999b0194666414780ca051a0a2c06502890f6e02b83da87bb015c1ee4cf98c7a33f265fc38319f131ce02a8cbe8d9b09d46aa4335866a1b346398dab014a306a6d5c107190936a6324861e9b4f170433846e58a6a0e3236fcb1902a62c2a366c3350dbe2fd46208c5b0626065c10e86e50e121b3463581071822366c0808bba9b3702b40a7812e8dbf366c36f8b3e9b4b14fc01446df9b360cd46d38b3d0dbe1b9e0508b2a8dbf065c1898dab043a1b7c38a86e71b5204046d28c169b530c4c6d44dab832e02b46cb814f01422cc26d4cda51761369e6cd8335020e02845a64d9b9b36083c6354d9b866a04141078d9a9b47305c0a78bc09b37029460b4d9786261b5e6cd812e866b365c19a820f19090cd636b8bf51882316c5ea8313032e0b2c19a821c8daf367c36b820f18bd2fc62e2845e8daf368c5e682cb032e34fc36b87110dc2086c11f8bf104062fea6d1c1970626087437087110dae34fc1078d949b430b2c6b44d9f841e31226cbcd9f1b46365c6d04da586a20cca6d0cda1165602845fa4da19b422cfc62d4da398822cf60508b3c866b1b7c38a86e7066931e663c83df80ae0f7a6d0c313032e087437087110dae34fa6cfcc7301422d5a6cec1331b371b2c10e4b3f81422cfa6ccc5d11acf1a4c34646cb9ace1b2a6cbc2cb17aa028459146e98e121ba26cacc4905962f626c9c48b08bd1b1e38986c69b2302ac0794d8f80ca05e46bf4d8d816600a26c5c2990c3d362607c80c299b3019c66c4d8789fe187a6c2c4770ad1360e23580949b03125c30f4d7f88da02526bec287012935ee14480948e1f032c35ac70f0d6935e636c86a69aef0bdc16f4d758a52164a6b9c6f70dff1c5437f4d7180ce098c04a443580d210d221cc069087135be325861e862b0c5430f4d6d81261242378c7110de135ae0cc825c8dfb1bac37e4d69815e03ca6b3c70f0dc5353603182551a99359635f86e09ac70a6415a4d6185320c6a6afc2f106d535760f582de9ab708041b54d599a760dc26abc2990631355623780949aa70a6415946dd8e261b726a8c17f0129353e38886d68d571c4435546af8e2a1aba6a6c04500f51b560cb8d4504361b5438a86de9a97018c01d807a9a931eac3dd81b1100d351e01d803d02d135160cb81d89a8301a423480948d7f1c4435f4d3b80c6058469d46bb8e261aea37ac70f0d951b4e38986d28d931c5436446d98e261bd20a4c06502911b06360870f0db11ace38a86b299ef019c6a046db80d233da352c6a50db5350e29385909a8309b411b4d3f832e075a69ec20106e134ee021807a9a73138432d414b80ca052a69bc6410cb934d634985d70d11068e31d83ab098906860d081a30c6934ce320865a9a5b18f46964d3184f20d4a697c497096d137632383cb09b934b614e82be9a57194431b869905ea19a2694c0dd1a4f18dc14f8307057d349624d85029a470c0c690c63b053e039415f4d1f8c9a1a2268ec32706520aac11a4d1b8bee19c268cc1a704de08d268bc26d046534561358234893f126424f839b00161bb4389869c9a2716dc213845e9a23138c687c497096934360088025077d342e193832b00ce066413682349a130ce41934ce38706338a683c06908e20e0c21c4d058c7a0bf415e4d0382fa14821ebc6950ce1000e02b83d68003000c00083e909a60f3c07a8d018df233fe38786c099fb0a7c15e4cfb810e02340144cf980ae11c41eb4cf788e610e267ac47b012933ce05b84aa99e311b4677c1730a4133b6044818c99d718dc326866899d311b42484ce7811e0632672c64d0ca6162a671c06908e210c2670c06906fa1134234843099bf11ac20083d699bb18943384cdb882e140266cc26f046d335e0cf823299ab1894669c5c50ce13346319862b02ea05dc1704ccf882e141a666c0c1028d332e52284e514c9197e322865e9993128c2528028998f197c662c6170565330e13e85f499830a6c1978316997f067c13581e8997b126c2804cbb9342139c4c34cb9923a139c4804cb784fa091a65ac4811445) (q (ReplayFast.packedGroup 6 0xe1e29c85a886bb00ec03e431382ea02e40a242e58b8a1192079c2cb01e50b6e2da8b86859305140a480c10a21095e2a08da483fb13ec29041d78caa1a1a08cc387070a18d2080c1190202082c62f410198f204640cb8101013e028c04b81fd159a2fb46028b7f03ae2e9c0218d3b02c2095c11e82d104360634370817102de04446a78dbd17fd075e031802b0592099c1b081710e0e075c60186a700b60f841f38c010c1a116424942c997fe08245e6810717f508261658d9083fb040404b811903fa082c5cd41fd8202027c08c81fd04120b241b0817102c20632104c1fd0202027c63c81190592065c69d823d04361b846a78d3f01fa04446ca8c8483fb040463c811903fa027c10482c98416305a104c0a304162f0464d826702e2018c383836103ae1a9c015805b07c202b43588197059205346df86d7019a2f641888aef192612b41a683e705b60b541048c8a859305c41b0818c8413011c22c8dab077d07f608080a3013e31e40cb81fd18362ec46118313015a00ac10e86e10d56353c350837300b635141f083c90ab2082460e41fd8202028c63c811903fa082c5e080ad00560b2464242d186ce19c2164c1970626087437086ab1a9e1a8402d8d4506e60f841e485591926082623583d883fb065c6548313043a1b8435f8da117c6041c64d41018232040459541b388da1034248410198f20464172820903660834585809916622d340808dc7164506ce104820d169a010c06281011646044459880a716d202bc133835d03fa2ce40cb899d0d820b240d986d706220d34048817f16da14ac35f8d4f01ea351426884d70ab22dac5b083fd07b906ce0a6860f00fa08f422c821b16b61b8401c86cf0365095e12b8c9c8413065c16882090dbe2c2c04c8b311b7e1b8a104c209093a2e6c04c8c16893b08240828b9b1b8a36fc5ec42d1841a2c6424e8dd9169a127459880a716d202b40cb86d70622099c1ae82d103fa2c8c59c8d91006a0b1c1a6809102fe2db429586bf0d4203d41b984d109ae2dac5b083fd000514ae370870d043608f414985ed0c02173224ecb4d156e346459c803502e202b40838b23032e1b046cd82cd05920c4410e8d9d0dc2353c3508d450a56127430f42e5823231e41728b571acb08345a64b57841204046b242e598f204646d18d9718f2065c08c8da304122d5c1728b189acb065c5ab8b23062636846b2821c9b47375c6d18dd7169a05346dd8105032e37545cd8d4b047a086c3708c851b722f626ebcdd70412376658c814f1661375e08382091bab2d5c59182cb0d81374e2ec86869ba3126428041b3829a01ec11e82b50365373e14e82bc9b9b014c0bd80949b9716dc2d74dc98bc61a1a6cdc2670d820b1c5a6835d06991b8e5918b4d05a304041688b190622087437186f51b36041c5984dc79b7e044436f4dc582a6043c5e042d182f6099c1ae82d10699370e2d98dc18ba216b26dfc17106c2099c0cb80af0dae0c441a682c70d812cae6df8b2a9b23364436186a51a7d36fe1048bfa9b7701ac0cb8dbb16ae1b7c189821d0dc21afc6d080fd164536ee6dd8197062608743708d4f020a08246decd951a7d365e64281971b2e02b45e04dbb841232126dcc6bf1b41183e0a68d4b00f62cc4021814f1631181e30786070ce136d6049848c9b6716f43384d6982fe0d32002c3130d8e1b7463f8005043934661b08267008a095403f829319eb16f464fc6930ce131fe189812e98f33124105811898ef0a941954c6b84ce05fc6bf4bbb82fe2eea389c19304361c4c0da4c5b8a7216ba620c375079d2b962e98094823304645728c6a982302c407d46cd82f6014c3664ae582322b9462f4bf59b560f0a5eac2db05aa18d25ddc27519e92e5623b83dc970f14cc2d74b438b6616ba572c119170e2fea19ac4770005046619a811915c92cfe363813095cb2e54107809716850f362358c34866b0cd4107811918822d0c1e6809f18211b4e2358002879b2fd462d810702222f545dd802b079917fe07a8cff00150f3659f80af06be05c40cb86c1058e17fc02d86a70d761b4c0eb869d01ea35140498373079a156463c45ff86be05c457283e118ee053436b85ff190131de63f811d008e31da640c609092131fe03e811d08b231de64083f318ed30e6235848c8c1318243018670967f028c63f4119841e046459f4c3785320c5a61ac37b00051b9e01383c08233029410781190dcd30be14d8318976703d435d86b0970f029408c4b3d8966033256bc17f0a41267616382d10d822c8a101c20306990466050811883af065c36986dd03ae087416383110699080e13a86868233026c1018b8702322c2a13dc37507a1046604d81191735080e6d980a9167a0cd41018ab716d226740228ad7047a09ec69d807f08b611643388b4d06ca2d6c58c811d16d61334259899b16df19ec2d64ad7967a080c0548b69032e1b5410d85590dc21afc56b8b4c8b9b17345b74ad782222c640568107023a2c8c5b580f509a2134c5b68b6108da33c468c83de933b065c59c823f0daa26746da8b18933b2ce411f821b0dc21afc2ac80a916d202b401a8b4d0d420dcc0838b2301ea0f345b0846b07bd17fe188827f81260d32101c10f007602a419a8c2f047a08fc13d827f00fe17fc1018d688bff2ecc56b8c370236116c22c8c390ce230d426683650966) (ReplayFast.packedGroup 6 0x2b2c02b8051162e2c4c5e38bbf07ea2f2475bc6671d6b1e6c759c6df0f092c4e1f0808d0eae1e6c24885710f2e2c4c758c4e70f092c4e3ab8d330f352b2e58983e707c23ac45658e7c9d630fac5e18bbd841602845de4eaf8ada0f0a755c20b16210b36166865a963b2c741f48b1a962701440298b0d16263aac587811d163a3ab626987849d5701440298181024213840298051161a1d5c3c2879b1d53136c32d4ea7871e148c2a785470f253a96028808d092218340528b109d4718ec3044ea18ae21242565c01b001a18ec31c83c315953a7e64a8e9d87ce32326d7c01b001a36ba74dc4c309f131a662e824118d13a662a986709d2f109c2d44e958b8a01e42334e9389421482748c3e10eae13e2746c3e109f110661bc84189d0f126425a4759836215323abc7571d02199c74684f507c2015c028801b001a3a1c5a587591d093a1e1f08051003600341f583e31d0d3a3e7428b4a9d1b16243af4e8b852e38c2744c6a30d513a1e3ac8b48962b015c58a83eb07e22f1258ac05700a22c5c1f18b149d0b0fac1f88c889d07170c3384e81861e367a73fc75f09c61e123abc30f0eae367a73ec08d19010dbe19c836e9cf701540298343054a0b9a654c5c3039a1d9e65482bc8eaf1a4432684f709ea0c3c73d808d0112148400d800d1cfa161424887570eb315fc1e1475780a22d3c02b8c95011a022c64683e70eb215d42bf87670eae157468985eb194939f60468055189616142484e7b8d0e328c73cc08d0ec139de3178633035139d61ba83e5079d07660c881d88de310f420c839b0de21c021ecc47907b139ce29c85b09ba71a4c6e94e7188a639be1be84309cdb19543444e6b8a16052a099c4fd026539a60ae807a9ccf0e2c31a40bd817a03ea732c3bb1cc701242ab45a188ea16841c584329cc304b428145d78bae397e32986869cbb194417cc2f90cd1396e1ca8e598a4e151a72bc2ed1a59370632a833d1b8139561c985469ca71524728c6130cb9393e0b88de49c9b059c0b2804300fd392e29285469c9314cc11185aa990b321415a4e47854603641614e458b96390e29485909c83171403c825c98b701a40338c5a9c7f09e42f84e3d967631141f38c469c7730f4624858f18a138e60d585489c6f018c03385c3039a097a71ac1c1058938ce34c84f50cd133ae184869919d5091e0d882469c631924294861e9a6b194c69a4b8f8c7e0cb43444741848a2e3a2bcc7410f3a15e43c3470980d2019428a45798c9a1a64184866909ea1de418485890d3219a427084970af21c223b0c5fb0921180e03480630af2102c20384608af3021c03480630042003c2bc83c308c2119430184908af3021c03480630b8215e470847098ec21c243b747419c421d02717c643133938b60308126975b16cc5d64e2b872e151a714c5bb0ce1389e03180651c4b062c0b34e238a421a32710c6450cb92ea614b82b49747018c0328168970306c46a94b7380ce2e8c5b9815102a62ea25b9cba300c6019c5b9814f1701387e20b85909c2f01a40328e169c3b031c15a4e1b818a0ad270cc527042e105c2cb4e178942145a709c49b199d370634a868a97cf16fc12e4ba380c6019c0328b7917ce05545d14beb8536384a5d6c06900ce37025c2c5270a912df60e0825e96eb2df45ba8bad02a62e125becb7d17d5385631e86708d3b065c34e4e13825a0c62708c49108c5383e1978354803b007404180fa974b17443084b7d974a05545be4b75829e05445ba4e0d808e01fa705c217062d38260d281a70c69381e33582ab1c0b18d40d3832a9c070bfc700c0e1058937fe0b880949bfb05cc04a4dfb88f20f726fcc263049e37de0cc82329beb05c41338361069937ce1ca854c9be3126428147718a4e152a3b1cde5012a019419547578ec61d5c1ca87708ec70e5c1c887629bdf09f41a94ded8b6216dc2184deb815e04ba6f4c2670699379e24c8cda967b00dc59e4de580ce378e13680949bc3116c03f85bf091d377e05f814a9bbb013401442198326090c10c4ddb8a76195c31a4dd9832608fc10d4dd782ea02e407d4dd582ee0c84136834c9b8f0c8467e4dc58ca20bbc3344dbf866e0a941924dbd80f205aa6ddc5250c3d36e629285489b4b0a2c1b84da3860e368606e82be9b3b070415e4d9b8cba25e26cbc0e505fe0afa6cac6990ce1364605981449aff0c1c15f4d4f875613326a2c4a1034534fe25084c48d2f16cc33843c78d2e19c2125c1b104950ef61de8015078d346618282c4995318c42ab4c9d8942131a642c61b0a8d31e614f832a98bf12842654c1d85fe0b1260dc079027a05a260bc1c9058930160dd802898070a741604c01876a155a5ffc22906552fee27284b697db14cc2d44be3884e14425ecc13d0a252f3614a82b497831a6c148837097631a6c3384ba7896e185432d4b8783820b0a5bfc6130a8d2db61c7854696d703a42654b698a6e14d40144b5b894214425abc28501292ce63438b318c4219c2595c5db01292c8e07582c29633037c2634b0b8b361a1a577c27d04912b360638156956f17242ca499d89ca196a386c2290b551b8e08b81648dbf190c32d46d78c7619c2367c22906490a3e14786108d7f066411a460f85160daa2e6c5270b2d14ae24c8506893b018c04a440d812a018c0b343f986f60fe400143fd808e01f21e4c1731afd))) (q (q (ReplayFast.packedGroup 6 0x135c0548b4101e61af43598acb00aa2cec0448daf166e064434f8379169a114c04e8b06811301440298b1f0156015459d8089095a03340a6818d06c20b745a382cb0e79154e02881b507c204440298b1f015604cc5a7801707c62d240548b4101e61af43598acb1562006c00683bf078212b42a9855505a22cdc01a80cd029a33b2166c1b500a2005c0998e9309c2015459d805700a62d4c166873f05ba1a143418b5505c6157431885690f2d0b363ab879b00a2014c58f8055059a2cea079c1b500a2005c0998b4f07c62d240888053163e02ac02a8b3b00ae03cc5a3871d16a61a143418b550aba1e5c75385688c0b00d41008b36826701440da8ab1026513660468459091906d6050801707d60f9c1f081b518da2efc63341b587c20234759801707d62bc40da86050c1619c20dac3e100ae005c1f58e9f012e2e74088805317b602ac04f8cb300aa312c578802b011608046188191036a1174168829300f233b20dac01b001a0f0403f84d90a8a08f435b86d103692b2e08880c500a6014408f471d89ae03d200bc3e1011a015c00b871d15da2b2c7428c8119292b2e00b871d00ae0f845df80a319291d462bf84f886b30d643a84783812e2e6238ec01707c2015c1058acb0e3a1e0c63e83f5177e31ea26cc01b001a01f41df814d09b111362268ce1162b32741df4b118c1233a238ec11d0e392c2627086609597005c02b871d161204745654b0f840a0b0a586c27d06b52c2602b8133023a3aba565cacb07ea0fcc6554acb995a0fc4658471d80ae1c7460a87830416303a3c1c0a1002d1dd634886708e3b027c00b44d9895a0332099c3e11cf9005e028805702222d2c26c8017165e0f8409980a716c504ce0468acb0921005e02b8051002e04745b2401787c239fc028805700a613840628089002e2c3c5868b0902662ca40a3815d024104ce028805700a62c840628b0f161a2c2427080ab011a03d435e86c916222c5438e87750f0613340968e7116c204cc6778b66962b014402984e1018a0482588c05100ae014c59080ab01ea1af435986c9161a2c24046814d019a04c401b8b591ce22d8427e8b67011a02242904b0d80a2015c0298b2101562c445948bb316192c46018805100ae014c59080ab0112005c0a3814d17660332587c4e1193a1dd2586c03102a60332565c05100ae2ad4304478b8c5e132a26cc05100ae2d2c187805100ae014c590878b15961364582c65b0f352b2e02b805100a62c843c587570dbe1e6a3c5c4d10dd7139c3ab879a82230444375878b15960f84028811d022e3a945874acb811a0f843c584910dd6014455886088f171bac3c5805700a22b2c5a58b4907c62d3a565c78b0dd62f740288b1516351bae56586eb0222027c5828057023a045c5d74b058dd60f8402b8aed1cf92b2e56583f10dd6044402b8c95022e2f1a565c6eb0f16044402b8c89022e2f12375c3eb07ce1e2c1f0808d00ae1bac74f84910c1a028463346eb82221e2c1f38117041602845dc451b8a361bac362478b82220f8400d800d160a0efc2618b170f162b2c046805300a2123458683eb17792c163c58111022e2f2c3c583e11d1a2c1473e8bbc960b014458d8459160a023424880510c1a026c5884bcb962e1e2c1f5805101523aaa58bc05717962f845e3805700a2028c58b4be18f162f7608b811097af085c660478b8f162f2e1f08bbf9d1a39f23c5c05102221e2c5e18b4f02262c7604f8c188f172b2c3c583eb00a2014c7518b1e8f17044402b8bbf0226014402b8b4b013e3052088cacb1d761e2c58e811117963aa47608bcb80ae01440298ebf16c90446749805700a62f2c08883f51d7a2f82088c05702212f2e1f683eb0142320a3c5cbcb0f160f84046805709222f5c5ee8afb0c112f761f08bd7011a12441f38e9b0c112f5e3c284e7061e1e6a3c5cbcb15960f84046805700a6124473c878b07da3af45eb478b80ae01540298c9717ba313465384d70aba15c43c54bcb95962f245e58ec1899e1e125e5c05700a6014475f4bc987c2014455d8e7c961b3a8c5864b1d80ae2c745e58bc907ea2f1a5e5c3ed07d62f2a58ec05700a22c7458b4ebf96423af626887849d77082c74983e1011a3ace30684909d27015c7498eb307da3ad61f58ca09d67325c758c3f519293abe57d83f315e93aa60298051164a3a8e26b87849d4306c415c4e9b9d1a2bda749c05700a22d2c5a883e9169d3a462df86709d1b006c006863b0c720f0a73dc6551cf532ce60c83eb18292c4e31c8da695972c4c5658cb30f2d2b2e746875715960f8474d8acb16263a3474883e1011a01447498b4907c63a845a74e939d1a045c5654e9187c2006c0068e9109863aba748c3eb07c2023402b85710922045c74f4e8d96261d5c3cd8e8d07da3aca746cb130eae1e6c02980511d622c94754878499670f2c3c24b138eae1e6c1f0808d00ae01445898cb30eee13a47488b65195a0fc41ca8cb11d761e4a659ccb309c21d5c75a4cb39626023404480571d6232cc74984c496272b2c02b805116263a342618eb101462d92746c7570f36015c028877709d23a345b28c970223027c0888c2096272b2c1f0801b001a3a8c1e1808d07c21d5c5898ebb8afa1242751cacb0eae2c4c04683e11d46124275cc61705693ac63ab8eb10f352c4e3cd8057192a045c7588cb09597) (ReplayFast.packedGroup 6 0x22e639b8089162e22e47514ec39ca2165a4cec4e913f1255e2728a6282eb0b840ba80b9028d22e64ab8213082a22e452285950b9615b452048b992ae084c20a88b9100616542e5856d0ffd22e620a821312ae22e406385970a46186430d88e1856e12e40d5838f0aad22e64ab8213082a23844ce88b90b2a172c2b688b4933b3b0c31f899d11793b0e55b868f068629de710887891c3165c294856d11c1255e521880111a6031c54c895714ed3af61a18ebe86370ce418d4ea3962e084c20a8ebd1d46290c40080c715323b0675c865c9d7f2ea449c4ebd882a394a75dc4971d6f149402a4eb382560c9a757c0c7101d3aae24c8daf8a4a365614b8da8962f02244b9c6370c9a1a44343847508720e241c589728e6f2c5c39b4cd58c9a374a58bc47509120a3458b4c1b9ba61a4c5984b178d2618424abc95714c525ce3268635063a1a2a4abc49917f51cde0448439003601a411080950e630d1c09043c7892e1cc21b2c637078d04863498dae8113048404443598b9a16544ba85cb12e504860348423083e01e4090835902d2059c28984a906ca09840cc80491d550d961b281851ae10d66090841f084604ec09b83588e6b2c5c093435980f20d6439a826086b301a41ac47359ae20d9600c808b04750d660cc81c31d550c6e34a8e8c84d718dc6ca412180f2107c2118069027a089460d81670a26031405b81810c663354193832d06ca048439a8ea504c209e41ac412180523454024826081130c6c09085130c4a18ac31784a90112327c109841504d6290c39b856d04261694347832d186e255a135c19f083e108c1098069082a22dc45c8e331c923aac0cc8557075a000c55b8569116a172c1354ab78426105455b426b84d622d23bfc3cb0abd048618d81210efd0b362e58594843f06642ab41218112144c254862f0c56107c211821300d210541668eaf0d223a8c72480ef1d5600640cc821f0aae114c1d6826109f2083475985c90d1e34546e681209d6710541098594859b1054211841f0a261894315862f0112327c254821300d2394c72480ef1d5600640cc821f0aae114c130820d059a1a3c68a820b1b9a047a757c4150a2618ac1098ab70d0d3ab61ca8d108eff0c6c044877f0a2515ce2b4857300053aae11d8ea9811600a226fc0f109bd1dfe469862b092a1dfc3488e9f94c620043988a989d3726944db86050dbd1dfe109868b065a1cee61b896e859b15b42d240898a2612a4319862f0c4a12541938671059a0222398c0c717f50b36112822104260b3238bc3af08cd0b361a18691084601a420a87171486173439887371c9200a439d82cd0cbd1cde2e68a3e8e631dfc3988a4e8e2f0d1c348841f084601a420a87371d463924014879b059a1ccc38b4e7b818e2ea239bc7990ec51cce06384b68113144c3128671044a12a4317842304260222398ce49005102263488069082a02240148e491ca5022639b87310e66190c0444e4987721f3e0e785568eef082c130473f8c360ad238fc817018e296218dc12b0426105438f831b1d361f3c6b085971d3e255a18dc4150426220c46985970c360c6a38fc41f00d2392439a871f0eee031c73d8ba90e7d3a9e1dc84669d4b06ac15c4ea38b9a165c51f87fd1d3f186c70e4e9b9ac225ba749c0c7057116660e2855684d714a42cc419f833e09ac11d4e8d8d1a1a2c32985a49cff19343454e7d816603ba73cc0c7097539ae0b6818c8f9f35843e74e53919e17344694e498442050404a4e339166173445b47258c3a0ad238bc6911cf61c9432f87169bff165c30d8527063622126f6c5970a4e2372044c7370112196a6d7c6710c421a2a68fc17d01f5180e70b86028de30ddc3784d178726392a2a9c5b90aa534561338dfe836b05e40da4ce18b72392266bc30d1c6532ce0b9818c964b1a545924ca7853e0c925f6c5b517d92b2e0bc8aca9913037472b45d78d26175a63dc5a31a2d319e3488d1e981f09ac66b4be18b7e16cc2de8be1010201fc5df8015086d2f865e5807e97bf10d421984a106fa132a5eec4350866009c1c48bd904712f2e0098015046a024c2194bc98cda1a1c346862b0642144a5e3c6190a0d2f1609e8514977f04f45dec5130c660caa5dcc47b176709bc04a4baf8a52165a1fcc47707f12dde0d88e5296cf18b41924b61827a1e5a5a3c2a505bd2cde315866896530ce43444b25867a39b2590cded0b552c7e31982e296370a7c1934b17982204a22d2c47504de16942f54b05872e1dc2513cdb90a92149c5134a2994aa0e5c5144acb818239aa3cbc4a10a251cf60bc8d908dd714f401446d18d3618421ecc56507b11ade0cf8d1483af075c1a6460b8b6e14fc21285a88c0b265c27289b08aa708a412d44db83161a541b644d9808e01ea166c777011313943c24055852e187a00bc05307c2005c0448055059a0fb41f383eb17be2f9426c809716ed0b360298051164a1e1426786ea80ab138475b80548597057403e4089802e1e1426b84db011213843ab8b04836b14340a341918c7604ce31b84f882231a4c34340f3895618d2044c01701121e6c75187568113022400b83ed0cc1022600b8ead0111033602980510241022602a8bc900a22dc402880a904162d1202ac11100a206d40998b4f01522d04302855300a206d41f0811100a62c7c0558133169e005c1f18b49059a)) (q (ReplayFast.packedGroup 6 0xb8a761c4e509d2277a75ec93111b62192757c1b11d25399e35b8b468da30a443684e53818e3b02719c0c7175224aa6f6c18106b52c5e27288bc960b07946bb4a4b8c9a1a1a427c84f122e236c5254a7f9a861724343864d1236236c428499983620aca46cc8d9122b350c2e486870c7e197246cca49122a1f26324865c8963201c3e485290c920a5c02a865b09620ad23e3c0c70f8d229e46c88dd0a52193434385c90b211e6645688a70c9a1e64343406d915201b469b88d8915334dc454481d9a6e20724cac1b11709236e0d88d828e2b0e5c2e6844904862c1210cc3891ccd01b62e6839708922c14037806d03261c5410c48ab827a207e33886250a251f0632b8b468c0b207c46d88ab078f0e5c0378448824316143e083c70d26175c5268d6702420cb452388b1132a26643208604932b0d4c13c891304b61f4e14b8dec8c0b196c30289948f8329fc58b83c70d2629346b387c111a61f4c06388150f96255c32f4a7d84f2096a3e9cebd0f8f255c5d347c194fe2c5c0908a7d0fa629fc1e38b170d26293453e832d1ace175c3e0835304f2096c0d582b3052e1f1a3e0ce330f8129f61e38a7f082a29f47294ea3975224c253ec28d14f93a7e06384b89ca7394c06382b9056a06ac14a825f065601ac0958acc9ca7233c45283970892394c3b84e9b8a4e38aa746c27906ad394e0d5806b04bd38ce69b87ba878f15f41e34dff865a0d4a6f6c1ab0565366e23484750c21363625481430a252d9e20a85cc921f2ea44874121867204823fdc62d1a110f1e1098a7f162e10543498d6706ca175c3fd83c70b9a2d9c52b8d3714a12d9e2e68b67102a39ec49c4b678bae2d9c2e68ba71a6e3aba1e3c5d70ff636341e38a4a9b1b36345d78a489b1b2ebc4038e7b12651fee3fd87258e4a173469b88de9acf0d0c32a868a8e4b236c5d788d889731c9425c4ced872e12ea1e3ca9f14d60f1c4044bfb892e0e5c25a4bc78c660c9a5b3c4e514c6173452f4b17827a144c5de84a9071208942198cfb156f01cc06d816894ff02245df800c94fb071412d459986fa1662526cb670d150036398800c94770a5c24d861e90ef13943f947998b92350a3c9c65f10ed0036044800d0656189c64f400d801a051c0128c1b08711d7e1928177028d0036044800d0f25033600b875e801b18e40348423083e2ef40a181410f3215ec0068e7d176233b41b284f901991e665ab8799037a096a4bdc58709f11e665ab802900ee09723c9c41f00d21054398869302420d1433886210d0e172404a87991a861e4a4bac5fb0d0d25ce273865a92df11a424849698c9e15a2474cd63056a0a5c4744967887211a423348c78c76327a2cac069098a131c1be8d8c86b318ec1eb42cd89ce298a0ebc6911cfd068e27981a2811302241ac81d70b2a0b32408c023004a08ec04984388fdf023c0488b168e7703146b14595842610542ca8ec30e751efe0958d608e771efc751821310223a6c4b7873b065a0cbc3478655125916563df8ea3033e341c10984150fde259c46389690b2a172c54a49699d462a6a4b3c9670b2a165c2e685cb0a46231454e47ef9d462a62166c7ef0f7e067c6838213082a231c46988d5059a2342408c7b70c420f5a3fdcded11c5075e044835903ad1cde011814a86b30d640448213082a1cdc4088ec30ff525662728a5e8ff71fec4088d07042610544b989591016259c72285970a46184c30d8527126a2a7432988c50d1e075419682ce92cf17345504963875a3a52408c81112b2202c710892c917311fc2fa47fb844a01e43fd88af803622ba408c8b91021256e0c08354917301e420a897312b22a1452b880b12720a5c45c82b48ff71fec74a846908720e2c2cc4959844201e403484750b4a10e4329801b07120e2c4708323064218d43358e8c91c3059c465c185012923261c78e58917314ac062812b02d122be046843890231fbc109841511a618e4338869311aa16542e5856d11a1202e1a188ca8ff701a41d383b9005204e43fcc0cf02d11fbe20a82131ca51ede34a868686b3022445c87b703ae1fbc3fc87bf033e341c10984151d460d643fd88c7101616542cb85cb0c261974409480b902e34dc40847fb8ff622142ca8597025a172c2918613118a366a3fdc88112fa256c24c80c717f625921acc5cd0ff622142ca85970b96148c4628359025a201a3fdca4d10163b144ba47f98f7e067c6838213082a3a8c3fc88af11c2232476187fa91c33b0c51e48c98532031c2cb85230c322382457cec312d11fe62e68a7f0b2a165c2e58523118a29f23f7c08911721edc3fc8ea3115e1fbc24c88c89197195434748c99d3e1fba457cea3042622044ac897b0932031c45784b6918f194c2988568915f13944b147f9811222e43fc87b6910f138425b4881825a35823fcc9670ff228ec147c0c71ac5075e3df86931ace09b411d802708720244244828f03ad1efe23a826f162d1ede45c8089042610543df8881115e1edc45b812d110b2f1c2cb47bf811222e4442857d033e341c1098415110e231c46487bf0b2a165c55b85cb0a4623143dd48c98a5604b444148c78426105446585950b2e2adc2e58523118e23163298568910b084c20a8e33110e17346ff8885118a04b43dc4887910e23243de8ec5825a14aa751c64d0d2239fc343826d08ea2c5e11d80270871) (ReplayFast.packedGroup 6 0xce43454b05924e333c4864a858cbe24b24e3c927125e243441389c711e929fe319862b0d160c94336821e943f27e450f8a6294bb170406f8a3b099603343178633094612946008d0b00ca297423280751809297603285c101be132c3178c01094a128c21c84690f7230122ddc6390b76327a526c3b506fa10ca525c639055614dc31a4a499536288c4fe8711882e1c4251dc0df09e61332302c0df0c0928e627084cc921f125430e890e943f190c4b94a1b8cae2c124e3c27d0f560d4c24a8633065a3acc6674933866e0bcc5a34917818a3a9248ac08f02fe3472487ce1b0995055e32882a5064a1adc0ab48df89ea1f1a46ec27d1d95236614b82b506b603140c08164918f0a941a18326916f084c45ac2a506860c92455c4b30cc1200674f8800915317242f845f384fa17ca453c27d0be121ee0d88db890d707c45a3443786fa10da42ec12b0a0d1f2e3488a4a86370c6c34a87ca909f1adc6bb481d871e2c24266480f8c861972403c04300f51fa64318a8b11b624b23e4c64b1d6d1f1e06f84cc801b16140068a990bae34dc54842fb85120842006c5850019055e17d8b46801b055c46b86931ace055c006863b0ce216fc2dd8ebd151d1c6e0d8871a8f8b037c26547c18cae1ef629e863482af055c20a86930afa245446747bb8d6e0c923dcc075076e119a3d8c32b064e09b411a415782ae1ec4006843706fa0e243d547b1801a1eb631d8cf48f57131426584e1018a068a3d4c63106491c962738a5e8e370adc38d854a8b2b0e3c2654449818a2ea20d1ceb90cb5055e2be800d0e4a055c46b844910ca06c425081a28893055c547408985ee02220d1c7710e360ae20abc725001a1ea42248157001a2d842508513082a068c3fe87ad0b9a34dc2708213098a0e3c1db87710b2a06ac6a482ab03be14f40d44157894210540ab866109c21eaa0abc4a10a2604ac0ab80c5098e138432d865f0c821a4c2eb8d671265055e0ab82b9056a217c30d82430b2d11260068b610e4a1ea422487fd0f5a13843d847ad8cb6331c32085d71a91112639287a9001a11243d884e1198e197c0d887ad104d1ec625087aa88931284289812b082a2884224885e8f5300345b087a90f62175c3dd47b18f921ec43d6c6931acd1ea6392800d0942144c3d485bd082a233c6a185c916711eae46484c48f5304ac20a881b114a1126037844902ae1c6e1c780c50995068e00b81a30e351e662df88c68e4b16fc463800c8e2b13cc26344b19752197c06284e1098d01b6250804d0092132a006c585001a01b434985d71ace12c2036c58500d9087e10f823480db15f438a800d00da175c3cc84150e4a172440347998d26359c21a8dd30c7e197451e8a4f123628e42938a3a8e6309e46f64715801a22ec2eb8d37116900362be858500da175c3498d67001a1c545458731154624e47558a848e6300343498d670bae2a443e4892c8e2b238c46f87c910f5168624c849714b900362be806d0b42003438a88af0872009c39285db046a16f43498671149a189c39887628e4b16f459c47158b7a306a006c5bd00da22bc034800d0e62306c5ab45a180da105421a84370126374c66a80270c5a18fc39285bf046a0cac09587990b42196c27288530e2a286a2d0c52b0b411e663cc8959151d1e66295865b15011c960368c1b086918160c5816a8b43287c38a885c878f0e5c1ca89c6843f14dc10f4159872a12d2090c04d078502260f287c0801b00340448e4080db1054090866d0cde16fc2dd85bd00da175c6b38159078e12c652889170f92295a1e3c5d7078e12c453f8a4e8963175c46c43c7916a21d43e488ba80db04842de85bb0b7e19bc33684150bae05643d4806d09620f1c40a8d37101d0f1e3e38a2b153e0f1c43644b18c0a1ef2036c1210b7e16f43d4866d0cde056403685a10f3216f42dd84150962203438a87ea896319b46b385d70b7a2f8420a84b10e2a1c923d4cbbf17ba11d45e447258fd21f243e244b18cda359c2eb85bb0e4a12c23ccc5d70b7e10543cc87af10d62efc1098bae8f332f843cc85d70b7e10542e68d3704262efc3d547998b7616fc3d48725827a05a40628959174d1686336866f0b7a05642eb85bb0b7e10542d08725115a1c5446e47258e4a1c5445447258f722efc10987248b43207441041598c9a39fc66a8687086616841c48513063e18d2036c1210cda359c2de85bb0b7e105403680c70f320564750890e8f33031c6b38ba9104d01b633685d70b7a16ec3d6806d0e2a22a43cc47cb86722932036c31100da229a3d6c5d70b7616fc33687ad1d9e20823d6c5bf0bae20720acc06f018e105422380a702b104862be86930f961eb46b38121109e2ce42e485d7082a201a404c141068e144c315868a900f350c7218a488f971eb459c85c90bae105445b8e4311691eb62be86931156359c0908e33100e1ef43d6880911b61f2a403cb390b921a4c45584150bae350c72188069c673b3420a8e330d26359c2c280c70f8e3afa719cb390b921a4c6b38d431c652ce63498b389d9b175c76688df0b0a34dc4714ecd8d26175c20a8ecd0cb23b3e32686870b92350c4534ecd8bae235c32e88d18c822342765c35b1d960932698c32d1a613b2e0aa82b89d930a441b54ec7883e04f45df85130c5e18cc68583270aae09b4229823502ce00647274ec58cae)))) (q (q (ReplayFast.packedGroup 6 0x11cc2904ea5890e0252750c0270955329e1a28c6704de329a74cc5850b8d3a2e34886370b0a398e2e3867090e721cc711c13d1ccd37b614b849b1add36fe3d8832b0046009c2558e089a3b319c1378234910f031444348d9853e0c0446c4b0f961e0afa045ca4b011531ee2e485190f952f2e049826f14f12efe0e4830319f129e634a8e228be709f42f983530b920cb46334a4b853e23ce1818da091e30bfc6d048ef8d661bda46ccd0b0579233628c832d03ad21d602381688a0b105c66785050c3214642c885c90f951b8e20b8e4482af172c453410d823a1b8a064c34302ad022e2bf808b11ae043404586f51161022e064813d011621ce19c8bbe8117022c064857d027a21944d88a9b04fa231c46c89308e1711cc21941a3818a0592045c0c9027a231c086808b0b020ec438581a30cbe23bc47988ed0f270e44688470b8346197c47841a3827a068c0628a4d02ca004c0c087b106aa18cc196851717960ca237ace2f117903262c080c88cef1464345452f9b0600d414b80550a5e14b630f8ccf0a5a02b437a40c981160324086847d0cee22b444f88bb0e16233233bc0c901160434525847d0cee1e4c439870b0cbe21c2439c65f10e519de064810d149611f432f88748193292c04580c885cf0c2426d40c9862205340868a790192288c4fe867514f62a6433b839119b60b9c486c5190bad032648684e9133a02344e089e91076105c14b8645093214ac15a82b30c3e02b406481ad0a5a1bd253cc10d14f12c4e71088fa94f3291c71089128deb04bc37a800a921b197c48689010e16249a525c08b14960434463812b144619d453d8ccf1531293603f81689267004c01383be8d6f36fc35b86551265292e08689c7876219824b9c5d90a41221620b888492330e9c2ab48258b8201d4753476b8b82005403a83b912cd19de4988a950cea3a2c54c467594f616ee24c8a4688fb235c44b84e91161023648984e91201022e58985c1011604f4046867d064e0ca43198631055a019c28b89c700ea0ee47318168811b17047638bc481172c4c2e0810d01160e3c1d383ad07720ec42dd869508fa03143ae8675180a31ec525863f0caa19dc193812b02be02341d88a4d08c611fc25d82b5052e24644788cc310491d760318069010e384223ec08b075a043423e86758762005c3ae86df0ed511f65d18b130d2a16ec086808b075a0ee41d3838f18f637b4525822b0c7e194c33a86770ce634741ed812b026a0254526847d08fe0ec44b98e8714f226a4661885a949b10541d889730cb629324b9ca31148e25cc4e84ded980a31ec1928677149529362958a7a9497008c2558a4a91c3301419243b191c23b0c1d848e19462291c27389d08f57019400f87b0811b22f436f88d6811716042dd85c1021a13e4046808a876327f42718a66811716ec2e0810d17ba022c01080250a6a155c10282070762238409281271a761eac6f6846691c3375c07d808f1a390ec60128021068a0d1c07d8125024e056c69d8465083a2382045cb130b82259c1d8806300ea18b433b808b064922be2058126876317044b383b100c601d45258c7a8f57119422f815d0922024c68e408d811a22bc388c49108bd087e29b81bb0aad022e10f808b045631ea1d8c62f0c6612ac2ab81391a15043608683bb07620ea4388829f01d62e8c16181bf019a31ea388c10d076a0ec452685bb0f560e3c46188a511a6235438888969ccf193419c8b0918ce11ec2908083122904362bf810c9c8710d4719c47308ea1f2a086c10d053e03ac3e3c1c90585043608684a10f89043608687ab0f8e381a70dc5290b96164a703cbe111ad37b620e84909a93230c4528ccf11a5287e0b881648f571eac50f8a4d89422d8409e851d149a145a66ac3270652019c6024cc780ca019c1944a1f8f5618e450f86911d3131ee602802902721ec250fc0df174616ec3d583b507760ec41d4838f019a287c6028e0d02d6041c1738a4994ba1972173ca4914f5041e1a1865505ce0c940838e669837298427389f6980b0aac156802897c3297432d4bdd854a213e1a18655109e0c9250fca1f15312efe194832700ce18b45df47fb8ff62c225e6c33906d92d5e06f81690f62004c03f496792ce1192086c639054a0d0c32a88c7064a04d45ab8235021a38225abc343054a0c94049826f0a42202a3d5cbcd0f561f1253fc263046924560bc89148f571eac5ee833917c11eae3d58a7f0996031431c8b570b7630140eb8ea2980b0cb419c8ba9180929fe3158633183629fc3474c1b8c562c245f0c32d0b761eac2bf8be0980b24bc4138def11e92f8654d88651bde26c23d5c7ab179b128470b8b61027a132c28e8517018a035c07489c70866009c5e687b0977f1a5419c8d1d06522a16137868894bb190c322891c938f04f458984230cea19f47038ea91a391eae4e387aa85cf0a941a186550f760b9a4e3ca5d021a2efc5ee89c70f8f13843e349c7938e2a125eec6330c560c9419381790a42024c23d821f179319b434449c78b760ce44e34bbf8c6618bc2e08b13180219f4685832502f2087c5d3c0930a410436319862b06860c9435b82e7168e04343e34a5d94ba1eaa5abc2a510160d0c32a8b39864a31ec31a4a5d8f8e18ac5848b390b7629742708a85138f197c4e34b398c66202c1a18a7f864a09bc53f4b098d2a) (q (ReplayFast.packedGroup 6 0x3bae1348dfc9dd30d0419f80949dcf16ac60785689dcb018c03484649dc7019403485169dc303e41714edf823605aa76ec1dd035131966028c64811b02344984b4787762d1a76dc4a1094a052a76cc0df174531966648c65005102de05b81689daf05b40a547f982761fe276ac02902723352142c25f04c20a1411d4ddb853a376a769c3b508cd3b3e11f83529d930ea425184ca9d8f173c2d54c5980ca019c195474198b21d0461547378e6e08ca6dfc0691b7d3b0e0bf832691eb04ec47a4ebd84c608da745c26304d216aa733c2630465391e14f82be9c4705dc0a54e07842e35826ffc29f11e136fe1be80289b27024c1194d49815603d268fc26d0475238e47188209a3b0e242184c75826e144a632caef01ae30ce09c80c3021205921bdc37b173d2f7668f811e97b331d4619823f18c9238e444821711c52ef62d785d50465035606a8028973f0a841518028968f0ea45a34b61854e0aa40144b5788da12325a3c0eb1c8e0b0c1508028960b03ac1624aef999200a406b84c6952f05ac0b4818502952a4603c8462950b2d4404b8b9e949703741624a378c660b7a517c9b1133b265c2748986922b1a140be82dc816b02d405b863491eb12a428945998a6616e411485ab0b3204f45de8685065116662cc85b9045201e40e2825e914b16e41eb4599845214cc2dc85af0b5611d42cc8430911b23242664873871e1532431c99d13ae139c51b485b90b613a427289dc90b728bc27389ce889f113c33848479bae05923d5c2130f55209e09e85168fd3172475c47ab882a165a3bfc45f00fd1d5e1bd83da8e37237c15e424b872e092a35bc5cb0efd14be43781b111c914b65388bfb145512c61a38135064d092e1ca89ca835f0e5c1ca89be80ab149c02a41078b9621e2064c345150a0c92045c52f09c2092c04580c9151e041c3198295053e233c15a80c512b2131c51f41078496022c44687ab14ea14bc545885f01922a3c18888f5119e06bc49587570d6e22d408380df151a26b41098aef02d506be0a68645052e12c415a82b3092a06b40d78a5f0a5a139c5108eab13e914be125808b01922a3c36f8a5e8497092c14a829f0a5e234c4cc88628a5f092c319888d114a21cc3f48847111a149c12582a5052a18cc188871b104e216c297885290e7092c14f8847054a21ca423c0c904960a7c46b8633111a219414a8846914b138458c484f831622923f4c24b111a18cc09e8bd90a3a145c06f87e8908f149c38d47e9899605a42298bde8deb36e454a424b8dea211c431888d0116092c3f44847922a1bd444687ab0622292c429885b0a5e213c413452f829a14bc32f884709ce3aac41d4a4b8dea2454446824b14911bae29d86ea946316f41d58d92922b032437a8ebd0dea0324446824b10c9230e3e080288deb1bd448a888d11ea1eac45e88c30936139c44b8eab16ae04ac6a446f59462234c47a86f4946322340648a3117ba381a518c52701d638e416149af874a132a48ac0c9122a235a4d4c69b1d91092e45a80df020e084c0b5806b049525ce0d882b90566031430d8ecf09951eae09e83270c7612845b086830f55245644688f581d62c3a46fc1b9038e00a246cc519082a1402452c3091781223637a808b111a28fc7178a5e911b1bd4064808b151d21e65c285f1047e3ae240dc2130b92164a37aca4b01921e5440d86f517ba38bc42988db12391bd652580c90f2a1bd440d48738cbe21e240dc0c91532299c46b881b17ba24c240dc4970a4e3b423caca47101e28c20d1c12b03451d5e34983430caa231c6b38689026a25ca2e3c397072a27222c1c397072a2702282c46d0a41032643980c90a0a022c3ab8a2115160534188892b0b0628fc2e38a751d8e233c52f852f852e0ad424d864b0a5d171e282808b1256160c51f8757027a12845b08d290a2e1474467844917bd160e04585050eae288431b8a5f0d2219c42e385830f2627d23abc08b0a0a26b442f8d1d151a09f43ab87951bfe1a4474c89151cfd1416282881b11a6218c0d88db90aea2a4240dc81b1c46236240dc08b10363474745481b8a0a26bc4318ebf152d1eee15287bb168d14167698e6711be3b4c09a8e99065a04ac0648dbf1036223428281b11b060acc30e8b048a0b230c28288a49037149c40d885b104e37b4429488d9a3a22346f7892f11b62352446c52711ea26a44d08ded111936fe46f8ed3026a3a6418f8ec31b7d3a663488e7f1d6614826dfc6370d2219c40458e990a4e3b4c0648d291b7e3b5c68e8ed49daf3b6440d4ed5932a223475f88d49b7f3b5c4584d6f80ea05aa46fcd6f11be18cc70248df8d2218dc33888df1daa11745ab4d6f8c6e03243268ed30a4e36fc14a829f1ade3b5c15981b11db3216c413885309323b4276bc84d11b6244a6b7c8c310f222f445884991add3b563268691061e05a40b381130cd13b4e31b808b0d2219c43ab8e989da30a5c6b74d81852e192c6c04aef80d62bba767c38f0a95381606f84f5098d34762de83648f5738143d84757827a3aa43d586331a3a145c5ec832900d2146428f83450eae0252766c1b11d970acc30d85489d8f0a7c761c0eb1afd3afe13e8def065a22a46334d1d85560c7468e4eb98a4e164a759c69118ce11ec73f4eab875628ea3d5cea90f561ec41958327003209b41a380949d53147420f85149d4f) (ReplayFast.packedGroup 6 0x285a806c40b09250dee34a836d06d63bac344405780ae0dea805c06b04821d02804c1190005401e1388d68a00b17445925003899e0f3c7c9cf9309d5080e101868aa00311a42184fff82ce010c0b24ffd809201140b44083810606327fdc2171c353fe61828d9c91870a746ed88c29fef16fc36b4ff58166051a7f9c0b302da051a7f8c04300f93fbe1778d2c9fdb16bc12f84751ce13a5e2db8e968473009c119823904de182a7f5c4271b852eae2df8baa9fd30c0c5254fe78b7208a412f4ae58ba21a222eac5d515c93f965cf82c29fc70edc2654fe1853a0bb407082c094b7190c52d403f809200fc0924fdf83823d827eec5c504c1357614e8f1f05d235741b54fdb88d2114421a4fd980d211cc6fe4fd782f23a9a62ec3cb18b92d965af83f116c93f5629c85330b153f4e2e185569fa316e42d44fcf89ca2fea7e6c5c91c7d211e423811e9f9716e411485ae9f93109c6e54fc78cda3f1603d8464952317145484f1781663c5a7e1c4211f8316dc1c34fbf87c232fa7dec3ff197d3eee2b28dfa9a3717e468d4fb98a66155a590c5fb08de2c827dbc67f0c69168e34085a30c693ed634386290b510f462ae83d09f6709a46aa4fad87c631027cbc4cf13bd180630084909c13382411d4b218816124221cc509164210e21ecc17b01f509d613a83d908f2008404a4e4d87fe1b4a6eecdab1bb92ede5db855d0df61a940ec4e1f8a1a341a5dbc55d06ea0f4a5d5c5bd1c992e4634980950bb2374c236861096e3195434983430d1217443dd4b5f96e22d7c1f58cae96e30f8c1f38b7096f7267c3ea80c7111d2dd65ba8b9116f62eaa5c8c35116f62eda514ca2915392df67cb8afe96f301341e240f79f66097a061c0f701852dce00383ce96870cac0bb83248f0f34742188fad0c691de605f81448ea7004c01383c28e9f14a470f472981d62e8a38cc7190e511d3606e8ba28e8b01a40338b428e5b1de427287868e4717047da416380c601940b187230e5a2dca38cc7190ea61d3c3a6874500df085c037474780c6019c5be406f80d2018c033806500de2e445bc8417025a1d1a7dac3b51dc93ece007801f051a074a7d8c021000539ce03480671ce52f9e031806717cd3ebe2e0875d075a3b92634cc69173131e604280830af20d3263bc06700ca31da3d1c4c307851d26033806518f11cb639687a3042e1d227d6c027004a0aba7d5c1c114953ea62df83648f170ed43c58c008f7b194c3de4fa7804a129c7d2c5171e82144266ac029028633527d1c06700d20b6a3e7c5c307761f3a7d0c2291f3f01f412f4f9d8a6e06f46004f9b8aee32fa7ccc6390c46188431b858b03ee15a27cbc3eb15f52b9e05180a115cd3e5630d82b29f271b643814f919ca2151a6bcc05b1af23c427c7c57714693e3610683709f172c4c4ed4f8993a2031c3ee4f0d8db21bb2744cf0d1d12016a7c3c45907f93e160f4821095db031c3f24aeb95da2bd457583ed041e2aca576c3e507e62bb41078ab49f0720140638a469f03161c7bfc6370c760ec27bec63d0c6e18ec23e863910ca06c45474f7b89d228fa7bcc0371e193dde29c85aa8ff705cc0b687fa9e4b172c7928e449eeb14e47b9c5dd0b5529f61978cc106a6084c53e4f7184f23bea7b7c217196d10e61c4850908713db605a80289ed71a5419e860e9ed30ce41b5473d8a2e1cf42884f67844a0caa373c0130dcd3d961da84c49dd711ec7754f638bba1f2a5e2c42717893b0e0bc8ec28033009c00f801900262382635c7cb18d6319a7aec03b00fd3d5602584c49d8f14e47634b7b9eba3d545bd4f6185d6373a2e7c5cf070d3d7e033826f1aa93d760aa8b7a946f18ac51b4f5b8bd611ec3454f5984de08ea7abc46b07b92dee5c1814f16f53d560a98be89ea71e7c39781b10e713d462a085b09e9f0a6415b4f4d815e03d27a5ce0904651f6e0bb832105911b7e3ed86df0fc93d2627d814687ef382467e43cd87ee0f327a3c37907a13d1632188fc9e87051479fc0111e7d3d060bc81448aa315447984f3f804a0f0279ec027004a0abc6d54f3b9a9a09440d443df88e20e0c1ef4f3986fa1c2a785c5b51e153cde336825a93530c244d44f35884e145a799c0e505893cc602681d29e5f2e7c01480d1057d3cb61768655053a3c8434a833d05c203f41b64f2b8cb6184c2a44f2988e610c26edc63d1bb53c9e2db826a9e4b10f42f74f23999213126cdc213186d174e6cd85d30b5121de0c4833b06d11fb643b87ec9e430ba46964f1f85d2373a77dc5271df6152278ec04d1b7d3c6e228848e9e3308bc110808a9e2f057c0a34f1589a23522789c4d31ce93c461bc83ce9e1f02b409841a7846e08cc0d385a8817302e40da4f0d86ea0f94259839a9e1714cc2d54f098ba216aa783c59d0ce119de19686769e0b14e43864f0385ee0b7238ac0df0e291e162798c9c819b03343c2479b8c6218a417140cd819a1e6c32180cd0cba1e6a780cb3b0aba2d2a066c58901993bfe3498e6c9dfb0a6c19782ce9df73ae40d5821304b53be62e1878b0aad1c362dc870c979b1a545e64ec78b663b1a77bc07905c939262e28e48980317046004e7f8d2239fa77acb9f1b4539fe326868704ea39fa779c6530bd21a221dfc04b077d3bc607d82a3057d3bbe344826f01920ca405f8146965709f41ab45d98bb22caa776c41f0a21))) (q (q (ReplayFast.packedGroup 6 0x1f5e113832d042619c433d85a9070e18c429f908b170e1f643ef87d720321f82845d08b186e2522845c89f08fa34cc44d4b8780ce03545c345f98a6618e474b85f91b611ea611487a91f9539961dd8e6509952f165e283211e692f162db84270d0a16b23edcbe3178a18bc3ed508993ea240446d883a8fb7109c7e487db0a29421e4ed824b140942161a18088a10718d412bc0cd04ad2bb657689daa103034438d4f058bba3c1238dc0cd0e35237e06681b911be14fc643507f995616a283ec53f1e5141ee2ee8e5ea0f317742c55077867a136a4a2c94509ca250a172c5b90ce102de1128079016e0dfc1c482e4816f033476a8029064202da83ac5390bba16ac3368e5ea0e70e9426240d5819a039c06a4ed78046089476b49698a7216e42d88c0f12d11ade29486b6a0e30734130506f8d2a0dc2836c5190b921eda835c2ff1c8e044c5e64b2381d62c8a834c6970115419e14f8152a0cb03ac265506389f610c2830c4fb02612c8e591905d8c66132a767c32f1d9e33027eec0791fb9404607584cb0c660afa6cbc5390bba231269cc66d0b513336118832a90eb012c43a4c1d8b7208a45ff83290c4e18c4338867b0e1929762508ccc90e70ce46639010866b194c7ea85dd1cbe0cd42b4401b9b2e307482e82a30036132606688de8037297426483091c6a416c27a8c1d038e365c31989af10e6006c82e862d052a0c24809832d0d6a3ba469c8a7b063204b44024d398a3a1e5a52ec3091a5a297469c905aa0bf3ba4809505d81ca0bfc6968578a0b703946cb8633098d416642984e7107540565008e0b1079335e2d485af04de3d2a631c32d202521ce07282ff1a5a29340c5816b1bae4052264c2ff1a42039469685791b2e30740d582a320b20334264804d00520ea4439896a89930bfc69080e51b2e18cc69688e70c5a335c4b88c63099141661508d9685f3194417c50578caa022c1a18ae4a0ab214c272884c97170144432423f847e2e2a7b6c7b70699142628484731a3937e632d86150a06296a6edccc9099531867f984c885db01a463082ec990f18d4254c4a9094e00a2630c3891bb52f6e17f8368898313046794bc389ca34ca5dccfcb08ea1c32425cccb15351de62dc8541044e16aa387c06717711ad60bb831f0ef108260488490832f14fc2a08ff282a70ce4192405189d220ea01ec051007a3db2029c4e709d2212a00ec2d92039005e0b780fa80172f0c00b8e4704120c4c5fe8053056234b416282bf003a0a8c35a8c6d1a9a37e40f58b9d18c2312c0188153032e002c1b988de801702b4387800a8d6b0b1471a86b520a9082610482c503821ad234ec6891dd61a2a104c2c517861a745ed8e4720aa31b46fc81eb18c2312c82b8209190d415e0b8836104ce0d3414e865505c5415604d8b9c9ae7134c78846b5802e1ab6022807a8d3b306400b82c501322e7402281c100f5066e6808f4c802f0b1410382bf05460b140a68e4717860ac45a7802b03362f6c05580cb0d621ad4356805b0142025c00b8c6d173a37e40f5806318c2312c34e88de833734b46eb8d2d1c8e00740298bc317fa02b401582bf05460b140cd814d0562032c358809701422e74636804503d637e40148c4b18c21a761b9869c96c72d8c650437b883235cc788436f8d2a0dba174cdc1067a0ba41bd50538c66128c25288df1645136623184d908bd414603c85c512cd413e0e28fd29dbb089c2a08edca09b18ac343504ba01215a2824c4f31a9d35162798d44a08f04b473c504582f20522821c5dd070d410652d865ca07f06dc0e180288e6712643994e79865e30ba12cc3951cf1067e0fb819f04b140f679f8fa4a07731cc0f482731e1502ee05d83d8a07318ec6d950359cb227e2810c0910126021c6028b6106993fce06980e300513f5e29c90209f5736c481a4fa788463e9a2e9c5b30ba52f2e0478bca9ed7171470a4ae58d262b9278dc3031f5515461788f6a833b06742a84f0f88d23c6a784c4cf1ce93bbe0a78f0e995b16cc784487785e621da0adc15b1fe5173e2d985ce977b0d14777464f8b662ef2142c5bf050915ce327857297970cfc5e548098a3e20223e0c2a70f81146e28d8d48976716a42d78479176532ae2868fd696cb06241b44b6396c602a46374b63814608345a84b5f86c619c25aec50d0db52c7e3158b1e96b32d645af83ed07d20f945ae4b5996ca2d641f983ef16c52d6665583f516b12d965b28cac9d1f3a3c64a501b8d32406a81bc279117140d6669808a85f313d417c503386122f32818c2f120271a548094e298c7238a26e9c51d1ba540be34d86d6a05b199c60c502b8746131277ec1e103ca17aa0bac655118e0a941a181749d070d1419445318a623002638c6391d05318e3228d388dab0cbc6f78efd0daa33025b2cb65196109066318ba1048231c2814c5c108460e9c232460188de1802176c2ed1e5e038469650278a3e145428881770c561a3a812c0950a3a178c811c5150a220b24315862f1612202c3478dd50b6140862ee83870b6216e460747a380961e8a80fc211203b09c40f4501b860219a615e862d0cd140662928e2aa02f193466b50159eba047a6aec33d1ab9404e1bd868aa0230ce41bd8b089f7316d47dc4f698d2a3da2702c4e11d012cde70284f5166d403e42c8589106d285e7e4862f1e69171e2e389d90726) (ReplayFast.packedGroup 6 0x281418c8660811b02344f98a5b10b6196a046c49902020e2c4a485b7011a19542e7852b141214e482185dd0b56105410985010a321a3c19683170c3638e42b9452b8a56198423e8ec10cba12cc5bf452b93ee3224295812d0fb9173e4a4808d093236e40d58d370ae636ec32389e68b4706ac06285a3113e06c457688451d2a25bc77b45a3853a0b0a2b9c2991ec2227a046c4990b6e15cc04685a3132219144ce865a8b4733041098e211eea2822046c9051216194c29c90430bba16ac20a82130a021464347808d065a196c30b83168ae712642928573053636a22b9c90b0c82120e32d84e511f90e2e4f5838b1206120c4ff80cd0b6e410c21084150bba14e42d586550932140428c868f06963792241ca050c820c6432d438b940a0c6432f41a584da069c3de83f6820306942c28100862b370c83e8cac834b0e2c0d289eb1386273a0d2c101062a069424189d713b6105c69b89d50bae146428086150cb9120e1cb8e9b141a218c7434335882e350a0d2c1a502020cd44ed8d3713aa175c2e78d351d8e146420a832d0426140430e8316866b04042b88315072e3a1c7258774862b069408089d3140a126419a8a01082e333c66d85190bae27fc3208529062a2eba19aca0509321f5c4ff85d711b2173a18cca05035f13944f041a59296254c4a38943072e25147434101834a04044df8941137615d419a4101820227d424189cf035e0c62241c9f5034a15cc241459b8aea27522b9ce9b082e350c2e485730f95120e4fa8101034a275c1e38e4b0aea281a0d2c1a50717272c4dd90790c8626f2174c0cd0caa0ba20d2c101034a273c4eb89d913a6105c1c589d50ca6120c4c08d430b921edc2b9c519197a2732241c483050217d21c5ce4513b10c6672c89ee834b04044fa83971cb206945064101820215cc2d1831913761b544df833589321d9218cc57302021b542d1838b0b3626044e989d50c9a04ac032830b019a36e40d5833518c60c622cdc38b13a604042b986d513aa27644e785a30d2204ac84788351cf21f8445388fb0c3a172439b8e6c871704042b986d513ea0e5c1c589f5072e15cc3c3859b19d51e1e4fa83970b4604042b986d50d2204ac3c38e4b13151e1e1cb8e4b1d0e138473c8e5d12091cde19683188b4704042b986d50b46250236ac64d0c6e3d8c29c8acb02f2377c31a4573820216342c585590f0e1cdc4b48573139627244bf86d511f115ce4b481010b161cdc3c385590b1a15cc4ec89db130223ec36ac6450da925a64a1857312811cde2ee85390ca607942b48ce30b52220484585b902ee0d2439b45738202162c2b98969138727cc7e789dc92d304ac29547878bba14e432986950f6e1a240bf8acb1c46377c01286351e5219bc2d44573825627ac295c5dd0a7237c428c852b20f6105469c4335852a0a6415e8892834b39447154101834a1894315862f0c660cd434887bd02023d8c2ee90431fae25a408c84770ae504060d28335092a04044dd89410ecb1a443b24101866a069434887bd0c4a040484787868fc3392c2f9843d0eb11e1e7838c6719fa008c75045a392963e2c4a14335834a18cc317862b0c4a168c2ee878720863f5c336856902320cd23c3c62f0c563474671850901260244462868f03ca3db22d1cb870f0e168a3dec62b1a3a14246e44787834a12543f083971c9612d43baca0909ca278a3b2c9c3138a14946dc81ab0cd2224414c861f0c8e26f2334c305058a221c334459b89c23a1a1c5ce4b13d906960d284150f7a18dc3488575071626fc4dd84990ce2166c3e585190a011d664538c7b0a010e2e4e8838b0eea27aa1c5d08d07160e5c348908f0eb10e2e71984310716193434886371406423c41e9091131219c42cd8765164a1e1a846c94b1f1740644a647bd834a338c3de89cb137641e43208645138a23e429c85dd03ca23123dec1a519c6162c4f485dd0a7223140f28f8b093227d41cb84ff876212d20d2c1a521164234348908f020226fc4e489bb1066271424c84ff12fe33ac27089c3137612dc0628db9035606c418582c5112113fe4e188a71b7217240d581b10b62425c4484101a1161a4484787bd211616344fa90951286276441a9099130203344ea875b0c9a36e40d581b10616224c15e82e9052a0a8480988fb065a40743248319020213fc6dd5099a116275413e85f31c96110c12688a7035606c42e488930b62425e1828631057942561cb8759a12a392c41f87591135425674384e10fbf0c146cf4765819a1d9432682e90602240c6cf90130536138419687dea127178c3e547df893212dc0628319058a04b40e38a4d0fbd424624185f2a11f18dc172508d834a162c845c5390bba16c25c3c9cb1a6e27120d2c1a5170e18dc3488f0718cd41e632d84e513792e1e0d2858b1103194c2ee8bc920851f864e98a0513fe1f5e5e189e08f7b27ac4e7877593da06bc72545a393b634dc4ea41a584260cb42d181a50c6e1a4432683f70b7238548218775137e250444088908eeb1dd44f587bd139d1dd63ba87bd1286220444947bd872e392c4a68c3711351dd64a58881113106961368775046606942c587bd0cde410a3bac5b90fc216e4338867b1faa16a22d1c26d0b4619bc2dc8ce51e95168e13687750466069c0d285dd0b4618dc2c547758fae18dc3ba47d78fae1f8631190790b51)) (q (ReplayFast.packedGroup 6 0x3664343862b0c5219542898dd51959023631e869680ab25242b985cf0906274c02a808d106a0a6c23e4055890627644e985cf0ae6252402a84fb05de0b244eb8e59170a00e42ba89d50b96391437885ee8593109c2db904313aa392c1c78d130be6082428e82c91d510bbe348863719a620d46d889d705de265444942ef8d2218dc6698835042e26041778b850356292a177c2ef0e6d120e4fd80550ae6173c24185f113e917ce2488d128be30234348883b0be2109c2db90431c2a27dc43d88968be320ec4fc81070be1120e4fd89870ae617cc241883b0fba229c2e48c67065a060c59544838b9e120c2b945f38b9e25242b986910c6e334c2f98a03131e210c3b68e15191216dc4848bd7141517ce2b986910c6e173c669894913ea17cc4178759130638546d184970b6e0a543b245f393be15cc4a485cf0d2218dc669805513ea0c3c6cf84e1092e12dc25a838f0c3e1724633832d018a1a4431b8cd3107609f42f98b2b08fe0604689816b00d609241268217035606c452588d28c3f229c41d45f18aea27da2e7c9d10ae627d470289c117f6277a2c1c58320690c5e32a83168ae7271c4fe408d8b8a09aa02ac08d0b0a015223ecb8111250c663168631054204065728cfd1959023608080550b7a1a4c04689d313b60c6441a8b771c2a224a18cc10100aa02344a185730fb20ec44e7812d13b634cc6fc890d13a9023608080550b7a1a4c70a8949011a173c23e8b8b17020c622e7c5cf0b7a1a4c70a8661113e2e0442245cf8cc22812046c94900aa040418689e9076202322d1c0cd175a174434986210c460a345728687195a174c0bf8de28ae71a4c6698621051a3f7472081990ae6166e11d8f5904da1a222b9c0cd0d26334c1468be71c82188c31085d115ca174c1118d510d0d023624c8e87096e0e3c062808d00f23bdc0b4841510b90c362de86931c29068e29c8ee6811b023439986de811b126444f87b31cc2146469985d711350156080808d0c6e1a440d180551286274c14d889319a63c9c41a899513ad0a6e066875b0c9a0c04174901311f60cb414d8483106a382c79389d680ab068c046864d020215cc4f88a0309320c342e789e51212192c2cd889d00aa3c9c505459b819a25443b489f120260cb41a08beb0cd21f8a2b9c1a3011a04042cd85a30c3e173c2b989eb112a2e0441c45cf861a0cf46e08b251d3224540fb88768ae727d42e7830d0af215ca2e7c499061a1a4426d8f27067a17c414c878711b6173a3c3c823132a241a2f8c871053617c233bc5b71ee517c640c85f111a5187e0668101011a068c2cd85a30c9a1a441808d5d0af2404c1a087870cd215cc41c88ff13ba0a6c24b864b0fc2187c6dd89ef0a4619dc4f64573819a1934809832d093215cc5f587dc8ae715cc3e147e18a4e085c2c985cb0aea27b23c3c0cd0602193480986911aba240c14d832d1e4e40522d1c5a3129519a60c588f101ba377c0b245a39e4e253c41581070aea25322cdc101090602322b9c573120115461458e3502260dc20d1c08d0d2218dc08081a313b2274c2a8889319a620d40d88db90b35154608086911ed620d475f89808347023408085510346120c33489eb13e2261444a88390362229c4ca85c913de16dc2d146698cd2280c421876d9d9a227233bc5b72086177465f8ee68cd3126433486770eb320bc766888a8cef3afc24c865910320a642ba883f1b76191c8074669931220f444c8759114e0a6420a85c918ce0cb480a8677186d15ce09685731cc1120e348863719a5068e24181a313d627c44c288390cd223fc1978dee8cd31a4414e82ef1c2a0af42db81ab170a27ba0d1c6910cd2068c4c788430eda24245eb87d714151db63488dc509c20bbc24c84b7018a34b233bc2130b6e16b20d1c1a3053612643488e150b6e19dc41787658be2263233bc29b09320cbc6f785cf9082149c30f864b106d068e3488499034618dc34888ed0eca229c13e8e150b9216dc6338907065a085c2e78b2a8cd3280c4c48ebf1079120e1588691047a1e1c24c84828ae7233461745518d2218dc4a5894712a224f42a8887f19a620ac2ba81b10ae5154624c84831d7e20aa241c691038219a20d1cdc5110e3fba046c08d0346274c4ed848311262c4c2a88b771069197e30c85488907276c3ad82e916250c5e066865e8347023408083171292120c4f9876d113e19dc42281b10fca068c3f047e58ca636e450447e18d2a1f8434441a383620cb43f2818b1e9e068c6ab47e595da3d3a3f0c1b1132a36e450685dd141119de44f869513e6334c31087e11be219dc6ab47e1825604b43f280791c491db634a8a0f09321db431e82e912160a6c66988450be228343ebc5b71c2917c629388791c16187c2e48b8e8907033404684830ed217c448486550cbf0cf481845f18cbe13944f244838d2a120c19e8b250b9217c413c8d5e890738847a284828f7b1a54669478790723dac44a47758caa35723b2ccd3104515ce6dc894c811b02342b94737998223ea2d1ccb70a92084c29185aa8ae7276c32e8643139902364f48101011a252418b89c7141a2e140d589910e6e242c72c838f0ae63d8444f85a309660ad22d1c4990b4612da39bc29b065e330473c8e0b042604b442287e50dab171403c825e8c2b3dc42f845cf81320922295c1ab1ec10e2e4558ec0862f) (ReplayFast.packedGroup 6 0x18cc25284a309920b02029c2eb1e5a014c1759085053a195c18181e505be0cb40b18ccb0cb6185c321885712ca382c5374163a10a32240728a0b0106058a431cb8510c50bae02989230cb9014e2bb86531226079452d829d05d60b7c19e8343065a014c29589c680a7015427384e9133a014c4318a3304fa39641f785f494b70bac51cc0e51a59287e2488460941f39dc0144a0b85d6039460181b9127a19a444349c79e56196c30b864312c221547058a6a922715dc32c89130036271a4d7c1c700960b12489c5771226198432c8d230761244e2bb805512262f82496c633135e2752495c72901aa0e948084913997632e427382cd20b22f5c4af46458cb61914495892d1cb6244a503ce211255281606c84c90589275615080d91fc61f0a39bc347068a1cda38dc3030f861c6a423c3090316211a38dc82f00461c6a0e8c0eb1646132c0e889d493e3049c4f883d894070c0c8408e46940311b42378e5e93ff071c701491d923a244a4fbcb17116127d6236846f1ed9248e3218645124527ce52e832a93e304a4058812693df0eac23349ed8cd213cc26384f32056227a4f5c17d02f61a2a48ec4e5123927a60a089e50a2a18cc76149e58282145a4efc9210cb525664ac8a3e9243190449049db8606276a35ac6b502ee364415f49dd81d6404415f80e787660e8c3e140d581ce071c0dc80d481cf0af416280e70f85035606a87c3057d276e03080e509e604a4092816f03191e16072878493b313cc69f49218c86191449049d5837e19a209fc1c91fd1030e09f80c293a7170470a49cf811e2e9a4e6cf0b05b6178c2184049808a01240b549cb8692176c77f4337866e0da24e4c4a90a2127160e48f609387072c0dd80289383170c83849bf8126123a4cbc9a109ca265a4dec3df08c126ee735812293231c2c006498f88e613624c5c48901292626048818c930f0e8c3f04985804e08ca0c3c18706d9069e0d385ac8f2f317c7a18796930718ec250863492a32544014411d823a0424171498186920252076c22504b5036607680d892ff25a426384c5074a227a4b4c4a30cd2227c1db84cc92a7206406d811e92a33d54263494f9b9a049a4a6c17f0129252e6e0847b1649251e1799076928b0ecc5b540d981b200a2443c65703ca0bdc154863d127a221a154c2a91dc1250e2f485e70129120e06b80cc82eb19541a1848302e9250637588ca927b071c7f049158f0e18d20d7c1af13a522de39488b68bc301e40b343878bbe178404a42c985920e1a3efc4f50fbd069634985d10b66069457245d78bae0d3469a490d8ba216cc5728d990c5a18a483f8326921716cc36b45839fee18ec83443158d26160a0d2c1a5062924261858872920f0e3c0628a388c1f0c2430749059eb61a2200dc0e50035015602a8e81120727f432e864313bd1eee0968e128907237c3dd405580aa13d42414901869a2404633434d82fe2e9c1a649018c9a1a443428f5b011e3a6247fc283012923f632985dd0d1d0dbe145836e91f71a541b0869c888723ec221843f087a2e5a221cc8b08862e6a47dcb9d1936110464641df83be231247cc4f51d0123c681b8e9491db14945b684ca89bf193434887cb1cfe137c101448389c2120a470c079152d2366149826704d21a3a44cc62f0c66412a2b9c177143d137e04885ea80ab015426f8573067226a201fd06b007d0ba61848872807f0ce4663829f05d2419c58d82ff1a0a375c7b48bcd1c8e093c01f819904c60624068815b005208d421788988ae7015426f8339198e0c24672889489bf15cc2c284de819b03346ed470f819a1c3a466c0cd20bd232e0668c86895303342544873819a21ca176c0cd05d9230e0668c60832f03340cb48b7819a414a34ec0cd0d3922ae066903e913f03347f9489d819a408244dc0cd176522660669024912b03348094893819a35ea448c0cd1fc9222e0668fd88dd703343754887819a230a2eac0cd0ba909d6066827490ff03346a04879819a377243bc0cd1e3921c60668fb290bb03345c8485b819a3352421c0cd16d121060668d7c907f0334635483d819a3c8a41dc0cd1ebd20e606688e0906f03347744835819a3552419c0cd1de920be0668f2e8bb303342ec482b819a3baa411c0cd1da9206606688ca8fcb033463247e3819a36fa3f0c0cd15dd1f0e0668b9e8f6703345a34787819a2d823b6c0cd1d491da60668c048ecb03347274763819a35c23adc0cd1bf91d660668de48e6f03343b14733819a345224ec0cd09391036066840c879303341e44731819a2eea36fc0cd1b1d02560668094805303340144669819a33222c1c5d10452160a32fc2010c21160e18a868689bf27444c385830cbe15cc02a864d0d22225c7c48ba912020c3c2ba82a50686359c4ef8d9f13ee0b8428c849709c2191c26f465f8ae601544fa8d27060e03146cf8cf909c206ac32f84b68b0727ec2b9863700aa1a447d589f50cd2160c04586df112220cc0d888db196e22dc47c46df872e392c4fb85dd18ce0d0c84488968b0715cc31b80550d223eac4fa86df0b051bc609e88c68dbf15cc31b869105c919a62b98d2900a9187e14f83031b3917ce6c18ba9035603142f8cfdd0e6236f22e7c2570e19120e33089fc80ab01542c2857288fb16f42e884271fd63a5c0d3862905df09b457242c9997e15a214dc5d10d26))))) (q (q (q (ReplayFast.packedGroup 6 0xe321ecca3f072228820a8c393072a284a091c06300d2021c50f4057935e015a01ec0250785006e2a881510036200c17e8551007a3c8416282bf03fe0a8c0c5836907b2048a401c0dd0079198e394892f2021006e00d84f88acf2d1464183eb18f9154634a803d070f062c06e8550807b006c01e4053935e01a41be8052866f200c54942bb997e0aea180ccbf1bf62fb206cc337167502366a68d5880a71f0c06c403d811a0bf418082c50c7a0af431880530c5a3c7c2bc82a1007a2d1c046838705fa0c04162863d057a18c4029862d19f2043c3198cd70cda3e321c3c2fd06020b14046810f051641ba180c20701190bb634d8696837f028c08ec0971739023617e808d1e3e3414150811d0d36291208ec9ff011a3c7c2bc8d050f860a8417e8cf900a6047410881bf12c20624176903b0b150bb60f1809508563f5a0dfc6990aea275208ec05313fe0234682863105460a8417e8cf90516399c17f811d1e3e15e43e182ed00aa162c18081bf16b232fc2b285b086030bb427c42ff9f721f8c16d42ed811a0a2c4ff82fd19f234141508e67054618c4029899b0aea15fc35a811d09ba015208ec3bd0fc6372a046c053023a1a6c04642bb9bf616c20dfc4930c02182a08ec1c1037207244ff82fd00a607c4100811d1faa162c27c81bf05da06244c682bb01fa159c76285790e360e1c30583bd13f50bb61b4837112c20bfc33682ed19fa16ba0dfc11d0392162c4ff8053092608242db8c5b0e360e1c305411d85fa367c02989ff04020c040f8811d0af21c6c29f802503821a6417e836b0aea06e40e48663022635fc69386330d6a33f45a483bd037e372a5a4c2fd00a614fc2bc838d168f10ac4664b2b996a2a6a1f1cc5518a60f8c62b4a93992e3ad45a84337988e0fac62542ff85fe0cdc4b04a8b997e15945f6426f84de08ca532c5ab0b5a01a412b430186021a641b84a45852215c44ea49fb96b201524e9c3bd09b9154617f89fb06d9014e17f80530aa2081c162810f1781269615e82a113a91546029858509f20ec417f82910aa126366968a44860f37ec1c6405380a60bfc103820d058a043c837415185fe274a029c3071e3e15e417e8d05054218b40a8898d2036014c2b68695112a27541b0c36113e1014e4d28053153e01545388a57072a343a4c6c151131a13e2183c34f056205440e48306948b3bc4092430780a60c1a2b3c63d057603442b3496185fe2f6c27c89f082a30bfc5228dcf02a219641d88960919718f43a4829f119529160e4815100a71964029858a940311ac24849c1858a03840e6807d1381159e2b3811919f640220dfc87706fa06fc1e149fb857e02ec08f411d9a560a74328811c93ab407c1b549d3840e406c08a82c493371244674846f0f95137674784dd1d3a2d3a497c4c3074a2752401c803169e0fa45a5480387da3ac23f9c5c10dad115e22b86d68fbb18c41c6453d8c6214ec29e80d981b20afa35acb951bf61f2a325c57f00a9157e10b885082a305442af84f907620bfc34a864b194227f45238a9b196a396c4e98a8e8c971a5450084908abf27f454a8a6711322a6a0a8c2ff02a2367a2a8cb51014231ba0a8c69905fe054478f8f21022634f226ece8507c62d220a8c57502a21f743ff87f31132200a0a8c57505fe00fc32684e10d3213742af8e7f03ae1edc35a85eb08de15fc02a89ff0aa201ec0a8455f89c219342ba84dd0afe0bfc01f864d0d3201544ff85790aa2225403d8ce90d6a0546242815089bb24bc5498a6513f6291432585290796125c26e906d0abd05460058151022640b20a8cbfd02a22e72183c8d313360c1a4d9c2690bd5266e2c48a98860f266c18349a593f2290c2718a6293372a644c684f520b526362bf80550afe298c5218ead151518661ca84f7896a18642a34307936e263418384f71b3d26364c6857f136526364c687df13360e5468889a48f171e2c39183b50b823b244b38045019a3e7403d4b239fba1b541318e0890233f747208e9515220664033804d06fa21dc41188f510210a1603e8284963709c4537c2730d112246391878b1802034c0718842839b224471b81cd19520af40708a6e923b388448e49219242197248ec91d0cc12466033806304bd22460e685c50586224431889189123073471b82c3112218c472440f78b7e019c03180f704b90ee631882a30542155c1d383b900512c5e24d8d94835f3dec0d74aed81be3164576889e9627224c30849698b821c8c1da8f65043e25a2577c3b518bd2bb6155822515970cac5a18ff481db009c14688ab0b7e03b2537c3a70f8527564ea82be94bb0ea43e146db8db6003206bc0e901ae210a50ace950fc62a42478c8f11fb9275e5288a151a2e275a519c6931d21277e639821092c3014c4ef485590aa2f5c4b04a0b916e4192501c2251ced07460e481d093ab18cc4ea47b3853e280a061c2ad018510e6239843883a31ecc39481d093bb1ca44ee403f9bfe00fa260c37f098102ee16a80ba938f3fb42d5499d811e2ef24b2c279201510e61c4843890b7331c42d49238b723e82028c05110c920e666388389133191c35b47ab8daa1eac77b405180a221323d9c7290f651916315889880a7014c2b6830303823ccc7ef85770cb201541d886449227082c7ee485784c2097c3cbc28304750bae048879680a715b42b8805282c7) (q (ReplayFast.packedGroup 6 0x6c31e81c90b0214cc2be85b5140a1f1c4998d0d0c6618b45498a4e8f230c0c1fb8e35057e0c643ef87910b1526ce317853f0782132a3c8ca051f4629743e3474b91fe26cc28f868680df1e94393874b0e5e1dcc0378790937715fc2c286911cc526ae1818c16932f1ad44d7897a932728144e6837d05b525ee18182c4927312dc4ae486b90d60152371c03f147a295c50c86e314a924a64758935105224a470c893892bb246c52b885117ae25723c6ccef0f1924860f4901d14dd22e63148cac91031f544c989a7127e26ac3dd89b6902b1ebc40a8813020e2032436c32f1059205e5528a2d14e6205c54387bb12f91e5e3cb89b490d7289c72a8d170a4e2a8a431c86d1cb2219a417ccd919ee1a223cbca81101a25dc82389348f1b080c0b8868a8b3b18a433985a8877f28142c083be883b229c43243a397461072073c1d101ce162a0d4c59d07450466502858103520efc499837d023103e607c8fdf14911e2628f8c74885710ac3bec5e30b511d1649180431fcd1cd681390228cb735a434340f981f215b407c89c5124103ce6d580f289cb19fc79485a8835f1f8c08cc2330bca2fb207cc0f90ae229241818a3901f2161c0d781ab09ca046432d8d330c8629821eac3c11e7e1f8c1ea465f89521e5a11cc257047200a2295c8810e89139607c85b314920a74181863d16e219545d681af0372071c50581f1055106be7b08a48820317442d986930cbe06e400d863d020236844bd81af09ca06943148cad1bee33f40478d99040e32cc39a44e58d26174424484e5195a18a45728ad70d0d13966fb8cfd011e14846cc41af837206bc21783d4835f071c0dc8bad105d04063168631020103e652483031472198407c865902eb15dc1d8411990c606ba07cca490caa19842708303191224f407c81750606292433084e10caa03e414e84e50c7a14ac08c801f0042150c0794119949224f408c877b804e1c6a08cca4900360c0c33084e10caa03e449e829d0c7a00a46d581190ef503e614e80d101f20b0216fc6550692078416f452b94921394330865912b21cb4295893d19123e9c38d452b8a5627ea272c4e5060633e45248655068621aa3bdc65909c2265c1d88ccb20aa018413e88b90825139600d83031492198449e865913763d840dc8d2d01a206ac32a829d0c7a1df401084e5095618d429185490ef62f0c3c4477d8caa00a412b821903e20b7c67e85b10b92265c66588a720a903e607c82a903de0492272c77d09ca1e32505c257005208642d485af0bca08ca4ddc93d19121954270829d003618f43968f610372237c25480d101f226ec6c449db8c861904534417599f21d2414e863d02e922063178ee28ad3006c32985dd0a7239cc4c180d50ad2009c1c1896119fa22024ebc74d13ad260e29c85dd0ca6303c83a85ab200e2f22394ce79169233021fbc01b13b50e8e1fb868887431284329853913060a8415183a081cf1ca450580eb0746039c26482c2834716dc32985dd03463f020d2c6930ba2069434341a39f36068a34bc6930d2d2d4629f86530bba04640f888c49693084c0958a16968f1ec47fa808f046a2d0a17fc2131c3506a629981a905fd267e52b885112ba246c5eb899e968b024c0f44b2b96561dc465742eb85d640f2549ce8b052529761dd8a5c94a34174160496f92ee085c433443792de1192189c313182205f428942eb886e3ce41758bde949f40ec327805d0421289e5138954938301fc54b43879cce0842139c9c1070e09cc108441d85462a5c20e807e948b1dc46474a2b9be60152513c993122221245eb8a2a94433d7476f455f94ae157c4ae47dd8c661f7250fc5690c5a3682502c1c91f71275e06a853f047308e44c643d58a7e0f524e0c269052526be10384dc8f2f10bc1c641cd93fe07040e685c31f3e36741508797138126962dc86651c291dc64d289af149d14b63b8852c878f2e142a683c713ad1dd631982a30ee927fe0e38e008a5b14b452b49f59b721dc4551426f8b6e372c13785a8935f0e441ca8a24934b0e4c1ca8a1893371cbc10b874a8eeb3e94034842f0e351a0665a89fc8c9f3ee42da87e319ad0e8670b83a114091546047838688c3024c149441d853e1f0c11c8a1e87ab16cc32785a8874300944d2438785263e1215dc3dd1b260aea17ec49309b9006e34a8775003502365c28db9154500fe2d084b680371a5400d8061070e00fc4d789ff0af21c6c00d858100c21a0417e83d5038201ec2a883a1083a18b432982bf08c2024c04644618d2a20dc1b582871441107644a88cd067e0d044fa841d08c1154600d80610d2a16044ff871b07aa070451343d58d2a006c17e863d1a0a266c319862d0c620a2c46683d50aa2398a513c63d1cc50236048841d0119288634a8837012a26cc1b681730d191a062bc82fd13fe00fc38d8a210c5a36746828a45004e1a02510c53f004e233451085e308563f42510c873112a233467e8a268d031a0467e8a21106d291634a8d5a944f178c510c42b12c1287e318898d0f85284e4258a59154233b451649fb970a15345138db9072e2942046c3a101191cb6396879c935f161c00d49a5885e3e924cdcf6100360bf42bb89a4931b10946e5436984020da24b0c53f0b6124be5238a23151e406454a408d9f8e1db4046846090070e5c52c436786ce059a2a8c3a1083a) (ReplayFast.packedGroup 6 0x193427080d10d7e3eac56588cb0a46348c67c8e47018a06ac2a48a3f1a5e297a06ac0e11912038406e801b011a161431e805301c21a446d8857f19a60c146cf866309c2162435a8ba3058a0afc06a81ab03a2108c3ee838f0a9a13fc4d640e1811a0c140708651053a367c0e4810301ce0b8a070c0d1011a0c14029801b0b0a367c32681d11f4e180c12b81cd01c21c6a12bc08d0afe18f40dc81c70952150c3e1863483a3240426f41cd9a3202320e4cfef0119034604686910fae014a046c0d1011a0a7c07c830303a20af2068cbbf011b034478d80d11912034406e80f900a603440e6801b1746072418182c50356023413941c9839217041dc82c2839b034478d805301a20c0c4eb41198b7a1a4c2e88bad13162c4a068c053061a0342075c21908c9034618180d10036014c2e287471fbe03e44ff871b1f4e03aa079c05110a2186443340d1839a014c07c80f31f4e095c06280d101ca0464142c78f0f021cb469740f3839a195407c825701a20394079828503a306ac0e842859ec20732079c0f9127a0a74029801b0c7a07242e080f30a66210c3d2872f0f421d540ab87a681e703cc2ab4257860634b40e641d18dea2a3a0e6c053025a03e400d89b112e22a6c54a88651262055c3948a98825b03e400d80eb92e220144d88a7b025a39e4498403f807e291a037c693105e0bbc0d7405380a60a7c479806e80a701bc78d80530c7a26ec07541c19cfe17aa075c06f191203ac0e481ab01f2014c03783031b4218cc0e087150699070607581c9035603e4029801b03820ec4080852d04e5070607581c900de0c0c0d5805320220e3c07c801b033f153413940eb8606292c03740538c7a1a5c0378f1b00de3224075806f060603e400d8a4b01ba27fc0d580530b1226c44b88a4d025639e45478db9126d014e03783031b420a8431889ff01d6014c07c83bd13f60aec150863101ba1d341d1865f106503ae09f806e81cf07c47b0405380de0c0c31e8b0501d640444ee88b703a206e40e081c7057e014c4d983d50c5a335c3368b3700de0c0c4ee81d120223cfc073406f833e0c0c0378cf9039207340cf830300de33e40e480f9125d07362c285891b3e1ad410383bd05d601520cfc3031a4201ba08cc4c91ec104063b8908680df01bc18181011b3e04542c486b50afe015407283bd0b0a0bf2080c10100de034407280e1060603e400d81191fbe07046ce81cd0c6618b415082850f3e00a44fd8061151e2a5472583c704ae3fc442b819f0cda084439e84290e95095e06286e309c23fc442b819f0cda08443c6828313e2241208cc06f01ca04642c3830301f20ec427c857d00aa0ef4522411981f2040400d806f01ca031408c82570b0226c45098a95083a172c54c425781f227144fd4119803603e4080806f01ca04642c089b104e62a54513901912b9046600d80f9020201bc07280c506060ec427c89fb0392046412b82df057a1d9c31982a10cda1cf4189892107be2a6c4d884930f8e32d41f18caf18762f94658841d127213545db42df871e12ec52b8a550abe386c52c42578c5a0af208cc6e3102d04061818101023226946cf41af8d26174432d8ae4823301bc07c8101038203842dc8f9f04263f7c00d89b112e233044984101820215fc2c480550606367c2c2900d0d6a01bc07283bd022a1372080c06f035e040432a89c5053a034407280e101f218f43cf88df1ec1040603780e5060604040d7806f01f204642c08a8f152a36e40d580e106061dd415e411980de034407280e101f218f44fd81c90a6628141df893306fe40ec327862d023106be03780e501f2006c06880e1018a0c0c31e81af06320a7432a82df034a1e7c12b863519e60e247b089b11bee284c4b085c908390c6618c85870632018403780e501c203440d780f90036031418189b10f2e284c2d08db9083a17242e381ab003615441c38a650cda0af4316863104063a9c2d8438798e60e1a2e3c0e1003e1dea2d0c97910262a0c8238936878f200c516431980de038407280d1035e0c0c2c581018632040415e41af8b0228144c98933035d01be1818d2d00dd0d362c3834d141627d21a6ca9f15422a741a68e1a85d7403426e406f8f22006c1818e3500de305c12582eb0b12367c02a84e112f606ac1e389ad07b213fe51f84b5092e29ac42a891e84e709cc4da434d92de2a7a175c3030f2201bc60b824b01f238d400d89b1144e257416281ab04e60e5c4fa42738fbe24d2125c78509420bac62f406f8f22006c1818e3501f209cc2c2857d00de161c1a6888112ba168412584fe869b289454f8977101a2a043dd8a6c84e71e4400d83031c6a03e403789ab102a16246cf86b51c860ef402a849309c20d342e485c70e3226bc71a801b05820a843ee827300ba1f0a1a6c7cb069a319a40ac881102e257440a8a2712521f7c1cb8e4b12f2411c54147df953e25dc5eb88668f8f28244228157141901be3c8801b060638d407c87df00de0fdc3e3886b151d1f1e0e487c714ba29423c8c3031a5a1e423cfc7810f421dcc80c879e8f230c0c5148d9f139a162402a8791077a161480689968f1b26243c645c790be28e42e386191c96294a51cc619114e213242fca8d114e217a514c0f90f2227341818a8f058a06ac2a68a0b9b7228a24fdc3bd00aa0ec427c8493165527363c883031c6a))) (q (q (ReplayFast.packedGroup 6 0x19720cfc5c30a6616641148fb9038e3f240cf424b85ea092a0e7c1cf13c61a0469b89e68d0319dc2bf89e08cef151402a41cf8ada01520dec1cf037a00a2331c7ed1009079e3e081e7140508de04582368af7018c034846288cf2d345a984fd164d0ebe2de848b0af6197c1d7804508cd197e0cc800b03a5196e72c8b85071e06ac3d5464f97fe18c47e546458c4e0caa30ac5cb0c2916460d886448ae717bc2b985908c8b002c43e461f808a378464f848e855f0c7c15746058d761b6426b8b730e39180e0b8817303ad00f6008803c8bd7099c63345e98c0220fa2f2cb951bf61a1a260cb2d012e2e0a25fc4bf0982104a2ebc47b1b09174e4cd87a48b8f009403c902911c112f625e84f8838307043e545378b8614dc0de85568a9f18bc3e78668897b195431c854f097907461da81d0860f06ac7dc421f9316118a066c56d0a660ed4448821f039619a40668307113d06a60f2838b0bba365c336866f1cbe11dc0d445a188e2226a25ec3bb097a0ea448a455199a23b6a21bc43709250a9e1538550867703a443a84ca830f0cec0c3459d83623dba2b9c47f082a2fc20d4c1e50caa0e2c6cb85dd0aee16e465f8645035110962128ef687c7062c1f1456989460c1a2afc6811535154e15283430d9d03b607680288aa306dc76e4549900e119229ece590a9a392c46981b110d114ee3238d8a834f10840d3452d8c0e118a291c22500310d2e1a5898a809f017402744ff841a081c7ee44df801e00841e18ee4809f01dc07183b7009d0c1e1d2860b084a0c1a26acb8511a5017e03981c300be0ecc074804e8993261c41e44a98b6e1ee41e384398b6e0e94212845e80eb01d438b442b844e1b521ecc1390655020e2db808319ba0f62041c13d01050fde1ac80df0316136c2b983f6885319a4841441d8a3a3bb21fbc0df0c0a059422e8edb09950f8e06d8d6e87b3109c41342c185822bea12bc30904ad0f1e1e3882286830d0419f869b106e217431485d285bf16dc1148fe700ee0b7c031876910722d0c39b80dd084216b21c3c29503560e1a1eac07707850f1e1188838877f08c456543a1801629dc1d0891c87730c24030828b04b615dc4ef42c5884e3f2c3d4862f05890a4e40782a10526297a1c9c693072507861a481e11cda09a410843938b662e92149c00b05250e2e32a85dd03ca15dc073429385260e2c1d0880f11450e2e00582931f220e2c1c98ec1018e19743218a108727228471788a287171ed41c587e6870f1b3c69885528527002c1c38f9107260e8414943a3903a3e42149c2a1052601521d0cf911d82241c33042938aee0a4a1c3cf9105420e4c02a865d06ff15dc468434d89f6338a18dc57706290c66710891e862b1c9402a43138a3a10b439a430d8b0e0152182c9db0cb90c0e143857901290aee2a282ba82c7194c0b140ed803e03b217ec53f08550bbe336859c85d718bc21c42df8a7e2632166c4a320e50b260078952816f019c05b42c5978a1f6a161c30916c90b061f38af68353410c845866f03510afe63b8316857b08a4491819f0e8a004400a8c5f057a18c43af8bfe857b3f2c5dc843085770e4c02a415182a20f62150c56d05410a8e3f189c885431974321864114c10a7e16689f8853b125c6c542938cba190c32088bf0fea394c51a42858a1216a2139c5a90a121a3a12bc18b06e1035e31780d70995092e19e86551129078e3b487e10cd200a42618c3283a33f4c06b8ef8839b13cc46141c9831204fa0e3c229138d06e62138e971f92089c01484a90a2e2f8c05f8fb6833f248c0238fe6825322f42738896802f04a400b812482eb101c27c41638a7219dc29c863520ea1424845413f9f460372096c34b130103ee237846d0d1903e6655831a81cf14e416440e1845222e418a40dd8bca178c04a40d5951e2a6400d8e5881a31a5419f8ef2811b15ac5454083884e3cd428a862f0cf23a5a037caef0f15015e4ab8a4280a717442d98dc30b5218a4037403f979637da00dca47072e288a005c0530ca6002c14f87490c7a0c0c30f87b311e627fc67c8e47004e14ec5a888cb168d002e029857500360a7407c800b007e0c0c02981e50ca60aa449e863d1a5a03147b081b9050a250201fc0530942385c443401b807e3c6c00d403f807e014c005830301f2006c6ce8e350ada0a8415180c50ae227fc14280291f4e034200dc0530ae2006c01f808301f202340298273133e15dc1d8861900a900fe005830300a6128470b808d01ca1e1471a8c9d18be00fc49588f3160a1e2429e8a210dce3cfc02b887701f6144408f851d1032078c2f48a1e807f002c0728c5f071e006c07c83031c6a385c046803f049624b416081ab033d00fe00583030742014a005c0f900a6035400580c502ea00fa005ce570015035652d800b81f20c0c029801b001604b478d8569027e292c0d58273133e15dc515408380a603e42b681a301a1002e18180e51c6a002c49588f313fe0a8c4e0400b8606039471a801b00a6175c07c800b00ca018c0428c790e4e1d5404180d480170c0c1fb80e501ba023402a80f90036014c2eb80e1125a205c2498cb5001503860728b0e81bb38d4029801b0a7217747398983057e23140b18057099503561498b7481a315dc4fd408d8ada014e046830501aa391c67c81c703720a7c7fc857f00a618f46538d9f0d22) (ReplayFast.packedGroup 6 0x2e341578c4f08a211a46268033176a39c46718431188a311c1b984ad89660f9480142af88a201a42868179055e3f6c01280150a7e052c03f80dd0e19066e0cd8399095a0e0c66f809c895b00cc2568c4500820272256cc47189a04145e984d300662ed41f28e7509663e4a22bcf151a023c22226cfbd188d10ae0848c4c88130df458a8ce2879f0fa47df8c46813b02746254399812e2cea1bdc5711ead091623481cf881612320b0c45101322e32087c26901ff029461f404186fa0104202844c81eb3c244778b3c80b310240e74033848a016401980f508a22e3404b842a81eb0164019846901ea123a07ec9f711ad03d602c80ef95b21822058c09b187d00ce07e80ff167600cc021c097171900ce07e80ff167603d4021803301fa02c407740fd9892016412283e117a6102c1ff840f189a311c59d84d301fa025c7888b8d0df23fc467f843b1e9a027c1bd8bf3180e13ec0b68f1681fb025c5c680f582c213b2078c47b0129001e36c86bb079e001c07a405980b2301c08780af1895016662580fd048a01640308b3a80b303c426d818100b2049a122c2450732044c6034425814e312a1ccc42504890d965d58364848b00cc6268d9f076105f62768b3a806705f459d803302ff028c625417d8066312c08780de82b70834081c0a9187d03f65e980fd01bf029c60340af81462cea019c0af02b631140198c3916ae311c62780df022a38f40e784d70205037e6278c47189a0f947cb403382b631140be8c4906ee02bc25683e10816313406f8ff1171a00cc220839b0dda1b6404b8b3b080203fc6238d7317a505f60578469091a05f42058c4c82fb02bc234815b09c234fc68e84c482b7100c0578ad9075902be26d80af188e0b3472640af89b60b34626843b095a056c6228d3f07ca0dd480184bd189e121c290817f02f205f416e8bf317a602bc26980f50d7a1b1435186f30731056e22c8b8d02b6066e04c8c0682b7136c1228457189a311469f8cf102b603f46278bf317a613440cd8f0889db027c6034245848a136e0898425180d091662682cd048a311469f84bd07fe31341668245188a34fc25e848707c2131421d84ad188e0dd426d8bd3163e134c27f8c4f0c0a1bb4381839987320e8427644ff99e238b226dd0031a06313a25ec6d3188e0f940e784d3099e2f4c627817d0a0909161668c4d08b20eac1da84bd01fe1b4c5e98b8d189a19b462384d3040e08346148261187e091442944bd95b22cec25e8c4707da015225ec46b190110ae2078b3a884b04541e8c09f16750eb6304849281df002c077439d8cee0e721b3c4fb1cdd0bbe3428c428207040c5e942638c6e1a447d5423b8cb225640e8c581076106e644583c9152105a60b482130f7d05d609e8c1c819f0cbc1e840838106022a060c71f11c902ce1b382ef018236f42f080b30372019403c8639019e06f41d390291dee086419187ef1bbd033e2be80c11b7a178405981b900ca05d43b588431fa60e9c0148225019d05d67ee8263018217840328dbd016607440dc8079027a08ec29b83ad041a082c2bf81750d7d0bbe06085e100ca18ac1b381c51fba098c1778137084a107c47f442595221b7c28842ef8afa0d9c06085e100ca36f405986291c9207147e983a7005208940dc80cf829602443f784da818312f406080cf037306e42998e491f4606f4215802883730e9c21240c1897a16642e3807902d205b425e8fa30a66392431c8db10b3206e454b8ddf018218d433982ef19c2108440c44bd8b86061425e882509fe071403c816908c61b547ee8763083e3b5c42b8139142913fe08985c3097a3a541d3857b019e06f47ee83b512c615fc1d8858e897b15fc2c984ff0979164e0e28912897b15f47d7869b00f2170c352859303a2160421b84bd0d7f0ec45424593949215f47d7869b030a01e435286d51fba098c38381f70ada2a5441d859316aa025c5d045939e02025c2c946a580f215540de87f920a11a6e1d38535209d164e5cc855d1719163e1058b6289b72a4477b83ad09210fd61aa8353030209e46de89171fb90f4639d895b1b790d9e0e286d486c7088412e40758b8a1db403a8a14866f1cfc2c942e78aaa0ef2164c7cd018e246a157c50d1e510a1e236894c83ff07fc1438b3307d22cd2143c3eb07da30920ffcc1f165e0fd461041d9841a0a440ec83e119d207fc23b8fb1059107fe4a381d906120a440c583e119d20cdc26e82e706c605fc0058e270b1e1cc408f8f99019e037c0ff8da716be1e8c22e802702ce0abc6728daa83ff1d441de41d983160c24143829103b21b7c2368ce900c210340be88ae83b307641e8818b0612083459641d987a20c240ec820d1696389c16441d98d360f44184836703b208345aa855d03ee2cea0eccf470df61a940538b4f03ea07fc62581d918610d9e34284da85931b8c0c5830905160a1c23b884102fe05e40be836d024e0b24336836707f21dfa34dc3d10dc60c246b243d18d7e0f4402c89470b1f304442343d18d7e0164371818b06120534145811f01b6027c04b80a30d36308c5c4806302be01fc4208bef087611dc23d8c1f184e0de41e886f70d921bfc6f5841b062216342c78ebd18190f461e881f718111afe18486be8dc70c24034847310821afe0bf84da8d37027c0518bd08d033e8c18b42f58c721a546d341c7998a)) (q (ReplayFast.packedGroup 6 0xec60380010212001c623803b180e00040b78005004a02f46eb8517189a133c6278b3b0076002460340258076301c0038c47189a133c6278b3b004a28dc04b8b8d00c605fc1a483c8804b001c59d80430076301c6238c4d099e313c0038b3b000a057428b800999e205fa003c03b180e0414000cc470076301c5e980070002134c08d8c4c8003001c0008033176a2f4c05580051892311c1bc803b180e002478880410d7a1bfc3578419083616340128c4f09fa2fcc03d814d02ba2e34018809b00e21a7c61f823d031e085453f8c3c80f700ec6038033176a046c626845707d23114625820d1f0e02b2012cc47000a31241bc8bd3000200241e980410d7a1bfc20d8529083213ec36186e90d9200ec603817300f61c3c61e809d00fa1a1462180b117e6051c8228011004a20e2058c34f0b920cc43248560813b0534058809d17e502c601d8c0700ca057441580ad81622e3204ec03b180e05cc3878c3d00662ed40558c7f05dd01ee623800518920de45e9800100120f4c02086bd0dfe106c29484190d861ba40038033176a02ac6288e3b0ab6081c61480350d3e065403d8d8717e501f601d8cb3180d01ee0028c4900662ed40558379006a1a7c0c7803b180e05cc37f841b0b1a106427d807b188601f40c68033176a00d435986af0076301c0a6815d01962e340d6807080fb0d3c19983110316052203dc3211a3d01065e980331a922ed2004c03300f62ed2003cbd3188e00146248033176a001c004807b1e2100260038033176a2cec015800117a602ac0028c49188e0de41f080d907da31345908009189e1c742ff86bd031e1bfc20d858d1c76028404b8c3f171a094453f400995b22c42003c00916762f4c62384d709a6313c626817f000e1164021400980662ed459d802b00022f4c05580051892311c01d8c07188a38f40048c4f0146312c67884fb08321c04355805a800f102c5ab400180662ed45e980ab000a3124623803b180e2b6421d8001189601046228441171a018c0038e3d0012313c23683c9091e187c17d407b8df233fc6a4400780662ed4055803b180e0d7408d814d189a0f942698b3d000e1ac2020cbd30002312c21d803315b201ec61f804101422cea03dc6070926101c2028124800310ec0198bb5015600146248c4706f200ec603843f087a2e346228e0d014602a459d8c3f0236094412a8c4d187a30a42698001032617fa02cc56f09f1010620283ac8077027c59d820d01fd00de0778490800b00ec5c68037180e02740028161048900ee01d8451189600dc06f403b806e301c2128245000900de0028037171a00ec2348451039d00ee62580af0236001201bc00502360e62004c71d09ae1b1437e8c40800b00cc0cd8b8d00f600ec0208005188a114c1fd8408800b00140a68041070611c40048bf300662ed4056819b171a313401b84b3167a1ac435c86c70dde1bcc098812f09f60c442188d070876114462583ef073e13bc1d081a907bd00160cd8b8d00f600ec0028c4f00122fcc6268033176a01f42288453099a312c62283ef0966016427584ef09a219645e98663020a053c603405980662ed405687050e061acc35d8b3d1e2a053c05c404183362e3403d803b000a313c6268033176a311c267804100fa10ec2288453189631147d68f0d1ef101060028c4f189a311c267807b00662ed40048bf3015a053407a8c450082312c1e7805880f7066c5c68ad9167602bc0508c4b187e11a42288607091d00160cd8b8d000a1144625807b015d02e65e98105180d01ee002819b171a1144022c15b189500162398033176a00245f980ad03362e34626807b188a0014040807f029a005459e84310d6213ec59f400580662ed403d8c45006e00245f980ad03362e3411e8005002a00ec022870b167630a42c6809f180e222c1118c3d0326086c37086a101460dd42268c4a800b01ec622847300662ed40048bf3015a066c5c68c4d00fa053459e86b10d8e00148308434800b16340a68bf300662b640b282e51116088c61e80050cfa310a03dc5090012066c5c6806900663834023837d1e720ff42638165078a222c0b980dd19c100260cd8b8d00d2043c625816d189e11cc2868179012a00240a681b50292004401280bf00f62d743678267020500260878c4b189a066c5c6816d189e11cc2868e71188a0fbc0198bb5096600dc0bc8069012a02e45e980ab167a1ac435c86dd0db21bbc7898c4719c6387c21d839b001208740be9044843b1634188822f043a30f205cc19b171a05b462780b902ba301c0878424855f03742e7416d821e312c0cd8b8d02da05f60ae80de82db05b40cd8b8d021e312c0578c4d00662ed41ae8453188a133425983ef00c21f620b6c10f189631340cd8b8d029a1054057835d08a631141f78033176a00dc21d8d4b0256029c0548c07187e04141288d4d17a630f461484d10326146c24f8506821f066c5c68ad908d21144087814d06ba01f40408b3b002a028404f8433187e301c2dc82d11cd5043e25e850f03362e341578451021e31d40b6835d02f9043e25e8033193a066c5c6845108d231345da887f021e02047c38c45052612cc3f88fa9091d043e25e819b171a0abc627845108d23134034815d11ea301c1b9843307a200ec7ae8029021e1de21b9c033176a0dcc1be8383188a12b462344bd8336) (ReplayFast.packedGroup 6 0x92404c8b0c8337191c14e416182c222b2021c60d0bf6010a0cac89109f1064e25186e4811f023c049833f0bb629e202bc65d0cc2015c320819313b6160460d419380ae1984150831a80af002c32e86410c86064c45f90850cba190c3308057001619040d488be8327064c842866100ae06a40c9c6610cba190432186170c260ad427080c50a8e0e3c25984cd1469063e2e08ed282ff02bc6a9807c82fb2164539817984fa2c3405385f482c73dd4337816282ef05dc0bc81d682df23e4003816f1c0a18620b9c57d061905be8208a7b0b12192a0b6c74112ca090c616416984da019c3b2894e82c31fac50c828f12a900c642585cb0061057631c85b507ad056e1cb8f950a95054613e88a91e15053670e83871d2500ee062803a81c3038434985a319a505265ff8229055a0ca41a382ae828708a42dc8b6f0f51050604981a68263002c05740f381e602ba097cea3015d04a603c84371d2904866b58260821f00a43b48f66820b1d6c0b34103838a246207fc523011503c60b980f081ef0ffc4de40f587b60f740138b4481cf1ccc34e409d8cae039a02bc09d0476027402b800b0cb203f41d88e59101e1974760864109663e3a04ec80f054202741d08318813b03d404e80c500161974760837e81eb0274062800b1d8204a204ec4e1054203d40d5809d053e223418a40f58016071c057409da0920274270863b0526022c2668c77076613240f383a30609027604e829309c2353c266806f053e0e3c72c8314813b0bdc2708b190aa20274266838f02ca060407a832d054203dc4078a6281ef39644078355134503d62708b19094612942a884cd10ea2e8c01481dd146d0276179809c81e7358c03e40ef810e1bac2eb40ed84d217aa06fc3531aa609e40d58d9b04b501b6036899081b3004423e40cb8bbe3f0a05fc62b04e502f631484e48173084c65b40b185fe0c92057c0af0172225a057c8bd0162235c74084f5015e3ab400340b98162162446b40b18cba190c45e40af8afe233a056c1b111b902ae4458fd70bad01f605589710b1201f2055c80f12bd02760c5855102c901f603e89710cc202744b8807d8afe01f204ec0ab129101f64a4807d12e20274055c4e712bd027603e866112e1020e47885f1071e0314642407d929225ac03e869105f2001c756895e80fb15d42bf896b0b1225244b6800b1106239c725838f072a001c27a8449099901ee414886d106101de26284cd0c66128c1df889e80eb3b44498407180fa20a2036c0110db5009629a855680231a4c0088083004a16f470a801100ee109c03a85f90cbe0ebc01b806d00e101de01285bd1c2a00442be803700ee01ec5ae86710c4e342a03dc0110afa00942de8e15006e161c36b80718b7a01c4090845e80ef16f470a800d00ed01c62de848b02421ab423240258afa01c401280758b7a109c2958a170b5a05042ea40258b7a01c40128bb10c4e054a012c0751492009203ac809068631dc2ec8efe804b16f403a802508c6117c023838f0af600442c285870ae201c440480550eae40e41e1803d004e129c1518517104e10747348d4b112613e41d8861100f6218c0ff85670d0a0d445ec407d8b2224d203dc9b71cb226d2012c5850b0e01d403885bd002218342fd8083101206340128e170942010c4c58517068a050c6eb827703f6076c0fc807b023e130c2a4407b859a254203bccdd0a2101d62de80711c2a003428686451b6500964fe80f3004a299c7568a8e80e301c421385bd00ea207c20f8067002219c431387b1064e3b0c115898b0d0a2c4a03ac50d0ce218f400640718b7a19c431289e50c42189c03380710192262a038c625104e00442de84d8802316f4038801113d21a4c7148f6b01ee0a3403a825b04421c3c4c5861080eb00442de86930ce238a47b580f713d201c403a822104a6087a03ac28d0c4e03dc2de83250e6218442448736802301c42de850d083e01d4008867080eb189c7618075064d00461468011084601a42de88ab04c23cdc03b8225005100460388423083e14340118011055a216c76180758eb20caa038c0711b1a1c242888625094e01d403b80ec80eb27a42de84630a5a0d8c4c54071858a002c0064059844201d2022c1c5033d010e4e586930b7a18441a58e6c808301341e084f116f100ee03c81690da900de013801503a500ce039825c8063015c54c402b9e022d52004c5b90ef9001e0158795001229040058007116100ae2ba8794804b16145238025001622c2012cb770afa28fa004c57f147d001e7658e4b1a6e291c31b81b1109a1514348858913a2334c0a840059d961352001c695165100060038b3b0002000c05183ff1895000e0028031189600040128003070a0f740048c45000e2cec01983f3189a12442658058800b00cc5da8007167600ac02d8005189200dc0048c4506ee00cc5da8007167600ac35486a3073900de0188c4b000210ec61c4031800e02ba012c00716760004235817e8013001c59d8001079a05fa003c045000210042358036800300ec6038001020a00ec6038001188e2cec00383ed0855001e0198bb50056001c0028c491af2311a003c03b180e00040b78c470066001c0048c4d099e313c0c68025189633c464e8d9f0e5a0c5c01d8c0702de001405e8dd70a2d0096000803b180e041405740098076301c0848000800f)))) (q (q (ReplayFast.packedGroup 6 0x15dc05e8a9480eb028c07c8191012e2aec03a8ab307ca280455a407595562aec01786390c7619bc1de845904c201d204bc191012e11ac61a80f903220584050815282c300bc0508ae8812f03e401786390c76025c0b0414783f22ac201cc0390816064401cc0390aee051a0acc3e100b5051e0a3802f0c7218ec07c8159157605865748afb07ce2bdc1de845901362b1a0acc0f9005e18e431d8097155e2ad41f28ab3077a116404d8aa6812f03e431c863b07e60fb457a83bd08b2025c5624153805e2abc1f98ae0828f00e4310866b0aca1a2203ac0f90c7601d47be40398c4219ac01c868a810b2bf45808af916060dd46d640398c461884335866f0072019c03480850b5e241201cc039028e02840528aa8828f00bc557809f159d00e631b86390b16102c1ff83e10146051c016802f0cd60f244df843b02a62b845718aaf15d23a245648159012e2b02016c02d156600e455541538146054c0508aaa82b3058469d4153879226fc31b86390b16102c335809b02b205840a980a1157505861e480790c1e339a0a9c63b017a18dc31c8a8f0c7618dc31e815282b30284553415390ca06c407e41478c7218dc201858a814708140178adf01422ac2017c0a302a6051c3068a00805b00bc0168ad48147028c1058af08147083410580a282a7051c30686011f31040605e8100828f19bc0a38153040224620a9c20b028e019c337862300d216bc3138c5900c6003c00f86390c6e18f40e98add15862b4c2bb85d3048634dc395414992b22a3a0a3c0610416051c0a4818104f2188433586370c7602f434e832d06ae26c20a4c62111f5051e558809f15a1028e0518ab0824b2ab455a855d157d041e075905081f3192c48140f198020ed40e581bb0906270a02ac007017a2a6400588d30a8a162402a83951001038603380691b9503561558ccc81a308a42dc80d504be070c068864f00d20522068c2290b72035412f81c300ca034206ac06300e60524068c139026a0aba05ec057123902ae2c38db4812705d4070408183ce23fa03ac4e9000d01060159032807f00fc3268653152a01d402080930156020454c8a67151e160444c89fc8103001c055808100ea010404981310c9a194c54a863f017a3aec53840bd8c9a194c54a8525052e18fc75b8107092e216470e865b0fed02ae020864d0c4202ac67a8a588157193454d80750082024c3268a990afa2a3c72d858713f902063268655126101063268041000e299c511808117f62a3a040c64d1446299c00385810f2627f203ac0750c9a19d40208007144612d41cb8391151e16044fe40758c9a19d40988653152a195404080ab017a01d433a8d95124902f62928529153d02ae32680810b0227f43268653152a18fc05e8a670d6e2a62040c64d010202ac05ec57d153502ae040864d0cea04c43298a950caa02ac49d8a730f922a82055c0070c9a19d4020858700aa05645474081800e17b432686750262194c54a86550c7e02044928eb714da02ac73d87f68157193405982f502fa269a040c64d0cea04c43298a950caa02ac547864d0102219417a81a71361020632686550ca62a540988675015624c454780b3010102ae2928074812718a43158e970cfe2f8a040ce7b10090106003864d007e01045478653152a392c326803f00822a3c00580fd0caa24c414b8653152a18fc2578dba808319340e8403f8caa2472015c2e9039e00dc19c8cc7007e1a540c583170056002c31681531a120c244d481ad0c1e375c7b480f90126147411a8b5b002639f4106812509f2160406a403f8672062c3fd802b0d2a00fc31681531a122f2c0a380230c1e08d201fc339198e1a545848689133a03c201bc64d121233ac2ba8037061616142bf8589201a2e5402a90170236274a01bc7cb19d6075c1af8b211b8237d42ba802b0b0a070423c8037023633aa01bc64d0afe162402a8ceb0c6e1a5400584dd0dce3cf402089d4805700ac32986950bba1a241af83391ce641ec29c80d101562332015c309039200ac2c28ceb0b12405c806811b00aa1ad44e9402b839e0624015879d01b900ae0e48207001600ac01b81ab04023da40bf4037964a01840e783b910ca062c0408b25031200dc18983031ed202f201bc18b01022c940c48037007e37d405ec215042100fe34a81da806f1a5419c8cc710e606b405e868c80572c940e48207007e073c030818b152a062434a85b9010200dc1b5868d0af207dc4208477037e00aa07dc9770362222201bc18b0b7202040e78b250392081c01f8a95067e0ce46fa8c79006e0f7c2cf886502da31a412081f10aba000201bcb2500c2073c34a800b006e08444ea8c0f1ea100de01b8df70b6218bc2a0819d039a110c0b0403f8b0e01840c581890d2a26fc247846d201a21fc4a580fb08de0c4c34383611f6a0ce431485b90b6231cc01f8210840f1a542c585d10b661b4410380fb091907260e7857d0d0215fc2c08a950392124c2af8f0b17da329463983df0002157464a4215981e05b63a0816d047e2e4a103c5b3175a401419c8df50681073e15081ce83ff08141b441e78d1611ec34441db8d121a3453c80bd85fa02f20e7c057039d03ae6d580ea83b31a5441b8688839f0e8450341c791d2233a0dac1d904ad06b618481ad0ff62f320d6c30910823da20d3c8a704fa17247858213033f) (q (ReplayFast.packedGroup 6 0xbba08ac127001608ac0ec80f5932a0a3206bc4c50996045408b8210802715c463981f703e20b3c12d801280f70a6414b81cc80270bcc2c380f903f215c4160800b18e6004c15f827301ea3172009c57d05e60694167858701f20b242b88c7303aa0b04349807b109e0bd400982f701ae21ec29281cb0c92345c2b08e59049217241c7868705d63f1217bc0f90ae20b04292863f10f606fc1e5856285eb07e40f881f703f615c434989d485e715c46398693195a18a42a0892080f715f416485710582075443d81cb0c9201ea167c57d0592002c2d981a5015e265416742f1834e0732167c5bf03aa15c416081d90396192403d8299059e0cb44d442cf8ae20b040e5864903aa0b3a03dc1d90532072c03d82ce85df088c11581bb17ae08ba176c24503620922136c79904d90ab615683d884db161c136828d8afa0b22136c0f904da0a340d28ec7058214942a38395000d0a3672d800684db0a3413680670b7e1a4c1a386d7007e2172174ce5903490b966dc82c085b3274c07c413b8276010a168c56d05910b362b682c0839f073c7c142c9839e2a3a07dc1cf01f505f60e7817c825f073c0974071839e01c203dc1cf00f50b160e782c88183073c06042c1839e2a5215fc1cf11c50abe0e789fa8557073c297401b839e006a153c1cf0abd0a8e0e78b7a8543073c2dd429f839e1dca14ec1cf0e710a4e0e78742850f073c3ce427b839e299a139c1cf118109c60e7893e84d3073c4d84261839e26e212ac1cf1431094e0e789108493073c4244245839e22b2121c1cf143909060e78a2c847f073c511423b839e201211ac1cf0f5d08be0e7888e8457073c4444223839e21f210fc1cf117508760e788f68437073c48d4219839e214210ac1cf10dd083e0e788648417073c4184207839e1cba0f1c1cf153507760e7893083b7073c4aa41d9839e20b20e8c1cf12f907360e788ea8397073c41441c9839e24ea0e3c1cf0fa9070e0e787d0837f073c42c41bb839e20820d6c1cf0fed069e0e7829713322a3a0d2c1cf153100962e083a70049068647a8042833b12840214197854a015a069cfdd0b8a1b5411281751d2a034c0944175874a05d2090c5c508c60f5422f40db81b6285202cc135027201e42e28e41024201620c8c5110085062627180f882ff007c2c5402b80560dba0bdcecf1aa505d61db81e282e3324464584fd17ed05be5ac841301f103ae2ba86b48077354c6b181ab0075005e00b80ea82db005c2144169802e346a0b0c017089d056600b82ec82a7005c4524149802e1a5a0a3c017034904ce00b8218824f005c5194125802e2c8a088c0170f79041e00b8bd481fb005c7d540f7802e21e2078c0171e79039600b8f4a81c7005c5fa40b5802e02d2070c0171671035e00b81a081a7005c30340c9802e36aa03bc01707ad018600b867080af005c31a401f8b1201dc82480c501ca13cc02b801f12d2018203bd04901ca031400f812e80c30e840e340579d56002c6a283ab09e6412426282cd0c5618cc576807700ae018440389670cda03242bb80f7120a12fc243873680ef35141d584f3098a18bc070807680db005c152808b00f219543788106803f0eac51d806d0756007c772806105ee13cc824819701c625fc26281dd054e28dc58f88071f8a27bc21086cd02d216aa036c3ab003e3b9403082f709e628ec4ec904901c6034c4bf84c5059a259c3c381dd0c5e201c79d88ab0421015e0368a30803f015c2bb85b70b8216240058a9501e2007c07e8a990b8216f40ab80d681fb26d44db8995111d007e2db85c50b82162400582f1062e0afc00f8067001e3d4c2e981d3185503c62e2858910c9035e550899511a9033600980150a8502f61da872301ae03c421c860b04120372046c08d060102a62e881108147137407c40a19aea084c71f825a812f005c67a4085890203e203ac39501f1016e2da80cc8087010c02d89271c4229ea02dc05714f6010e0b7857f14e900e600b8cd2806300fc439402f9a2e05ca011c541004608c415580d51f921d7a00bc01700c23dfc01780170c6e18ec20884f8805f005c1078af2805b11bc3b0401780723dfc018802d0086005c017866b0cde3eec308404380b600b601680f90c7218ec1de813300e900b6016819115f500b631d86390cde137c07c83eb02662bfc00b85fb160200b423686210c4e19ac31b863b017a076402186890e6e401c2b88adb0aba2a52016c0170c4219ac4ba802c80eb2bac160405b86f6005a01cc587002d00b60168017005e19ac33786110b0e03e47dd803903222df201cc0170b0e00b4018c6370c7613e455d402d9f02005a00ec0bd14b1005e00e8017005a02a455c402d802e00bc573401d802e00bc5738aae802f01d420586210cd6005c237846d0d0d005e04b8161012e01d41f080a3002e0074201802d006200bc36c80a115c609ec57040318d4e056200ec3ff00e9005e03a83ff0ab2025c03a83e10072028c01786390c4618dc31d866f0c7a100c01681250e5a052407e805b0d4e1b6400b821105ee0e8443d886504c2096c787826d050e16a40188084802f09c40fc8017024e05c404a401782f6007416c80231822005a092c5c908fe18dc31d85ef1095025e03a80390c6e18ec55d83ff156a025c34280bd157a133c533409780ea0ffc04b81470249025e03a86370c76) (ReplayFast.packedGroup 6 0x34400580af003a006408a8043046a068407a8069156e043a00cc2c90a4e09ec24d8ed103b9005e6638019042608841128017049e094402480a1016e0162069cdf1110a095205bc0d1001602bc00e82c902be04540938104814300641098221044a005c127825100920074068800b015e18b4193817302290166077868e8093331c00e82c901a2034c01f80490fd21a3a024c1b90bc205ac09c86df01b5005e00c80a10442331c068858d002e06e402c8810802f3f7403c85c5044a331c2f080490646208c05b8017007e05d43e240598b8a08941108cc70022079c09a8059107604a43478175007d079e193862d0d1e061441a40a18032084c068800b015e00741648173022a0c9c31980a082e70b24109815f8a4e173420b82531bda090a077c01d05920344293881b003100ce00e82c91d72034200cccc7003a0b2406882ad06520c940958135022a18b400c8e41037a19b479b803304ba06ac165815f01de1a3c4a182e481df004428c867903ce09dc04a80ef02e5079e0f681ef17b906f6345808183ce07f200cc3250c5a0ca409a8cc7003219b40404019864a18b4194813500320ab466381bd03e609940f581f511fe07a436a825f0bce01cc165815f17ba1a3a0dec011064a18c43168329022a04d4663801d0592034414188ff037a1a3c4a1847510e20b0454882490c2a09020dec12b0022146436f84730bae2a440b9c2c10492349412140d181a2069209ec577055d02865b38160803b166409e801d014205cc15288b5101612c410981bd12860b020dec5c91aea0692081c493020505ce2be813d0b32002c0d280af016615b416085290492094c58b824282070a9c07fc21f193502862e18102803b16640d280b30a32007476c80a1053d00760b980ff003a0b32050cde7000d00762be85190b32069405084171c8a379c00e40a18b3206942be80b30482172c05040ff8b86166436b83bb075219f407f87e482e716640d2825b082e02cc2be817300d606f41538446837b15ac12482c082e7096c2cc80b302e615f412c81bc84b702cc2cc81a50afa090405085cb059909662e181c50eed06f62218581092504f608a8c71037a049c09e867d198e0ca41108094837b045411a81a1008601a43178389037909263a782458b96078a050c0b30afa170c120856d038a028416041bd8b86043c0de88750aad08d608a816884672e140d2422d8122021c2d0408591aa0214122417388e605ca10fcca309fa2ff210dc44505d908660ce84c6840f11a483141f988da07f20edc5e3028e049c7da41d58aee0b0207cc48501f107061f580f8835f0fc407c4199879603e20c9c4fb095505ce27d8434829713ec0a540438a26010a0b4c5150085058628b804282b3107c0214149884e010a0a3c42d008504de09b8042828310bc021413d8a3e010a093c51d008504662868042822f142c0214115827a010a07ac4a700850166032805881a7007c069405b9f46016a078c53f0ad10396008890481b3004446c40bf8022070205cc5b7028100b6207802c813b0ea40c9409780223392049c62f017d000e2ee86530005023e0f285770139014e09781cf015d00be84282c0802706c445385c901723dda008c585001b025c006857d0592002c2b882c10022091443d8248802315f41648571005e0b02006c57105821a4c2be80390f320b24006802f04a900360058693007200342be82c90ae20b0480c824503b614940cd8242801b00343498583007e00442df857d04da024c1648689034a17242fe8efa802300343498583012e15c4160800b002215f416480132032087c10d88db0431004e06c82448023415c006c00b015e15f4093808f0026003400885850592014c01780d98492236c12940538ae21614160400d8b0a15f42b8858701f20b04164805301ca0034342808f00260d141a381270d26345c11f85bd131618444c7889280a7023c093800b00a500362be800d071e0b240a482e8801b1a4c0068687007e242c06c400d8016023c00985d1001a17242e885fb0bee0694021857d08be0b2419a823e81cb023c009890d0b0a03662be812701af002c0d282c9170a02bc16481b1041d023e0b4858701f2049c2be85710d2639b41a180970b0a0b041648d17011d02ae3178284815330543338c20811f002c12481db17020912029c2c9040e0a7446d829280a3002c07883c2802716140098051034a2eb4093805301b2023c31480a91ba6161c28f889316ae0e4a047c0d9195a023c733823301560e4a047c5b30ba216a42168cad01b22eb42be8199011e2b946cc80bf007e147c44985870dce035a047ccad045a16cc2e885a901b2023c341850901c9023e0ac829a80a7049c02881a50ba216cc3498053028e18a465685a9011e03d401390011e5210c43088d99012237a207ac23319fa273c6cc408f8da2023c4c2900080a701440d28bad0ba216cc02982910da2023c244811906820b0a029c051034a17442d9869300a618441448b31035d014e0938051034a014c349816080a3002c2be82c900a215c4160858701f2345c04b824480a305cc09380f500a215f4164857105821eb468b824880a301442be82c917020bc2028c127022a15f416482190b0e213c07c805104b208d208ac127022a15f41648117053207544cc81ca83ab045c2be8127034e083a08bc00b024e))) (q (q (ReplayFast.packedGroup 6 0x3ddc1098cc10716077200dc2c10036392c0ce85948013002c05780171ac603140248287008614cc004802500e600a2012c045002214cc00b800b015e358c0248269050e08fc02185b9039e022c013819d1cca383c0124049802e002c0578299008a010c02482c100a609ec323849b1b7631c416440538086011400b8269001602bc6a981ab00920b042dc801114fa037c0ee832d0caa014c34785c9011a160416485250036392c1c7827b121e14ea046c2a70bdd014e0218045002e002c0578d63018a012416085b90cf202ac0298bed059223b400d40538a32105423985011ba20d9c48780068093005c13485b90bba410c7bb834d0426365c66081e503b901160a98043802e04c4107804902ba04c400b8311041e09a402182c9036221ec6c182c103520772021c20f04fa00442c08042804b00940ee402b824e064200bc0170476007403e40178056005c00881e304d2083c13e804183060d6a015c04100f9005e022807d0056002c05781a50022005c02988b504260cdc84282450581014e005812e805f2ea410e4017805e069400881e304f6005c11f801100a6022c24d8ccf029e08ea045c0c5033a086426584f3071e0a9c22581550475014e134828106b500be00b800b034a004402988b50426022c0608e1b005d022e45a8213118e04ac00b800b015e08fc15a80070c3612e42cb8441159a08ea029c0170016014a022c08b008a01f2045c07d0b7200640058553015e0b2476581ab057a073c5d481dc8013051c0044073830a206409f8ce0805305940b5813b026e04fc0398bed0ef205040144027833a14cc7328027028202744f6808c803b007400b808a811303fc0b881af08cd01e665f8a0108bd01de07f8467038232645fc84fd1925017e0d880ae80932e041644033825a0b7200ec01d0b6a0062012c6550f0e015a00dc01b1c95007600c800b002e022c00e800f004a04540198fff00be00fc0248127103101263368b0b0469009600b8089011616cc00e804900ee0094049818100f1024e074866d001e3ffc0b5812b026a011c69284cb01ba1464826402580920b2400b8089011616cc03b866d003a01e40c08fff0256349428c80af000e359c012407984d22c340f1401d803a316400b808b003216cc049853900b2058c329823100ae19a409e401d8112002c00b808b003216cc336809300b2012416486330c5a41ec2ee85191ce61a243b4831d063e15dc845801d082a140403c82a08127002c16082c901260122044c059008102160c9805680f325cc46a822f010a330a03bc17d134101b66d782c080cf005c2db808a804b009402cc0fd0cda0062012c1b11b06056c1294019802e022c00c811501aa018400e8025028e017c034807900b1017e78c8e82804b045411a81610cfa2f1a00ec0f50282058200cc0170022022c00c8415003a18c403b806d0b51007603b80170116006420a805f003a0c9c01282c1001602da00ec067002e022c00e803f0462371c15080110256140c28c868f00db17240f1820f114e09a2033c019082a005c02f82c10016022c16d80a08033006400b801d0542022c283812b06520cac31885ab004b19ec0304019802e0074150803f0116004428085191612141c095806d00ce14fc17e85a90b9200642c080250aaa08143888102804b00942ab82a7071e17bc22282408033005c109801d0542017c00c808880cf007400b82a10a021464283812b00da3c64033808b017a18c43b485a90bc601e205ec00b003a005c15085010a32141c095806d00be0b04045832700c219ec05bcbed0143028416440b5839223541558d828143083c049c87b015d0226160801100160b240578daf039601c40e48cb7043901e640c8ffe80db007401f8b090032017c6398017011608c478c8067002216942d3868f068e0c74099808920c601b47fe80788113108404a4079a0c6081c11680d900da351c43a8211021a05ba036ccfb016a293202fc01d007e005c0458f752086105402f82a10a02146403688fd063a04ca036c017003a017c150800b011600442b69043082a316c7ba806d019601e43b48737078d01e606585010a0e146409588fd0eca3ffa036c2c9082a15dc15381010436153202fc017011600442b69043003a052409e4059878e00a433e81a0803b006400b808b0022002c1ac801d1eea15b405782c9042601240d8824700b209f46c181c880b3236c10e4049802e083a00ec017041e04c400b808b06b2004400e82c903c609a413e8581017a010e15385f480673b6408a819d02c2035419d81410fc9006600b8011116a31dc00c808b0462231c09c8655054a05b408a84b10686037440581f9195612a42d48093128a3f5200cc0170116006440580330caa0d0c15280e1118e04e408a819301923ee40f88d768067005c1a180190016022c47e80af041e0b2400ec87b058100664638115025614646f88006802f034400b8655054a231c0958115116a084c00c80330b92202c28c80d3044a31dc00e8015019219a43e2401d802e31dc1a188b5044a208c00b88c7003222d410980330b92202c08a801d00220344095851901a60d0c044805f0b15006600b88b5044a088410988c702720a9432a8c77068603442c685c500f201b407b8048802f005c0218347068a0074068800b015e006408a8127093a059c14388188087) (ReplayFast.packedGroup 6 0x1ae0bb800280cf424c001406584c6000a030c0bf0005017e301800280b700344c44059801a339a02ac00d1139014e0068202809f3acc00140499c66000a022c7cb0005010e0eb80028083319c001403f8d22000a01dc651000500de3268002806b00340c6403189ea000a017c00d08c100ae18780028047000c2c480190056000c3268691003215d42f284f5014600bc0118c18805f027c5a7402b8236083460c80a518d9008e001811b169e19942bf83bd023a1174030401d8d6a000a00dc0030d6a066405440199b3e000a006c0030616000c2bf8575004604c400c803100fa0034675869900561c843ff87fd10f600746dc824b1b4a0a2c00d81ab02362752015c019000e0a3c098402983b61242011c02300061a646d28111006d008e0018019006201f400680230afe00640038131051e1ff2011c131003201544ca801d8006006400385750b12218403a8e4a802b000c71984b51d0e1254015400d8316000c34c83710516000c34c8371041a000c2bf884f004a0074249800d00320ef40118015013e304a00ac1af0029008e5968099160d005658e8b4e801b000c03f8e0d002a15d4249800c803b000c2c480030d3203f401185790afe15d41b883e30032193400e86b500a20834051402380061a640da836d06e2099c0888f27046e03f41f18651030e08040fb820d055209ac014802f0296059c011845d08aa0222017c08702b2064407a8a0e8053000c34c8371030e0db4133840d00ca0252012c5890005008e001816708b60d94249401f8afe000a00ec5e90005006680b8002802733a45ca80a2801b0f6c05140098406020413f81fc800b15d4001c0050006004c1438009003e3e742a78f65038a0652001c0030012003410781e3000a004c1da8019035614c47dc82c102ae069200cc27d000a004c1268cc300d611fc0c740058022004c004801f0b1609ec00c8009000a068c06b4005800a000e0018268800b00242e2800b015e006400880050b1a410c2ee8149011e126c03e81e300520772002c0090b8a0044009801f0eba0b2400580af003206940028527035601f46b181e3018a151c1c7804f099601e42b986690c5e17240ef4019859200640d2827b1192002c0578019034a0b24293801d1da200440f1802503b90076009800b121e02ba00cc00900220074009801f0b8a1d7401c80591e0a03c416f82290046050c00c889f0842132c4558453018623fc12e401d8592002402c80030016004413481e3015e083c056823a803318cc5a189f2800700642b682c90016000c02f80090222083a001c2c90466002408880190006068a00dc28b044e06dc6db401980220064184801300121a54439801f0fe6025a00cc3090032002c009800907ee006c03789691122031408981ab03fe0cf4057807b056d006e004817f0025006600d80190025006e00e85b500350076009902f0012004c02d858a803716cc2c54019803e0022009c1310032004c1848030803301f414c82b5039e0064009803f0d2a06d412b8fcd0f6d004e00881e3003600bc10581310026071c003801d1d3e3abc749838f060e0b22017c1310562004c00d82a3003a358c1388553005d006e00d80130475006e00e8131000e004c15880c71d3e0e3c15c81ab1f720b24056820f029a006a00ec00b015e069400e8527059214a4166401d800e007430e8497056a004c06381ac804f01d427b401d8026007406381ad1da20b1401281c303360b042bb856d03120b2403a84b4804b0d0c15281a5210a02c4160401d802612dc331826905020102009c00900b20064009800b007e00741158271004a0fd41968027143618cc14a82b3035206ac092402781660b241608db90356020a012c17903b100760988d5300760064134820f1ac603140d581b1161a0b240c0816502d604ac6b08e070426069401282da803300440f140178292118a009c01d0026005c0088009003209840e480270592033c15880b4804f07241308009016605ec10a4019800e005c00480130032009c01d820a804f005c00c821d034e00640098017004e06942c0803503563ee41c78a2f1a1e268201ac0171aa6004a013c04304163fec160899505a1006600b801300f6006424c8035004e01145eb8e31058215b416485271da206fa022c1cb042e32dc11e8ffb059a01c201ac499002e069401480350426010c0e5827d033d010e01d8008806b00246a981ab0daa072c0a88070805300240d285b7065e360c6608ba91bde00d410987131eea01b200cc017002600640ee832f185e360c6608ba906a60d5477786cb1bb10066009801700320b0416880170026149c013859d039636040df4027802e002406781dc803300247fd8529033606fc2e280b30c2a0b22009c017002209c40e881cd00320ac401381d9002606946c180fb0ada055c160401383b200242db802900260b42014c1d9058221ec164858101f217d2013c5f300110066004827904fa07643e98fdc802f009c00b800b0455005e013801900ce005a013c00b045e088c1978c2f0256330410980270012178472081811d19009e1178223002223541978def037500962298fb88037073c07940098022078c11f8009034a004400d8e591e4a075415d401b859215b416085cb0b020232004c049001602bc0228269002e010c2dc8d63018a0024164801b0bba)) (q (ReplayFast.packedGroup 5 0x2401d800104220b5c07180470212004a003c03f001200ec00289eb000e000c007803d0ea6003407b88770c660b540de81608017006c0024001807e002401d800513d60004006806d012900160068001001204b400480010006003c01e8753077a003401f80110076010417082dd054a07ec58d8efd000a047c025803904710016001800f077a16dc0218001007e0044004803b00be33a424e8081002d0006007801508da11ec0018009009e0d0c02483bd000202e4305812080030024002800f00320054236802300060fe402783430122001c01e8753077a00fc008803b0b36007416980bb0002029c005811b006a00e4013802f0421007600a81270006003c01e80090076038c06480cd01090056004804f068601240038003001e1d4c02280671eb205a4022846f0046013c04882750092006403b810b023607ec00080a7001700241638bcf18161b045f440078006003c1c7801909c2002c00a8006801701ac001800f007a00fc004800b003a359c0a2401d8016000c00783bd007a00743a9803f01fa00e401081910c5e001413780608043000c00783bd001600f400e8149000a0182005c003001e0ef401e801d022e002a00ec06b029601947a4400b8232002c0028009001e000c1c0803b0c62038c02383bd0ea600442a185b71c21004e2608013013e2d02009c09f01362c1a005c00f0232000c1de803d0ea6003401f80090076002c0cb80571e820a5401c8f3104de001400981e110320394083811f018a002c0078003071e006427082b50a7a12ec45940138012006408581fb0065003e0188018801b000c00c800f0042007c01883c280070044001806300d2021c091849108861dba001c003000a002400e80a3001a004409680130051007600680190216002401d805d03f604b43cd8b1f05c601241c68054801b006400480411f76001400680a302160072006c043007e0044004803b1ada08240fc800d01c900a62378044804f002c05182e70aaa01343a98a1503a500760fd8f028037042c00c4009803e00640188025001200642708007004e297a004c025000a0074014819900321384004801b006e00b404f8b4a805b00440d9802d008900de0128029000a006427080090036029c0114009803200c40128005003a004408d800909260b62004c0190062046c0048025000a007401481991696017c032805900b612743c1400980be0094002801d007e00dc0088053001233a409380a30ea60144490800f009a039c1084029804a0014530801900622a240148075000d00a600c84e11a1e001a006c011092600fc2db802880130034004400381d6000a036c0ed0005) (ReplayFast.packedGroup 0 0x56009400f80070016000c00c8005001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25947 : (runProg 6 (evenMask 217) (s25947,get4 s25947 0) p25947).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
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
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h8 h28 h30 h46 h48 h54 h58 h61 h64 h76 h84 h94 h107 h110 h112 h116 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s25947 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5038 u48 48) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5694,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1851,Z7371,Z1851,Z1851⟩,Z2914⟩,⟨⟨(R Z297 u72 72),Z5330,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u8 Z1202 8),Z5826,(R u8 Z1202 8),(R u8 Z1202 8)⟩,⟨Z2042,Z7719,Z2042,Z2042⟩,(R u127 Z3255 127)⟩,⟨⟨(R u76 Z575 76),(R (R Z5447 u48 48) u112 112),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1433,Z6698,Z1433,Z1433⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3665⟩,⟨⟨Z758,Z5588,Z758,Z758⟩,⟨(R u65 Z1695 65),Z6934,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u116 (R u84 Z2708 84) 116),Z4584⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5206,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1051,(R (R Z5732 u48 48) u112 112),Z1051,Z1051⟩,⟨Z1900,Z7470,Z1900,Z1900⟩,(R u121 Z2949 121)⟩,⟨⟨(R u8 (R u7 Z340 7) 8),Z5363,(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨(R u121 Z1270 121),Z5860,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2115 121),(R Z7759 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3321⟩,⟨⟨(R u76 Z594 76),(R Z5476 u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1487,Z6757,Z1487,Z1487⟩,(R (R Z2449 u107 107) u112 112),(R (R Z4096 u48 48) u112 112)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5618 u48 48) u107 107) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1739,(R Z7000 u28 28),Z1739,Z1739⟩,Z2757,Z4704⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5254,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1079,(R (R Z5769 u48 48) u112 112),Z1079,Z1079⟩,⟨Z1931,Z7582,Z1931,Z1931⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z431 65),(R Z5388 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1338,Z6058,Z1338,Z1338⟩,Z2171,Z3427⟩,⟨⟨Z641,Z5521,Z641,Z641⟩,⟨(R u127 Z1589 127),(R Z6829 u28 28),(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u121 Z2551 121),(R (R Z4344 u48 48) u112 112)⟩,⟨⟨(R u84 Z901 84),(R (R Z5656 u48 48) u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1761,(R Z7131 u28 28),Z1761,Z1761⟩,(R u126 Z2815 126),Z4950⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R (R Z5293 u48 48) u112 112),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R Z1128 u94 94),(R (R (R Z5797 u48 48) u107 107) u112 112),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z1972 u110 110),(R Z7647 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u76 Z480 76),Z5410,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1390,Z6502,Z1390,Z1390⟩,Z2242,Z3521⟩,⟨⟨Z689,(R Z5553 u107 107),Z689,Z689⟩,⟨Z1640,Z6863,Z1640,Z1640⟩,(R (R Z2635 u52 52) u179 179),(R (R Z4488 u48 48) u112 112)⟩,⟨⟨(R u84 Z948 84),(R Z5674 u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1818,Z7273,Z1818,Z1818⟩,Z2864,Z4997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5043,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1013 84),Z5700,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u116 Z1860 116),Z7418,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u116 Z2921 116)⟩,⟨⟨(R u71 Z327 71),Z5338,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1215 84),(R (R Z5838 u48 48) u112 112),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2059,(R Z7741 u28 28),Z2059,Z2059⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u76 Z579 76),Z5451,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6724,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,Z2332,Z3756⟩,⟨⟨(R u76 Z790 76),Z5592,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1703 65),Z6941,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u116 (R u84 Z2712 84) 116),(R Z4600 u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5220,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1058,Z5745,Z1058,Z1058⟩,⟨Z1908,(R Z7491 u28 28),Z1908,Z1908⟩,(R u121 Z2955 121)⟩,⟨⟨(R u8 (R u7 Z344 7) 8),Z5368,(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨(R u121 Z1277 121),Z5970,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),Z7782,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3352⟩,⟨⟨(R u76 Z598 76),Z5486,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6772,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u57 Z2518 57),Z4204⟩,⟨⟨Z859,(R (R Z5625 u48 48) u112 112),Z859,Z859⟩,⟨Z1746,Z7070,Z1746,Z1746⟩,(R Z2766 u125 125),Z4931⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5266,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5774,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7591 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u57 Z3033 57)⟩,⟨⟨Z460,Z5393,Z460,Z460⟩,⟨Z1355,Z6126,Z1355,Z1355⟩,Z2186,Z3443⟩,⟨⟨Z649,(R (R Z5525 u48 48) u112 112),Z649,Z649⟩,⟨(R u127 Z1597 127),(R Z6840 u28 28),(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z4412⟩,⟨⟨(R u84 Z905 84),Z5660,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1768,Z7154,Z1768,Z1768⟩,Z2825,Z4960⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5303,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5802 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2007 71),(R Z7690 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3120⟩,⟨⟨Z484,Z5425,Z484,Z484⟩,⟨Z1421,Z6518,Z1421,Z1421⟩,Z2256,Z3611⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5564,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1653 u94 94),Z6869,(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2665,Z4504⟩,⟨⟨Z969,(R (R Z5680 u48 48) u112 112),Z969,Z969⟩,⟨Z1823,(R Z7297 u28 28),Z1823,Z1823⟩,(R u127 Z2869 127),Z5007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5048,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1017 84),(R Z5708 u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u116 Z1864 116),Z7438,(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z2928⟩,⟨⟨(R u71 Z331 71),Z5352,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1226 84),(R (R Z5843 u48 48) u112 112),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2081 u72 72) u112 112),(R Z7745 u28 28),(R (R Z2081 u72 72) u112 112),(R (R Z2081 u72 72) u112 112)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u76 Z584 76),Z5462,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1447,Z6737,Z1447,Z1447⟩,(R (R Z2342 u110 110) u125 125),Z3854⟩,⟨⟨(R u1 Z814 1),Z5596,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1723,Z6976,Z1723,Z1723⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z4644⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5245,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1067,(R (R (R Z5754 u48 48) u107 107) u112 112),Z1067,Z1067⟩,⟨Z1919,(R Z7526 u28 28),Z1919,Z1919⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z5375 u48 48) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,(R Z5990 u28 28),Z1288,Z1288⟩,⟨Z2140,Z7823,Z2140,Z2140⟩,Z3412⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R (R Z5492 u48 48) u112 112),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R (R Z1574 u15 15) u23 23),Z6787,(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,(R u121 Z2535 121),Z4274⟩,⟨⟨Z882,(R (R Z5636 u48 48) u112 112),Z882,Z882⟩,⟨Z1752,Z7076,Z1752,Z1752⟩,(R Z2771 u125 125),Z4937⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5275,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,Z5779,Z1105,Z1105⟩,⟨Z1954,(R Z7596 u28 28),Z1954,Z1954⟩,(R u121 Z3048 121)⟩,⟨⟨(R u76 Z469 76),(R (R Z5398 u48 48) u112 112),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1373,(R Z6310 u28 28),Z1373,Z1373⟩,Z2196,Z3495⟩,⟨⟨Z654,Z5529,Z654,Z654⟩,⟨Z1614,(R Z6844 u28 28),Z1614,Z1614⟩,Z2596,(R (R Z4442 u48 48) u112 112)⟩,⟨⟨Z910,(R (R Z5665 u48 48) u112 112),Z910,Z910⟩,⟨(R (R Z1788 u3 3) u39 39),Z7197,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,(R u127 Z2853 127),Z4977⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5315,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u71 Z1172 71),(R Z5812 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2016 71),(R Z7696 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨Z493,Z5433,Z493,Z493⟩,⟨(R u84 Z1425 84),(R Z6550 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2282,Z3635⟩,⟨⟨(R u71 Z739 71),(R (R Z5570 u48 48) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1658 u94 94),Z6874,(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u116 (R u84 Z2699 84) 116),Z4530⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z5684,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1831,Z7314,Z1831,Z1831⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z5019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5196,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1044 u5 5) u23 23),Z5715,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R (R Z1893 u5 5) u39 39),(R Z7448 u28 28),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u8 (R u7 Z336 7) 8),Z5357,(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨(R u57 Z1242 57),(R (R Z5848 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),(R Z7751 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u76 Z589 76),Z5470,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6742,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2401,Z4072⟩,⟨⟨(R u65 Z843 65),Z5612,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1733,(R Z6994 u28 28),Z1733,Z1733⟩,(R (R Z2745 u61 61) u181 181),(R (R Z4658 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5250,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1074,(R Z5759 u107 107),Z1074,Z1074⟩,⟨Z1923,Z7553,Z1923,Z1923⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u65 Z424 65),Z5379,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6010,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3420⟩,⟨⟨Z631,Z5504,Z631,Z631⟩,⟨(R u127 Z1583 127),Z6800,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u121 Z2544 121),Z4308⟩,⟨⟨(R u84 Z892 84),Z5650,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1757,Z7120,Z1757,Z1757⟩,(R u126 Z2807 126),Z4946⟩⟩,⟨⟨⟨Z141,(R Z5283 u107 107),Z141,Z141⟩,⟨(R Z1123 u94 94),Z5786,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1963,(R Z7633 u28 28),Z1963,Z1963⟩,Z3071⟩,⟨⟨Z476,Z5403,Z476,Z476⟩,⟨Z1384,(R Z6410 u28 28),Z1384,Z1384⟩,Z2208,Z3503⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5547,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z6856,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,Z2613,Z4474⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z5669,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1814,(R Z7251 u28 28),Z1814,Z1814⟩,(R u127 Z2859 127),Z4992⟩⟩,⟨⟨⟨Z293,(R (R Z5320 u48 48) u112 112),Z293,Z293⟩,⟨Z1182,(R (R Z5820 u48 48) u112 112),Z1182,Z1182⟩,⟨(R u71 Z2022 71),Z7712,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u127 Z3245 127)⟩,⟨⟨(R u76 Z522 76),Z5443,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u84 Z1429 84),Z6626,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R (R Z2289 u107 107) u112 112),Z3647⟩,⟨⟨(R u71 Z746 71),Z5579,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),Z6920,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u116 Z2703 116),(R (R Z4564 u48 48) u112 112)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5689 u48 48) u112 112),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1846,(R Z7355 u28 28),Z1846,Z1846⟩,(R u116 Z2909 116),Z5032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5039 u48 48) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1010 84),Z5695,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u116 Z1856 116),Z7377,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u116 Z2916 116)⟩,⟨⟨(R u71 Z324 71),(R (R Z5333 u48 48) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1209 84),Z5830,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u8 Z2046 8),Z7723,(R u8 Z2046 8),(R u8 Z2046 8)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u76 Z576 76),Z5448,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6706,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3725⟩,⟨⟨(R u8 Z772 8),(R Z5589 u107 107),(R u8 Z772 8),(R u8 Z772 8)⟩,⟨(R u65 Z1698 65),(R Z6936 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u116 Z2709 116),(R Z4590 u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5210,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1053,(R (R Z5736 u48 48) u112 112),Z1053,Z1053⟩,⟨Z1902,Z7474,Z1902,Z1902⟩,(R u121 Z2951 121)⟩,⟨⟨(R u8 (R u7 Z341 7) 8),(R Z5364 u107 107),(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨(R u121 Z1271 121),Z5864,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2117 121),(R Z7760 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3323⟩,⟨⟨(R u76 Z595 76),(R Z5478 u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1490,Z6758,Z1490,Z1490⟩,Z2507,Z4112⟩,⟨⟨(R u65 Z853 65),(R Z5619 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1740,Z7056,Z1740,Z1740⟩,Z2758,Z4712⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5255,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,(R (R Z5770 u48 48) u112 112),Z1082,Z1082⟩,⟨Z1937,(R Z7588 u28 28),Z1937,Z1937⟩,(R u57 Z3021 57)⟩,⟨⟨Z436,(R (R Z5390 u48 48) u112 112),Z436,Z436⟩,⟨(R Z1339 u94 94),(R Z6062 u28 28),(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2177,Z3428⟩,⟨⟨Z644,Z5522,Z644,Z644⟩,⟨(R u127 Z1592 127),Z6833,(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2556,Z4364⟩,⟨⟨(R u84 Z902 84),Z5657,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1762,(R Z7132 u28 28),Z1762,Z1762⟩,(R u126 Z2816 126),Z4954⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5294 u48 48) u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5798 u48 48) u107 107) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1974 u110 110),(R Z7651 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u116 Z3105 116)⟩,⟨⟨(R u76 Z481 76),Z5413,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1391,Z6506,Z1391,Z1391⟩,Z2244,Z3522⟩,⟨⟨(R Z699 u94 94),(R Z5555 u107 107),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1641,Z6864,Z1641,Z1641⟩,(R (R Z2637 u52 52) u179 179),Z4490⟩,⟨⟨(R u84 Z950 84),(R Z5675 u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1819,Z7278,Z1819,Z1819⟩,(R u127 Z2865 127),Z4999⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5044,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5702,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u116 Z1861 116),(R Z7424 u28 28),(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R u116 Z2922 116)⟩,⟨⟨(R u71 Z328 71),Z5340,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1219 84),(R (R Z5839 u48 48) u112 112),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2068,(R Z7742 u28 28),Z2068,Z2068⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u76 Z581 76),Z5452,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u84 Z1438 84),Z6725,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2334,Z3757⟩,⟨⟨(R u76 Z796 76),Z5593,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1704 65),(R Z6949 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u116 Z2713 116),(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5223,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1060,Z5748,Z1060,Z1060⟩,⟨Z1909,(R Z7502 u28 28),Z1909,Z1909⟩,(R u121 Z2956 121)⟩,⟨⟨(R u1 Z389 1),Z5369,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),Z5974,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2131 u107 107),Z7798,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3353⟩,⟨⟨Z599,(R (R Z5488 u48 48) u112 112),Z599,Z599⟩,⟨(R (R Z1498 u94 94) u125 125),Z6773,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u57 Z2521 57),Z4236⟩,⟨⟨Z864,Z5630,Z864,Z864⟩,⟨Z1749,(R Z7072 u28 28),Z1749,Z1749⟩,(R Z2767 u125 125),Z4932⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5268 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5775,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z7592 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z461 u12 12),Z5394,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1358,Z6138,Z1358,Z1358⟩,(R Z2187 u110 110),Z3446⟩,⟨⟨Z651,Z5526,Z651,Z651⟩,⟨(R u127 Z1598 127),(R Z6841 u28 28),(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4416⟩,⟨⟨(R u84 Z906 84),Z5661,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1773,Z7163,Z1773,Z1773⟩,Z2826,Z4962⟩⟩,⟨⟨⟨Z247,Z5305,Z247,Z247⟩,⟨(R u71 Z1167 71),(R Z5803 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2010 71),(R Z7691 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3200 126)⟩,⟨⟨Z485,Z5429,Z485,Z485⟩,⟨(R u84 Z1422 84),(R Z6538 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R Z2264 u12 12) u48 48),Z3613⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5566 u48 48) u112 112),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1654 u94 94),Z6870,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u116 Z2695 116),Z4506⟩,⟨⟨(R u84 Z997 84),Z5681,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1825,Z7298,Z1825,Z1825⟩,Z2874,Z5010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5049,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R (R Z5710 u48 48) u112 112),Z1023,Z1023⟩,⟨Z1866,(R Z7445 u28 28),Z1866,Z1866⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z332 71),Z5353,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1232 u72 72),(R (R Z5844 u48 48) u112 112),(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨(R (R Z2082 u72 72) u112 112),(R Z7748 u28 28),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u76 Z585 76),(R (R Z5466 u48 48) u112 112),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1461,(R Z6738 u28 28),Z1461,Z1461⟩,(R (R Z2344 u110 110) u125 125),Z3866⟩,⟨⟨(R u1 Z817 1),Z5606,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1724,(R Z6982 u28 28),Z1724,Z1724⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z4650 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5247,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1070,(R Z5755 u107 107),Z1070,Z1070⟩,⟨Z1920,Z7535,Z1920,Z1920⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z418 65),Z5376,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5998,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2151,Z7827,Z2151,Z2151⟩,Z3413⟩,⟨⟨(R (R Z625 u5 5) u15 15),Z5494,(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R (R (R Z1577 u15 15) u23 23) u63 63),Z6788,(R (R (R Z1577 u15 15) u23 23) u63 63),(R (R (R Z1577 u15 15) u23 23) u63 63)⟩,(R u121 Z2538 121),(R Z4278 u107 107)⟩,⟨⟨(R Z885 u20 20),Z5639,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1753,Z7089,Z1753,Z1753⟩,(R u126 Z2800 126),Z4940⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5278 u48 48) u107 107) u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,Z5780,Z1108,Z1108⟩,⟨Z1957,Z7608,Z1957,Z1957⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u76 Z470 76),(R (R Z5399 u48 48) u112 112),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1378,(R Z6362 u28 28),Z1378,Z1378⟩,Z2198,Z3498⟩,⟨⟨Z657,Z5530,Z657,Z657⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6845 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R u116 Z2598 116),Z4456⟩,⟨⟨Z915,Z5666,Z915,Z915⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z7217 u28 28),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,Z2854,(R (R Z4984 u48 48) u112 112)⟩⟩,⟨⟨⟨Z290,Z5316,Z290,Z290⟩,⟨(R u71 Z1174 71),(R Z5814 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2018 71),Z7699,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u127 Z3242 127)⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R Z5434 u107 107),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R u76 Z1426 76),(R Z6554 u28 28),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u76 Z2283 76),Z3641⟩,⟨⟨(R u71 Z740 71),Z5572,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,Z6889,Z1659,Z1659⟩,(R u116 Z2700 116),Z4548⟩,⟨⟨(R u84 Z1001 84),Z5685,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1833,(R Z7322 u28 28),Z1833,Z1833⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z5022 u48 48) u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5201 u48 48) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1046 u5 5) u23 23),(R (R (R Z5718 u48 48) u107 107) u112 112),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R (R Z1894 u5 5) u39 39),Z7455,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u8 (R u7 Z337 7) 8),Z5358,(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨(R u57 Z1248 57),(R (R Z5850 u48 48) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),(R Z7754 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u76 Z590 76),Z5471,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6743,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R (R (R Z2423 u15 15) u39 39) u48 48),Z4074⟩,⟨⟨(R u65 Z845 65),Z5613,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1734,(R Z6995 u28 28),Z1734,Z1734⟩,Z2748,(R (R Z4666 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5251 u48 48) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1075,Z5764,Z1075,Z1075⟩,⟨Z1924,Z7557,Z1924,Z1924⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u65 Z427 65),Z5380,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1322,Z6014,Z1322,Z1322⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3422⟩,⟨⟨Z632,Z5506,Z632,Z632⟩,⟨Z1585,(R Z6808 u28 28),Z1585,Z1585⟩,(R u121 Z2547 121),Z4330⟩,⟨⟨(R u84 Z894 84),Z5653,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1758,Z7122,Z1758,Z1758⟩,(R u126 Z2809 126),Z4947⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),(R (R Z5285 u48 48) u112 112),(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨(R Z1124 u94 94),(R (R (R Z5789 u48 48) u107 107) u112 112),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1966,Z7637,Z1966,Z1966⟩,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u76 Z477 76),Z5404,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1386,Z6434,Z1386,Z1386⟩,Z2209,Z3505⟩,⟨⟨Z679,Z5548,Z679,Z679⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6857,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2630,Z4476⟩,⟨⟨(R u84 Z944 84),Z5670,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1815 u107 107),(R Z7252 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u127 Z2860 127),(R Z4993 u107 107)⟩⟩,⟨⟨⟨(R Z294 u72 72),Z5323,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u8 Z1196 8),(R (R Z5821 u48 48) u112 112),(R u8 Z1196 8),(R u8 Z1196 8)⟩,⟨(R u71 Z2023 71),Z7713,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u127 Z3246 127)⟩,⟨⟨(R Z545 u107 107),Z5444,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u76 Z1430 76),Z6638,(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2295,Z3649⟩,⟨⟨(R u71 Z748 71),Z5582,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),(R Z6922 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u116 Z2704 116),Z4568⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5690 u48 48) u112 112),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1848,(R Z7356 u28 28),Z1848,Z1848⟩,(R u116 Z2910 116),Z5034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5040 u48 48) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5696,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1857,Z7383,Z1857,Z1857⟩,(R u116 Z2917 116)⟩,⟨⟨(R u71 Z325 71),Z5334,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1212,Z5833,Z1212,Z1212⟩,⟨(R u8 Z2049 8),(R Z7735 u28 28),(R u8 Z2049 8),(R u8 Z2049 8)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u76 Z577 76),Z5449,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u84 Z1435 84),Z6713,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3726⟩,⟨⟨(R u76 Z785 76),Z5590,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1700 65),Z6937,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u116 (R u84 Z2710 84) 116),(R (R (R Z4594 u48 48) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5212,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1054,Z5741,Z1054,Z1054⟩,⟨Z1903,Z7479,Z1903,Z1903⟩,(R u121 Z2952 121)⟩,⟨⟨(R u8 (R u7 Z342 7) 8),(R (R Z5366 u48 48) u112 112),(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨(R u121 Z1274 121),Z5869,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2119 121),(R Z7762 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3326⟩,⟨⟨(R u76 Z596 76),(R Z5479 u107 107),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6760,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u57 Z2509 57),Z4114⟩,⟨⟨(R u65 Z854 65),(R Z5621 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1743,Z7059,Z1743,Z1743⟩,Z2761,Z4716⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5256,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,(R (R Z5771 u48 48) u112 112),Z1088,Z1088⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z7589 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u57 Z3022 57)⟩,⟨⟨Z440,Z5391,Z440,Z440⟩,⟨(R Z1340 u94 94),Z6074,(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R Z2183 u110 110),Z3430⟩,⟨⟨Z646,(R Z5523 u107 107),Z646,Z646⟩,⟨(R u127 Z1594 127),Z6835,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2560,Z4372⟩,⟨⟨(R u84 Z903 84),Z5658,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1763,Z7145,Z1763,Z1763⟩,(R u126 Z2818 126),Z4955⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5296 u48 48) u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5799 u48 48) u107 107) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1975 u110 110),Z7656,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u116 Z3114 116)⟩,⟨⟨(R u76 Z482 76),Z5415,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1392,Z6510,Z1392,Z1392⟩,Z2245,Z3524⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5556 u107 107),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1642,Z6865,Z1642,Z1642⟩,(R u116 Z2645 116),Z4492⟩,⟨⟨(R u84 Z952 84),(R Z5677 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1820,Z7283,Z1820,Z1820⟩,(R u127 Z2866 127),Z5000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5045,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5703,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1862,Z7429,Z1862,Z1862⟩,(R u116 Z2923 116)⟩,⟨⟨(R u71 Z329 71),(R (R Z5345 u48 48) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1221 84),(R (R Z5840 u48 48) u112 112),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2078 u72 72) u112 112),(R Z7743 u28 28),(R (R Z2078 u72 72) u112 112),(R (R Z2078 u72 72) u112 112)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u76 Z582 76),(R (R Z5457 u48 48) u112 112),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u76 Z1439 76),Z6731,(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2336,Z3821⟩,⟨⟨(R (R Z808 u72 72) u112 112),Z5594,(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨Z1706,(R Z6961 u28 28),Z1706,Z1706⟩,Z2719,(R Z4604 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5233,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1062,Z5750,Z1062,Z1062⟩,⟨Z1911,(R Z7512 u28 28),Z1911,Z1911⟩,(R u121 Z2957 121)⟩,⟨⟨(R u1 Z392 1),Z5371,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),Z5978,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2136,Z7799,Z2136,Z2136⟩,Z3355⟩,⟨⟨Z609,(R (R Z5490 u48 48) u112 112),Z609,Z609⟩,⟨Z1553,(R Z6783 u28 28),Z1553,Z1553⟩,(R u57 Z2524 57),Z4244⟩,⟨⟨Z869,(R (R Z5632 u48 48) u112 112),Z869,Z869⟩,⟨Z1750,Z7073,Z1750,Z1750⟩,(R Z2769 u125 125),Z4933⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5270 u48 48) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5776,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1951,(R Z7593 u28 28),Z1951,Z1951⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R Z462 u12 12),Z5395,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1361,Z6270,Z1361,Z1361⟩,(R Z2188 u110 110),Z3447⟩,⟨⟨Z652,Z5527,Z652,Z652⟩,⟨Z1600,(R Z6842 u28 28),Z1600,Z1600⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z4428⟩,⟨⟨Z908,(R Z5663 u107 107),Z908,Z908⟩,⟨Z1779,Z7182,Z1779,Z1779⟩,(R (R (R Z2849 u23 23) u39 39) u63 63),Z4964⟩⟩,⟨⟨⟨Z265,Z5308,Z265,Z265⟩,⟨(R u71 Z1169 71),(R Z5805 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2012 71),(R Z7692 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3201 126)⟩,⟨⟨Z486,Z5431,Z486,Z486⟩,⟨(R u76 Z1423 76),(R Z6542 u28 28),(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R Z2266 u12 12),Z3632⟩,⟨⟨(R u71 Z733 71),(R (R Z5567 u48 48) u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1655 u94 94),Z6871,(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u116 (R u84 Z2696 84) 116),Z4508⟩,⟨⟨(R u84 Z998 84),Z5682,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1827,Z7301,Z1827,Z1827⟩,Z2878,(R (R Z5014 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5052,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1030,Z5713,Z1030,Z1030⟩,⟨Z1871,(R Z7446 u28 28),Z1871,Z1871⟩,(R u57 Z2940 57)⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z5355,(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨Z1235,(R (R Z5845 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2083,(R Z7749 u28 28),Z2083,Z2083⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u76 Z587 76),Z5467,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1464,Z6740,Z1464,Z1464⟩,(R (R Z2345 u110 110) u125 125),Z3868⟩,⟨⟨(R u1 Z819 1),(R Z5608 u107 107),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1726,Z6986,Z1726,Z1726⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z4652 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5248,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1072,(R Z5756 u107 107),Z1072,Z1072⟩,⟨Z1921,Z7540,Z1921,Z1921⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u65 Z421 65),Z5377,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6002,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3417⟩,⟨⟨Z628,Z5497,Z628,Z628⟩,⟨(R (R (R Z1579 u15 15) u23 23) u63 63),Z6789,(R (R (R Z1579 u15 15) u23 23) u63 63),(R (R (R Z1579 u15 15) u23 23) u63 63)⟩,(R u121 Z2541 121),(R (R Z4286 u48 48) u112 112)⟩,⟨⟨(R Z887 u20 20),Z5641,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1755,(R Z7097 u28 28),Z1755,Z1755⟩,(R u126 Z2803 126),Z4941⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5279 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,Z5781,Z1114,Z1114⟩,⟨Z1960,Z7614,Z1960,Z1960⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z472,(R (R Z5400 u48 48) u112 112),Z472,Z472⟩,⟨Z1379,Z6370,Z1379,Z1379⟩,Z2204,Z3500⟩,⟨⟨Z663,Z5540,Z663,Z663⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6847 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R u116 Z2602 116),Z4464⟩,⟨⟨Z917,Z5667,Z917,Z917⟩,⟨Z1792,Z7242,Z1792,Z1792⟩,Z2855,Z4989⟩⟩,⟨⟨⟨Z291,Z5317,Z291,Z291⟩,⟨(R u71 Z1175 71),(R (R Z5817 u48 48) u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2019 71),Z7701,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u127 Z3243 127)⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R (R Z5436 u48 48) u112 112),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨Z1427,Z6602,Z1427,Z1427⟩,(R u76 Z2284 76),Z3642⟩,⟨⟨(R u71 Z742 71),Z5574,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),Z6892,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u116 (R u84 Z2701 84) 116),(R Z4554 u107 107)⟩,⟨⟨(R u84 Z1002 84),(R (R Z5687 u48 48) u112 112),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1836,Z7347,Z1836,Z1836⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z5024 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5203,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1049 u5 5) u23 23),(R Z5723 u107 107),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z1898,Z7468,Z1898,Z1898⟩,(R u57 Z2947 57)⟩,⟨⟨(R u8 (R u7 Z338 7) 8),Z5360,(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨(R u121 Z1265 121),Z5855,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2100 57),(R Z7755 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3317⟩,⟨⟨(R u76 Z591 76),(R (R (R Z5474 u48 48) u107 107) u112 112),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1484,Z6744,Z1484,Z1484⟩,(R u127 Z2441 127),(R Z4086 u107 107)⟩,⟨⟨(R u65 Z847 65),Z5614,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1735,(R Z6996 u28 28),Z1735,Z1735⟩,Z2749,(R (R Z4668 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5252,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,Z5766,Z1076,Z1076⟩,⟨Z1925,(R Z7568 u28 28),Z1925,Z1925⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5383 u48 48) u107 107) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1336 u94 94),Z6018,(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2164,Z3424⟩,⟨⟨Z635,Z5509,Z635,Z635⟩,⟨(R u127 Z1586 127),Z6812,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R u121 Z2548 121),(R Z4334 u107 107)⟩,⟨⟨Z897,(R Z5654 u107 107),Z897,Z897⟩,⟨Z1759,Z7123,Z1759,Z1759⟩,(R u126 Z2812 126),Z4948⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z5290,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R Z1126 u94 94),(R Z5794 u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1969,(R Z7645 u28 28),Z1969,Z1969⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u76 Z478 76),Z5406,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1388,(R Z6454 u28 28),Z1388,Z1388⟩,(R Z2210 u171 171),Z3517⟩,⟨⟨Z680,Z5549,Z680,Z680⟩,⟨Z1637,Z6858,Z1637,Z1637⟩,Z2632,(R Z4478 u107 107)⟩,⟨⟨(R u84 Z945 84),(R Z5672 u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1816 u107 107),(R Z7253 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u127 Z2862 127),(R (R Z4995 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z295 u72 72),Z5325,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1197,Z5823,Z1197,Z1197⟩,⟨Z2024,Z7714,Z2024,Z2024⟩,(R u127 Z3247 127)⟩,⟨⟨(R u76 Z573 76),(R Z5445 u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u84 Z1431 84),Z6650,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2310,Z3651⟩,⟨⟨(R u71 Z749 71),Z5584,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),Z6923,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u116 (R u84 Z2705 84) 116),Z4572⟩,⟨⟨(R u84 Z1007 84),(R (R Z5691 u48 48) u112 112),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1849,(R Z7357 u28 28),Z1849,Z1849⟩,(R u116 Z2911 116),(R (R Z5036 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5042,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5698,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u116 Z1858 116),(R Z7413 u28 28),(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z2920⟩,⟨⟨(R u71 Z326 71),Z5336,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1213 84),Z5835,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2057,(R Z7736 u28 28),Z2057,Z2057⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u76 Z578 76),Z5450,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u76 Z1436 76),(R Z6721 u28 28),(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3732⟩,⟨⟨Z787,(R (R Z5591 u48 48) u112 112),Z787,Z787⟩,⟨(R u65 Z1701 65),Z6940,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u116 (R u84 Z2711 84) 116),(R (R (R Z4596 u48 48) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5215 u48 48) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1056,Z5743,Z1056,Z1056⟩,⟨Z1905,Z7482,Z1905,Z1905⟩,(R u121 Z2953 121)⟩,⟨⟨(R u8 (R u7 Z343 7) 8),Z5367,(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨(R u121 Z1276 121),Z5954,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),(R Z7765 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3351⟩,⟨⟨(R u76 Z597 76),(R (R Z5481 u48 48) u112 112),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6769 u28 28),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u57 Z2512 57),Z4116⟩,⟨⟨(R u65 Z856 65),(R Z5623 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1744,Z7062,Z1744,Z1744⟩,Z2764,Z4724⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5261 u48 48) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5772 u48 48) u112 112),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z7590 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u57 Z3032 57)⟩,⟨⟨Z459,Z5392,Z459,Z459⟩,⟨Z1341,Z6086,Z1341,Z1341⟩,(R Z2185 u110 110),Z3441⟩,⟨⟨Z647,Z5524,Z647,Z647⟩,⟨(R u127 Z1595 127),(R Z6839 u28 28),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z4408⟩,⟨⟨(R u84 Z904 84),Z5659,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1764,Z7153,Z1764,Z1764⟩,Z2821,(R (R Z4959 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5301,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5800 u48 48) u107 107) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1976 u110 110),(R Z7689 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u116 Z3117 116)⟩,⟨⟨Z483,(R (R Z5424 u48 48) u112 112),Z483,Z483⟩,⟨Z1393,Z6514,Z1393,Z1393⟩,Z2250,Z3608⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5562,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1652,Z6866,Z1652,Z1652⟩,(R u116 Z2647 116),Z4494⟩,⟨⟨Z958,(R Z5678 u107 107),Z958,Z958⟩,⟨Z1822,Z7295,Z1822,Z1822⟩,(R u127 Z2868 127),Z5002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5047,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5705,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u116 Z1863 116),Z7437,(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z2924⟩,⟨⟨(R u71 Z330 71),Z5350,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1223,(R (R Z5841 u48 48) u112 112),Z1223,Z1223⟩,⟨(R (R Z2080 u72 72) u112 112),(R Z7744 u28 28),(R (R Z2080 u72 72) u112 112),(R (R Z2080 u72 72) u112 112)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u76 Z583 76),Z5458,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6733,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,Z2339,Z3823⟩,⟨⟨Z811,Z5595,Z811,Z811⟩,⟨Z1712,(R Z6972 u28 28),Z1712,Z1712⟩,Z2735,(R Z4616 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5235,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1064,(R Z5753 u107 107),Z1064,Z1064⟩,⟨Z1914,(R Z7525 u28 28),Z1914,Z1914⟩,(R u121 Z2961 121)⟩,⟨⟨(R u1 Z398 1),Z5374,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1282,Z5986,Z1282,Z1282⟩,⟨Z2138,Z7808,Z2138,Z2138⟩,Z3373⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R Z5491 u48 48) u112 112),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1554,Z6786,Z1554,Z1554⟩,(R u57 Z2525 57),Z4248⟩,⟨⟨Z881,(R (R Z5634 u48 48) u112 112),Z881,Z881⟩,⟨Z1751,Z7075,Z1751,Z1751⟩,(R Z2770 u125 125),Z4935⟩⟩,⟨⟨⟨Z87,Z5273,Z87,Z87⟩,⟨Z1103,Z5777,Z1103,Z1103⟩,⟨Z1953,(R Z7594 u28 28),Z1953,Z1953⟩,(R u121 Z3046 121)⟩,⟨⟨(R u76 Z467 76),(R (R Z5397 u48 48) u112 112),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1363 u28 28) u155 155),Z6306,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,Z2194,Z3491⟩,⟨⟨Z653,Z5528,Z653,Z653⟩,⟨Z1606,(R Z6843 u28 28),Z1606,Z1606⟩,(R u116 Z2589 116),Z4440⟩,⟨⟨Z909,Z5664,Z909,Z909⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z7192 u28 28),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,Z2852,(R (R Z4972 u48 48) u112 112)⟩⟩,⟨⟨⟨Z267,Z5310,Z267,Z267⟩,⟨(R u71 Z1171 71),(R Z5811 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2013 71),(R Z7693 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3204 126)⟩,⟨⟨Z491,Z5432,Z491,Z491⟩,⟨Z1424,(R Z6546 u28 28),Z1424,Z1424⟩,(R (R Z2268 u12 12) u48 48),Z3633⟩,⟨⟨(R u71 Z736 71),(R (R Z5568 u48 48) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1656 u94 94),Z6873,(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u116 Z2697 116),(R (R Z4528 u48 48) u112 112)⟩,⟨⟨(R u84 Z999 84),Z5683,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1829,Z7302,Z1829,Z1829⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z5017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5054,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,Z5714,Z1032,Z1032⟩,⟨Z1879,(R Z7447 u28 28),Z1879,Z1879⟩,(R u57 Z2941 57)⟩,⟨⟨(R u8 (R u7 Z335 7) 8),(R (R Z5356 u48 48) u112 112),(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨(R u57 Z1239 57),(R (R Z5847 u48 48) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2086 57),(R Z7750 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u76 Z588 76),Z5469,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6741,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R (R Z2346 u110 110) u125 125),Z4062⟩,⟨⟨(R u1 Z823 1),(R (R Z5610 u48 48) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,(R Z6993 u28 28),Z1729,Z1729⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z4654 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5249 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1073,(R Z5757 u107 107),Z1073,Z1073⟩,⟨Z1922,Z7552,Z1922,Z1922⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u65 Z422 65),Z5378,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6006,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3418⟩,⟨⟨Z629,Z5501,Z629,Z629⟩,⟨Z1580,(R Z6796 u28 28),Z1580,Z1580⟩,(R u121 Z2542 121),Z4306⟩,⟨⟨(R u84 Z891 84),Z5648,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1756,(R Z7118 u28 28),Z1756,Z1756⟩,(R u126 Z2806 126),Z4942⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5282 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1118,Z5784,Z1118,Z1118⟩,⟨Z1962,Z7623,Z1962,Z1962⟩,(R u121 Z3059 121)⟩,⟨⟨Z473,(R (R Z5401 u48 48) u112 112),Z473,Z473⟩,⟨Z1381,Z6378,Z1381,Z1381⟩,Z2207,Z3501⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5544 u48 48) u112 112),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6850,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,Z2611,Z4470⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z5668,(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R Z1813 u107 107),(R Z7250 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u127 Z2856 127),Z4991⟩⟩,⟨⟨⟨Z292,Z5319,Z292,Z292⟩,⟨Z1177,(R (R Z5819 u48 48) u112 112),Z1177,Z1177⟩,⟨(R u71 Z2021 71),Z7706,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u127 Z3244 127)⟩,⟨⟨(R u76 Z520 76),Z5441,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6614,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,(R u76 Z2288 76),Z3644⟩,⟨⟨(R u71 Z745 71),Z5575,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),Z6913,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u116 (R u84 Z2702 84) 116),(R (R Z4562 u48 48) u112 112)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5688 u48 48) u112 112),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1845,(R Z7354 u28 28),Z1845,Z1845⟩,(R u116 Z2905 116),(R Z5027 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5204,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1050,Z5730,Z1050,Z1050⟩,⟨Z1899,Z7469,Z1899,Z1899⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u8 (R u7 Z339 7) 8),Z5361,(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨(R u121 Z1268 121),Z5858,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2102 57),(R Z7756 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3319⟩,⟨⟨(R u76 Z593 76),(R Z5475 u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1485,(R Z6754 u28 28),Z1485,Z1485⟩,(R u127 Z2443 127),(R (R Z4094 u48 48) u112 112)⟩,⟨⟨(R u65 Z849 65),Z5615,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1738,(R Z6997 u28 28),Z1738,Z1738⟩,Z2755,Z4688⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5253,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1077,(R (R Z5768 u48 48) u112 112),Z1077,Z1077⟩,⟨Z1928,(R Z7578 u28 28),Z1928,Z1928⟩,Z3018⟩,⟨⟨(R u65 Z430 65),(R Z5385 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1337 u94 94),Z6026,(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2166,Z3425⟩,⟨⟨Z637,Z5519,Z637,Z637⟩,⟨(R u127 Z1588 127),Z6823,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u121 Z2550 121),(R (R Z4342 u48 48) u112 112)⟩,⟨⟨Z899,Z5655,Z899,Z899⟩,⟨Z1760,(R Z7130 u28 28),Z1760,Z1760⟩,(R u126 Z2813 126),Z4949⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5292 u48 48) u112 112),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1127 u94 94),(R (R (R Z5796 u48 48) u107 107) u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z1971 u110 110),(R Z7646 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u76 Z479 76),Z5408,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1389,(R Z6494 u28 28),Z1389,Z1389⟩,(R Z2212 u171 171),Z3519⟩,⟨⟨Z683,(R (R (R Z5552 u48 48) u107 107) u112 112),Z683,Z683⟩,⟨Z1638,Z6859,Z1638,Z1638⟩,(R (R Z2634 u52 52) u179 179),(R (R Z4486 u48 48) u112 112)⟩,⟨⟨(R u84 Z947 84),(R (R (R Z5673 u48 48) u107 107) u112 112),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1817 u107 107),Z7268,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2863,Z4996⟩⟩,⟨⟨⟨(R Z296 u72 72),Z5328,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u8 Z1198 8),Z5825,(R u8 Z1198 8),(R u8 Z1198 8)⟩,⟨Z2030,Z7718,Z2030,Z2030⟩,(R u127 Z3254 127)⟩,⟨⟨(R u76 Z574 76),Z5446,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u76 Z1432 76),Z6674,(R u76 Z1432 76),(R u76 Z1432 76)⟩,Z2313,Z3663⟩,⟨⟨(R u71 Z751 71),Z5587,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),Z6926,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u116 (R u84 Z2707 84) 116),Z4582⟩,⟨⟨(R u84 Z1008 84),Z5693,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u116 Z1850 116),Z7364,(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z2912,(R (R Z5037 u48 48) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25947 ok25947)
