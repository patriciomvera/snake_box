import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s35863 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277151) (lf 5903633720499123699724) (lf 90117)) (node (lf 55528894341157) (lf 125351439925259) (lf 55528894341157) (lf 55528894341157)) (node (lf 47833655337027) (lf 8412670159695316156468) (lf 47833655337027) (lf 47833655337027)) (node (lf 58830516477995) (lf 1130500273425743892) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 352267) (lf 12885426187) (lf 7010483405318030360596) (lf 352267)) (node (lf 4228259887) (lf 125356540198966) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 1035933474257109050) (lf 7449731147) (lf 7449731147)) (node (lf 7986798679) (lf 1130507971215212582) (lf 7986798679) (lf 7986798679))) (node (node (lf 3422724115) (lf 918828891312324652) (lf 7453250302382673575962) (lf 3422724115)) (node (lf 11437512784544503578662) (lf 136354743648356) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711950537) (lf 1026926275271098432) (lf 16711950537) (lf 16711950537)) (node (lf 3293443) (lf 138003608305758) (lf 3293443) (lf 3293443))) (node (node (lf 15944730714125) (lf 963875879145439243) (lf 101166478835754) (lf 15944730714125)) (node (lf 175926222913568) (lf 1035922479140782124) (lf 175926222913568) (lf 175926222913568)) (node (lf 1585320401457250336) (lf 8412724223781565628506) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326257) (lf 7453232278088559411208) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1138823) (lf 3342701) (lf 720652910891106316) (lf 1138823)) (node (lf 15503646887) (lf 100066027552796) (lf 15503646887) (lf 15503646887)) (node (lf 57729259970569) (lf 100062672142390) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114718439) (lf 1130514567211335702) (lf 17114718439) (lf 17114718439))) (node (node (lf 112710479126669) (lf 15033524320) (lf 101165002522644) (lf 112710479126669)) (node (lf 16040452263) (lf 116561118134336) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 1008923970718318650) (lf 1728595) (lf 1728595)) (node (lf 206716307161192) (lf 1130525563669954602) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 46732801187861) (lf 981883684142137396) (lf 101165807829024) (lf 46732801187861)) (node (lf 12416639157) (lf 7527091322972686172188) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066907) (lf 963880278534307912) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 666607514057605128) (lf 3244301) (lf 3244301))) (node (node (lf 103914386137229) (lf 109960223342664) (lf 882809992917844030) (lf 103914386137229)) (node (lf 9445602263833815416992) (lf 9371846803936382615596) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15504023779) (lf 9371981942711529554020) (lf 15504023779) (lf 15504023779)) (node (lf 3277119) (lf 855785093397463048) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1409392645) (lf 3473785) (lf 792710504929165324) (lf 1409392645)) (node (lf 58826892337187) (lf 11543199788) (lf 58826892337187) (lf 58826892337187)) (node (lf 99740291233317385788735498) (lf 7896125297933001785398) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811091) (lf 1130525562596212762) (lf 811091) (lf 811091))) (node (node (lf 81605370723245044590002182) (lf 774704907143184412) (lf 828750302432985110) (lf 81605370723245044590002182)) (node (lf 11879686289) (lf 116561923440716) (lf 11879686289) (lf 11879686289)) (node (lf 46734814781461) (lf 126450951569466) (lf 46734814781461) (lf 46734814781461)) (node (lf 1810621) (lf 16443179088) (lf 1810621) (lf 1810621))) (node (node (lf 954862087519248516) (lf 981884783385329718) (lf 93463186325540) (lf 954862087519248516)) (node (lf 12953559213) (lf 954848890023739420) (lf 12953559213) (lf 12953559213)) (node (lf 14832803997) (lf 9371909871923351961676) (lf 14832803997) (lf 14832803997)) (node (lf 3293463) (lf 7453160220494521352200) (lf 3293463) (lf 3293463))) (node (node (lf 6375596055) (lf 1117009265149542484) (lf 122058139566174) (lf 6375596055)) (node (lf 46734412161093) (lf 963864885371519020) (lf 46734412161093) (lf 46734412161093)) (node (lf 16376438980) (lf 134702523547656) (lf 16376438980) (lf 16376438980)) (node (lf 3260743) (lf 7453367386077380771848) (lf 3260743) (lf 3260743)))) (node (node (node (lf 581639) (lf 10470088732) (lf 999876090070286348) (lf 581639)) (node (lf 3288703019) (lf 109963242962996) (lf 3288703019) (lf 3288703019)) (node (lf 121509793849541) (lf 9150593966940080570422) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859795) (lf 138000118136868) (lf 1859795) (lf 1859795))) (node (node (lf 2214731785) (lf 1008892087766876188) (lf 82468741365782) (lf 2214731785)) (node (lf 819754100241744018) (lf 125358687682646) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 12618104422856248672326) (lf 9371864829330008408128) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249067257) (lf 1130525565414785092) (lf 17249067257) (lf 17249067257))) (node (node (lf 50029725442067) (lf 119852807700491) (lf 101166210400294) (lf 50029725442067)) (node (lf 96111964126363120197550110) (lf 8486313016404165951532) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140202833862875) (lf 8486466160781729382484) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178789) (lf 828750301493461000) (lf 3178789) (lf 3178789))) (node (node (lf 1008911880453062800) (lf 1008926172627337306) (lf 999906875724660804) (lf 1008911880453062800)) (node (lf 117111747322053) (lf 819754095341912116) (lf 117111747322053) (lf 117111747322053)) (node (lf 130857387704486) (lf 137998104821772) (lf 130857387704486) (lf 130857387704486)) (node (lf 3375445) (lf 5682263784414951669772) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 155659) (lf 3408225) (lf 6125012663782550487052) (lf 155659)) (node (lf 1368103) (lf 1144039658134208523) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 1026919678201331764) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 876589) (lf 137998642053140) (lf 876589) (lf 876589))) (node (node (lf 1400971) (lf 13691314252) (lf 720657311219318804) (lf 1400971)) (node (lf 7449468971) (lf 139650191573046) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 963880277192015930) (lf 14966972619) (lf 14966972619)) (node (lf 16712130791) (lf 134701315129382) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 94567328989228) (lf 855771894291660832) (lf 10134659219)) (node (lf 105015777091735) (lf 139653412798566) (lf 105015777091735) (lf 105015777091735)) (node (lf 136353804878024) (lf 9371981922920320254016) (lf 136353804878024) (lf 136353804878024)) (node (lf 3449251) (lf 5682227753418909384712) (lf 3449251) (lf 3449251))) (node (node (lf 1279038238836817932) (lf 1035933476740448320) (lf 7453340383171314171946) (lf 1279038238836817932)) (node (lf 106115691389089) (lf 7822284272944942678060) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101321377) (lf 1026940568922259546) (lf 15101321377) (lf 15101321377)) (node (lf 3522869) (lf 8781397851398063046664) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1204363) (lf 3309935) (lf 76970511859724) (lf 1204363)) (node (lf 11879637129) (lf 112160655638556) (lf 11879637129) (lf 11879637129)) (node (lf 12101532530700077006856) (lf 7822284278442500816950) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 17114718383) (lf 1130534358420930582) (lf 17114718383) (lf 17114718383))) (node (node (lf 112711552835717) (lf 15301959780) (lf 882786897804951572) (lf 112711552835717)) (node (lf 35737416605713) (lf 125357211287616) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839151171) (lf 1008926169741606970) (lf 5839151171) (lf 5839151171)) (node (lf 17249018041) (lf 138001058758704) (lf 17249018041) (lf 17249018041))) (node (node (lf 99516339626131) (lf 98965375500340) (lf 855771897110446112) (lf 99516339626131)) (node (lf 16711622839) (lf 85769020981276) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675162) (lf 9371927884122838220872) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211535) (lf 7453151213295266594824) (lf 3211535) (lf 3211535))) (node (node (lf 8117414157133615939732) (lf 954875276826345483) (lf 104465953521726) (lf 8117414157133615939732)) (node (lf 5033746499) (lf 8265060173910305767468) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 9372063008604333998182) (lf 15504007331) (lf 15504007331)) (node (lf 3408193) (lf 101164197216264) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 101164465651724) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 116559775957036) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8043708269824413548682) (lf 9371864823832450269238) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023669) (lf 1130494776672829472) (lf 2023669) (lf 2023669))) (node (node (lf 1695889) (lf 85765799510027) (lf 828753600967917590) (lf 1695889)) (node (lf 1466419) (lf 126457528238156) (lf 1466419) (lf 1466419)) (node (lf 186922681532436) (lf 1144050653250650170) (lf 186922681532436) (lf 186922681532436)) (node (lf 1720444884563640414) (lf 16845832296) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10256632915856606773254) (lf 100064887128118) (lf 12348882980) (lf 10256632915856606773254)) (node (lf 12684992669) (lf 8265123215508996046876) (lf 12684992669) (lf 12684992669)) (node (lf 53332690034775) (lf 9150566957436944203852) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244315) (lf 5903651732698609958920) (lf 3244315) (lf 3244315))) (node (node (lf 53330676293661) (lf 1008923970718318603) (lf 882809985938522174) (lf 53330676293661)) (node (lf 46734412128261) (lf 9150566939844758159404) (lf 46734412128261) (lf 46734412128261)) (node (lf 57731273252903) (lf 134699301781512) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457353) (lf 909801896486158344) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1122313) (lf 11543085067) (lf 675621313334919188) (lf 1122313)) (node (lf 3288703013) (lf 119858847760436) (lf 3288703013) (lf 3288703013)) (node (lf 120960038027460) (lf 1035927976967716918) (lf 120960038027460) (lf 120960038027460)) (node (lf 2040053) (lf 138001460477988) (lf 2040053) (lf 2040053))) (node (node (lf 5436088337) (lf 85769020735495) (lf 82470352060438) (lf 5436088337)) (node (lf 169328347742228) (lf 125358956118106) (lf 169328347742228) (lf 169328347742228)) (node (lf 14967038103) (lf 9371900858127027437632) (lf 14967038103) (lf 14967038103)) (node (lf 2105593) (lf 16844980294) (lf 2105593) (lf 2105593))) (node (node (lf 50031738707987) (lf 126452897726522) (lf 101166210678822) (lf 50031738707987)) (node (lf 140200686117039) (lf 7379517379178834346028) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202699612375) (lf 9150611997831264501844) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227943) (lf 8191075019440519381000) (lf 3227943) (lf 3227943))) (node (node (lf 2885984291) (lf 119856096428122) (lf 111057654333510) (lf 2885984291)) (node (lf 117111478853765) (lf 7527136372163099492404) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500755045) (lf 138001058463756) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490133) (lf 6272559594774731063308) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548883) (lf 3539297) (lf 7010456379322219577356) (lf 548883)) (node (lf 10847144907794593103878) (lf 136347495776267) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453701) (lf 900819985864540214) (lf 44535120453701) (lf 44535120453701)) (node (lf 1639368545190641708) (lf 1130491477466808342) (lf 1639368545190641708) (lf 1639368545190641708))) (node (node (lf 42334217805837) (lf 14228217940) (lf 81370840072212) (lf 42334217805837)) (node (lf 11879702699) (lf 14630469690) (lf 11879702699) (lf 11879702699)) (node (lf 53331750412361) (lf 981896874993221690) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114783959) (lf 1130534359494672422) (lf 17114783959) (lf 17114783959))) (node (node (lf 10403111059) (lf 819754097288069172) (lf 7010510433512864399392) (lf 10403111059)) (node (lf 135802505322647) (lf 7379472334386467536924) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909840411) (lf 8486421118188385828936) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 7010393326728413020168) (lf 3178761) (lf 3178761))) (node (node (lf 103914654638235) (lf 1116998270033264704) (lf 93463857643562) (lf 103914654638235)) (node (lf 106115557171361) (lf 8486367059599694495788) (lf 106115557171361) (lf 106115557171361)) (node (lf 1859683) (lf 1144034160576118874) (lf 1859683) (lf 1859683)) (node (lf 3473719) (lf 7231889363602151653384) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597587) (lf 3391859) (lf 6494019602851450667020) (lf 1597587)) (node (lf 12349472934) (lf 123155772080156) (lf 12349472934) (lf 12349472934)) (node (lf 50032947060803) (lf 8412580088802280210486) (lf 50032947060803) (lf 50032947060803)) (node (lf 2097390) (lf 1130496975293464602) (lf 2097390) (lf 2097390))) (node (node (lf 7527046280383705464964) (lf 1106026) (lf 909808495569223700) (lf 7527046280383705464964)) (node (lf 1369129474381414416) (lf 139650862661696) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14295916739) (lf 1144034160575987770) (lf 14295916739) (lf 14295916739)) (node (lf 2105595) (lf 138000521101360) (lf 2105595) (lf 2105595))) (node (node (lf 117108525670533) (lf 100064618299446) (lf 87966299504672) (lf 117108525670533)) (node (lf 1116998273120780468) (lf 864776897476165660) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101305051) (lf 8412670172889455689804) (lf 15101305051) (lf 15101305051)) (node (lf 3326223) (lf 8781316786604770230280) (lf 3326223) (lf 3326223))) (node (node (lf 2214846491) (lf 112159515033676) (lf 107764488405060) (lf 2214846491)) (node (lf 13624713411) (lf 9150503889449974857772) (lf 13624713411) (lf 13624713411)) (node (lf 6778806309) (lf 1130485978969063432) (lf 6778806309) (lf 6778806309)) (node (lf 3547567) (lf 7231979435594699227144) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3408255) (lf 855760901994168332) (lf 13221568645)) (node (lf 783720904639398026) (lf 125355869110316) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 981897982089117834) (lf 9150539923744552026166) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007219) (lf 137999447277600) (lf 2007219) (lf 2007219))) (node (node (lf 1695879) (lf 954848888546885643) (lf 101165136658454) (lf 1695879)) (node (lf 3691405347) (lf 119860995244116) (lf 3691405347) (lf 3691405347)) (node (lf 14832803989) (lf 8412616123096857378880) (lf 14832803989) (lf 14832803989)) (node (lf 140204310388959) (lf 1130514569895690302) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 84023517546408279781031942) (lf 1144014370239397942) (lf 122052099489828) (lf 84023517546408279781031942)) (node (lf 35738356244527) (lf 9150566931048665137180) (lf 35738356244527) (lf 35738356244527)) (node (lf 69825498701903) (lf 8486529206778466173004) (lf 69825498701903) (lf 69825498701903)) (node (lf 3391773) (lf 7010456377123196321800) (lf 3391773) (lf 3391773))) (node (node (lf 10625756967207516225552) (lf 1035945571099918422) (lf 999903577189695550) (lf 10625756967207516225552)) (node (lf 97926681115941660810297348) (lf 1026915280154820652) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61029808136231) (lf 1130525561388253192) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244363) (lf 1071931485487415304) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1188989884648439812) (lf 12080021515) (lf 6272586620770541846548) (lf 1188989884648439812)) (node (lf 103365905588394) (lf 12080463924) (lf 103365905588394) (lf 103365905588394)) (node (lf 120960037978252) (lf 9372062982216054931510) (lf 120960037978252) (lf 120960037978252)) (node (lf 2023543) (lf 16844980260) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 1116978478823964700) (lf 828750302701420570) (lf 11879456909)) (node (lf 9002857885867424759956) (lf 139652607492186) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150857) (lf 8412697187890150195264) (lf 14430150857) (lf 14430150857)) (node (lf 2105537) (lf 138004682096710) (lf 2105537) (lf 2105537))) (node (node (lf 120407060603027) (lf 136347495383051) (lf 999890383050162214) (lf 120407060603027)) (node (lf 139650863194286) (lf 8412535047308448284716) (lf 139650863194286) (lf 139650863194286)) (node (lf 1144037465621479638) (lf 8486484176279750525014) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3162411) (lf 909801896485879816) (lf 3162411) (lf 3162411))) (node (node (lf 6644097059) (lf 1144034161448697946) (lf 1071978764487606342) (lf 6644097059)) (node (lf 125907840311429) (lf 7896107282434980642868) (lf 125907840311429) (lf 125907840311429)) (node (lf 1621361843598311524) (lf 137998105182220) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3490135) (lf 7231790286609372577804) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 8781343810401557757964) (lf 1138821)) (node (lf 12282290339) (lf 139647305891946) (lf 12282290339) (lf 12282290339)) (node (lf 44535120453641) (lf 981884780365168694) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438291535) (lf 1130500273559961622) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 81000834017453136398098442) (lf 14630469643) (lf 6494019607249497178132) (lf 81000834017453136398098442)) (node (lf 11745452199) (lf 868410) (lf 11745452199) (lf 11745452199)) (node (lf 12396576851988690042896) (lf 981901273039798330) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577650871) (lf 1130511270018580522) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 900818890580885556) (lf 855785095008075808) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 8412490002516081475612) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558295504352788506) (lf 8043744296414825070664) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293449) (lf 630578721601978376) (lf 3293449) (lf 3293449))) (node (node (lf 88521223348365) (lf 918844284475113544) (lf 1071957878195994672) (lf 88521223348365)) (node (lf 141300197630113) (lf 7896107278036934131756) (lf 141300197630113) (lf 141300197630113)) (node (lf 7181492323) (lf 9150612004428334268512) (lf 7181492323) (lf 7181492323)) (node (lf 3440955) (lf 8191120055436793167880) (lf 3440955) (lf 3440955)))) (node (node (node (lf 872488965) (lf 3375481) (lf 8191120057635816423436) (lf 872488965)) (node (lf 12349472904) (lf 136349911810076) (lf 12349472904) (lf 12349472904)) (node (lf 58829979607107) (lf 7822320307239519846454) (lf 58829979607107) (lf 58829979607107)) (node (lf 2097328) (lf 1130511268944838682) (lf 2097328) (lf 2097328))) (node (node (lf 253963) (lf 16644137080) (lf 828747003898052630) (lf 253963)) (node (lf 12953460911) (lf 125357748158536) (lf 12953460911) (lf 12953460911)) (node (lf 14430134419) (lf 1035953265466703930) (lf 14430134419) (lf 14430134419)) (node (lf 2105565) (lf 16443179078) (lf 2105565) (lf 2105565))) (node (node (lf 954848892909928580) (lf 864791193341919286) (lf 999887084515360800) (lf 954848892909928580)) (node (lf 1414164371814629402) (lf 918820093004709916) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101305045) (lf 8043744298613848326220) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 828744803935240200) (lf 3162391) (lf 3162391))) (node (node (lf 2080595991) (lf 963886874261880843) (lf 130854232637510) (lf 2080595991)) (node (lf 15235375299) (lf 9150539918246993887276) (lf 15235375299) (lf 15235375299)) (node (lf 57731139018789) (lf 1103473177297993736) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342661) (lf 8191210127429340741640) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 1105931) (lf 76972793839628) (lf 1105927)) (node (lf 95668988559498) (lf 139649520484396) (lf 95668988559498) (lf 95668988559498)) (node (lf 42336231399437) (lf 9371909859828724056118) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023603) (lf 134700912672800) (lf 2023603) (lf 2023603))) (node (node (lf 1140957193) (lf 981870486713761799) (lf 1071957876451164182) (lf 1140957193)) (node (lf 12148170915) (lf 14227947604) (lf 12148170915) (lf 12148170915)) (node (lf 52232641470487) (lf 8043699256020504772672) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445881521099734106334) (lf 1130534361105285182) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 963870385950048390) (lf 109960491499578) (lf 828755801064947750) (lf 963870385950048390)) (node (lf 69823350956087) (lf 1144000075715657756) (lf 69823350956087) (lf 69823350956087)) (node (lf 105784551419033653416149022) (lf 1035940071595622476) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178785) (lf 693629114774667272) (lf 3178785) (lf 3178785))) (node (node (lf 123708011454609) (lf 1144031962157006934) (lf 999903577860980798) (lf 123708011454609)) (node (lf 125907571876035) (lf 1116987273641803820) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526567) (lf 1103463281961631756) (lf 131407143526567) (lf 131407143526567)) (node (lf 3178833) (lf 74773770665992) (lf 3178833) (lf 3178833)))) (node (node (node (lf 900799099506311300) (lf 1105978) (lf 7453178241490100633620) (lf 900799099506311300)) (node (lf 103365905588364) (lf 105565330604086) (lf 103365905588364) (lf 103365905588364)) (node (lf 6376005711) (lf 963875879145439290) (lf 6376005711) (lf 6376005711)) (node (lf 8121147447) (lf 1130496976098770982) (lf 8121147447) (lf 8121147447))) (node (node (lf 792721505079361672) (lf 819749699509993516) (lf 765696601867190298) (lf 792721505079361672)) (node (lf 1499191) (lf 136354475212896) (lf 1499191) (lf 1499191)) (node (lf 16711868617) (lf 9371927879724791709760) (lf 16711868617) (lf 16711868617)) (node (lf 3195139) (lf 138003608223824) (lf 3195139) (lf 3195139))) (node (node (lf 119857170497674) (lf 139647305891898) (lf 792726997603581994) (lf 119857170497674)) (node (lf 35738356162593) (lf 864785690750566444) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843297) (lf 8486529212276024311894) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 828753600028393480) (lf 3178801) (lf 3178801))) (node (node (lf 12013887651) (lf 1117015862219309152) (lf 122052770775120) (lf 12013887651)) (node (lf 8412634141899923931268) (lf 8043699249423435006004) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449960523) (lf 1130485979774369812) (lf 7449960523) (lf 7449960523)) (node (lf 3490139) (lf 8191020978444014092300) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 6272568601973985820684) (lf 155653)) (node (lf 55528894275589) (lf 1117018060974129252) (lf 55528894275589) (lf 55528894275589)) (node (lf 56629748359235) (lf 8486466143189543338036) (lf 56629748359235) (lf 56629748359235)) (node (lf 13355938164155175485482) (lf 138001058529300) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 614411) (lf 12886040640) (lf 720657308937617428) (lf 614411)) (node (lf 7449485359) (lf 126456051843126) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 105560230330426) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 1130511269750145062) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570207763) (lf 981879282806915079) (lf 8191210137324945391642) (lf 5570207763)) (node (lf 11437512784544503578646) (lf 139653278580836) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1117015867253227720) (lf 9150611986836148224064) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3318163) (lf 1130534363252768862) (lf 3318163) (lf 3318163))) (node (node (lf 18143888187405) (lf 981890277923356683) (lf 101166479114282) (lf 18143888187405)) (node (lf 106115691421881) (lf 94565114003500) (lf 106115691421881) (lf 106115691421881)) (node (lf 193520556703776) (lf 1008926170412744794) (lf 193520556703776) (lf 193520556703776)) (node (lf 3375413) (lf 747672310303211528) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204359) (lf 3162479) (lf 7453205258689818394636) (lf 1204359)) (node (lf 127005875298467) (lf 10469457948) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729796874249) (lf 1116992771199549494) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911055) (lf 137998776270870) (lf 16040911055) (lf 16040911055))) (node (node (lf 112711552868493) (lf 15301640199) (lf 999900282278887444) (lf 112711552868493)) (node (lf 16040583343) (lf 117660629778496) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 1026938369496236090) (lf 5839167571) (lf 5839167571)) (node (lf 25233924214) (lf 134701583761450) (lf 25233924214) (lf 25233924214))) (node (node (lf 46732801122309) (lf 1026919677798285319) (lf 101165808025632) (lf 46732801122309)) (node (lf 136901614297269) (lf 8486322014807327686684) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610245001371) (lf 9371909869724328706120) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293453) (lf 6124985639985762959368) (lf 3293453) (lf 3293453))) (node (node (lf 121506572181645) (lf 1117002667811340360) (lf 104465953243198) (lf 121506572181645)) (node (lf 1597507) (lf 7822338316140471222316) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 1117018059967381604) (lf 15369789635) (lf 15369789635)) (node (lf 3309887) (lf 882806691161735176) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483134469) (lf 3506553) (lf 792710507210866700) (lf 2483134469)) (node (lf 58827831877675) (lf 105564659515436) (lf 58827831877675) (lf 58827831877675)) (node (lf 113813212455107) (lf 8043699250522946633782) (lf 113813212455107) (lf 113813212455107)) (node (lf 811059) (lf 137999044902938) (lf 811059) (lf 811059))) (node (node (lf 1187979) (lf 810733698323546123) (lf 720658408449245206) (lf 1187979)) (node (lf 1581233) (lf 117661435084876) (lf 1581233) (lf 1581233)) (node (lf 186922681647172) (lf 1144040757645852730) (lf 186922681647172) (lf 186922681647172)) (node (lf 1153058959936684220) (lf 16845832272) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1237015) (lf 1035927978913873974) (lf 93465468026916) (lf 1237015)) (node (lf 12953559197) (lf 8043744272225569259548) (lf 12953559197) (lf 12953559197)) (node (lf 14832738461) (lf 8265123241897275113548) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 675614716265152520) (lf 3326231) (lf 3326231))) (node (node (lf 6375858207) (lf 1144030862041055243) (lf 1071978769453793374) (lf 6375858207)) (node (lf 55530505183301) (lf 9150548925446248644652) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 138001058430984) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 882780299124572168) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122439) (lf 10469212171) (lf 5682272796012252938260) (lf 1122439)) (node (lf 24741897609229) (lf 112162266251316) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 9371954895824997842998) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 138000520839204) (lf 1859763) (lf 1859763))) (node (node (lf 3288473609) (lf 1026906483658555403) (lf 999881586957139990) (lf 3288473609)) (node (lf 1482805) (lf 14362165334) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672278) (lf 7896161332227578953792) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105599) (lf 1130534361507938372) (lf 2105599) (lf 2105599))) (node (node (lf 50031738724379) (lf 119856096297018) (lf 909828290939273254) (lf 50031738724379)) (node (lf 96114251527134608856825886) (lf 810742498040643628) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123710025162959) (lf 8412697198885266473044) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195173) (lf 720650711867850760) (lf 3195173) (lf 3195173))) (node (node (lf 123158188531856) (lf 1026940568519524363) (lf 107759119499332) (lf 123158188531856)) (node (lf 125907840344261) (lf 900818886352912436) (lf 125907840344261) (lf 125907840344261)) (node (lf 135255434215590) (lf 1130494775330652172) (lf 135255434215590) (lf 135255434215590)) (node (lf 3391829) (lf 5903624713299868942348) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286731) (lf 3440993) (lf 6272586616372495335436) (lf 286731)) (node (lf 56628540137507) (lf 126453166194790) (lf 56628540137507) (lf 56628540137507)) (node (lf 98531217821735768226848774) (lf 9371972909123995729972) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 827469) (lf 134700107366420) (lf 827469) (lf 827469))) (node (node (lf 1663115) (lf 13691347020) (lf 765693303332306964) (lf 1663115)) (node (lf 4228243495) (lf 12885426234) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 981894675969933370) (lf 16040714443) (lf 16040714443)) (node (lf 16712130775) (lf 137999850012710) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403094675) (lf 1116987273641295883) (lf 87965628137504) (lf 10403094675)) (node (lf 101717107859607) (lf 16643981418) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354475983048) (lf 1116998268758081600) (lf 136354475983048) (lf 136354475983048)) (node (lf 3514795) (lf 5903588682303826657288) (lf 3514795) (lf 3514795))) (node (node (lf 1279039888305586188) (lf 105560230330379) (lf 855777394668585002) (lf 1279039888305586188)) (node (lf 141300197744825) (lf 7896071249239915102252) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101304993) (lf 1035947768177016922) (lf 15101304993) (lf 15101304993)) (node (lf 3359031) (lf 6494019600652427411464) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335435) (lf 3342703) (lf 76972793561100) (lf 1335435)) (node (lf 12416508041) (lf 116558702215196) (lf 12416508041) (lf 12416508041)) (node (lf 13490495625) (lf 7896071254737473241142) (lf 13490495625) (lf 13490495625)) (node (lf 140203773452495) (lf 1130491477735243802) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 112711552966797) (lf 15436144742) (lf 909808493555925012) (lf 112711552966797)) (node (lf 11215908654132681342992) (lf 126456722931776) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839151123) (lf 1026940568519524410) (lf 5839151123) (lf 5839151123)) (node (lf 1153058410315284664) (lf 1130507971886301232) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 117108525670547) (lf 1116991671687872523) (lf 882793492593016864) (lf 117108525670547)) (node (lf 12953526453) (lf 1116978477548388380) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956933029609626) (lf 9371954905720602493000) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244303) (lf 666607517010395144) (lf 3244303) (lf 3244303))) (node (node (lf 8117414157133615939724) (lf 963882479503720524) (lf 1071961177267748926) (lf 8117414157133615939724)) (node (lf 5570617411) (lf 8412634126500250615852) (lf 5570617411) (lf 5570617411)) (node (lf 1035953273856082082) (lf 1144050653250650218) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3440961) (lf 999900281473581064) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 101164465848332) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 117659287601196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 927853687049044106) (lf 8412670160794827784246) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056437) (lf 1130496975696117792) (lf 2056437) (lf 2056437))) (node (node (lf 1433739) (lf 864776894657298443) (lf 8191102048734865047574) (lf 1433739)) (node (lf 3691421747) (lf 13691076684) (lf 3691421747) (lf 3691421747)) (node (lf 14295916741) (lf 7527172407557188288576) (lf 14295916741) (lf 14295916741)) (node (lf 1720444884563640382) (lf 134706147819630) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10256777031044682629126) (lf 1116992772475125814) (lf 104460584468516) (lf 10256777031044682629126)) (node (lf 864795044384964764) (lf 8412697168098940895260) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 53332690034767) (lf 9371927886321861476428) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277083) (lf 6125012661583527231496) (lf 3277083) (lf 3277083))) (node (node (lf 53330676293649) (lf 1008923973604081750) (lf 8191237178713918963774) (lf 53330676293649)) (node (lf 55531042021381) (lf 8486511174787770613804) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029808365639) (lf 137997836664840) (lf 61029808365639) (lf 61029808365639)) (node (lf 3490121) (lf 74772159971336) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1188959098322862084) (lf 11543863340) (lf 675621314945531924) (lf 1188959098322862084)) (node (lf 3020201997) (lf 123157382692916) (lf 3020201997) (lf 3020201997)) (node (lf 112713499443340) (lf 9371981917422762115126) (lf 112713499443340) (lf 112713499443340)) (node (lf 2007269) (lf 16442245156) (lf 2007269) (lf 2007269))) (node (node (lf 5436219409) (lf 85769020735499) (lf 999881587628425238) (lf 5436219409)) (node (lf 101716973740181) (lf 126458467762266) (lf 101716973740181) (lf 101716973740181)) (node (lf 16577650839) (lf 8043744292016778559552) (lf 16577650839) (lf 16577650839)) (node (lf 17249018081) (lf 138003608223814) (lf 17249018081) (lf 17249018081))) (node (node (lf 85231410240267290920763402) (lf 126453166161978) (lf 1071957877524906022) (lf 85231410240267290920763402)) (node (lf 140200551833775) (lf 7527091331768779194412) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202699612367) (lf 1117009263874359380) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260711) (lf 720650714149552136) (lf 3260711) (lf 3260711))) (node (node (lf 6644080675) (lf 1117012563684425818) (lf 122052099571782) (lf 6644080675)) (node (lf 125907571875973) (lf 8043645206227906461748) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273498697) (lf 1130507969470382092) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539285) (lf 6493920523659648335884) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548899) (lf 3457383) (lf 693631313126834188) (lf 548899)) (node (lf 10847144912192639614982) (lf 136348770959466) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259987013) (lf 918834384642457654) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 137998775910422) (lf 1957999) (lf 1957999))) (node (node (lf 80999653353768227677749252) (lf 14362402902) (lf 828753600833699860) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 15033172026) (lf 11879702695) (lf 11879702695)) (node (lf 53331750395977) (lf 1035940071326974010) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783927) (lf 1130500274902138922) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013723795) (lf 98965106671668) (lf 747685503771656224) (lf 12013723795)) (node (lf 135801968320663) (lf 7527046286976412385308) (lf 135801968320663) (lf 135801968320663)) (node (lf 1558297154224275530) (lf 9150503904843137646664) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211529) (lf 630578719320277000) (lf 3211529) (lf 3211529))) (node (node (lf 86322065875085) (lf 1144019866924613643) (lf 93465468256298) (lf 86322065875085)) (node (lf 106115557105825) (lf 864785693569187884) (lf 106115557105825) (lf 106115557105825)) (node (lf 6913040483) (lf 9372063002007264231514) (lf 6913040483) (lf 6913040483)) (node (lf 3522871) (lf 765686708141637640) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597603) (lf 3424627) (lf 7010528436916257636364) (lf 1597603)) (node (lf 11812520072) (lf 125354795368476) (lf 11812520072) (lf 11812520072)) (node (lf 58829979623499) (lf 8486367065097252634678) (lf 58829979623499) (lf 58829979623499)) (node (lf 17181819056) (lf 1130500273828397082) (lf 17181819056) (lf 17181819056))) (node (node (lf 7527046286980976582794) (lf 868363) (lf 81370840432660) (lf 7527046286980976582794)) (node (lf 11879702701) (lf 112163608428616) (lf 11879702701) (lf 11879702701)) (node (lf 14295916691) (lf 1026943867054456890) (lf 14295916691) (lf 14295916691)) (node (lf 2056413) (lf 1130525564072607792) (lf 2056413) (lf 2056413))) (node (node (lf 117110136348821) (lf 100059450884107) (lf 999887084515278880) (lf 117110136348821)) (node (lf 34638576115755) (lf 9150449837458353291292) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832853205) (lf 8486457149184428113996) (lf 14832853205) (lf 14832853205)) (node (lf 3178773) (lf 5682272789415183171592) (lf 3178773) (lf 3178773))) (node (node (lf 2214846487) (lf 1117004865827602443) (lf 12348686406) (lf 2214846487)) (node (lf 14161584323) (lf 9371864818334892130348) (lf 14161584323) (lf 14161584323)) (node (lf 55531981545509) (lf 1130488177992351752) (lf 55531981545509) (lf 55531981545509)) (node (lf 3178821) (lf 855758700689211400) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000375941) (lf 3441023) (lf 909804095509413900) (lf 10000375941)) (node (lf 783720904639398026) (lf 126455380754476) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1679437) (lf 9371900852629469298742) (lf 1679437) (lf 1679437)) (node (lf 2056439) (lf 1130514567882424352) (lf 2056439) (lf 2056439))) (node (node (lf 1695919) (lf 954848892238331932) (lf 101165136740374) (lf 1695919)) (node (lf 3959840803) (lf 123159530176596) (lf 3959840803) (lf 3959840803)) (node (lf 14295802005) (lf 900825485704495168) (lf 14295802005) (lf 14295802005)) (node (lf 140204310388927) (lf 138001460625470) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 118209782145171) (lf 105557411708939) (lf 6979895332) (lf 118209782145171)) (node (lf 69823350956091) (lf 1008892085552283676) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451415) (lf 1026932872340865100) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473693) (lf 7231817306008113594376) (lf 3473693) (lf 3473693))) (node (node (lf 106113677893777) (lf 117654858416139) (lf 104460584534078) (lf 106113677893777)) (node (lf 97926681115943860034904068) (lf 9150611975841031946284) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108203214782563847118798918) (lf 134699302060040) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260747) (lf 8191264170624869285896) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1188989885118226438) (lf 12080734260) (lf 828747003763834900) (lf 1188989885118226438)) (node (lf 96768634470540) (lf 136351522422836) (lf 96768634470540) (lf 96768634470540)) (node (lf 1695823) (lf 900825483422728250) (lf 1695823) (lf 1695823)) (node (lf 8523817079) (lf 138003608223780) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805715081) (lf 1144000075715018763) (lf 7010483408616565243930) (lf 10805715081)) (node (lf 1098979476296319124) (lf 125359358771296) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16711868629) (lf 8486484164185122619456) (lf 16711868629) (lf 16711868629)) (node (lf 17248821441) (lf 138002265931850) (lf 17248821441) (lf 17248821441))) (node (node (lf 85772310036618) (lf 136348770959418) (lf 91266445000742) (lf 85772310036618)) (node (lf 1144019871287656622) (lf 8486322023603420708908) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1144037465621479630) (lf 981902373625217110) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3195179) (lf 999873890375467016) (lf 3195179) (lf 3195179))) (node (node (lf 11476983971) (lf 1026943867054456843) (lf 999910174259544138) (lf 11476983971)) (node (lf 125908377182341) (lf 8412616116499787612212) (lf 125908377182341) (lf 125908377182341)) (node (lf 1621353597059760200) (lf 1130525561656688652) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3359067) (lf 666609715362562060) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3391851) (lf 6272613637970259607564) (lf 1204357)) (node (lf 15503515811) (lf 1144050654123114616) (lf 15503515811) (lf 15503515811)) (node (lf 57729259986953) (lf 1008906378532044854) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826438291503) (lf 138001058545686) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 81000834017453136196747268) (lf 14630871130) (lf 7010555462912068419604) (lf 81000834017453136196747268)) (node (lf 12819226795) (lf 16643981370) (lf 12819226795) (lf 12819226795)) (node (lf 12396644407632502292496) (lf 116555346772026) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 9372063017957162926262) (lf 138000118366250) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 7748434236364146507923) (lf 918833285130780683) (lf 882806692772347936) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 774704904928591900) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765570287405265141786) (lf 8265105225299742343240) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326217) (lf 5534689829625983565832) (lf 3326217) (lf 3326217))) (node (node (lf 103914654638229) (lf 963880280480464968) (lf 882802289357127728) (lf 103914654638229)) (node (lf 9445602264933595545776) (lf 8043681230626878980140) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6913024067) (lf 9371972933313251541088) (lf 6913024067) (lf 6913024067)) (node (lf 3473723) (lf 765686710423339016) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409359877) (lf 3408249) (lf 765688909446594572) (lf 1409359877)) (node (lf 1400875) (lf 139648446742556) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 900819988146356278) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974947) (lf 137999044624410) (lf 974947) (lf 974947))) (node (node (lf 385055) (lf 17046757502) (lf 7010456384819777716246) (lf 385055)) (node (lf 12953460909) (lf 13422641224) (lf 12953460909) (lf 12953460909)) (node (lf 14698569923) (lf 125351439925306) (lf 14698569923) (lf 14698569923)) (node (lf 2105533) (lf 16845832262) (lf 2105533) (lf 2105533))) (node (node (lf 954862087519248530) (lf 900819990092513334) (lf 87967910199328) (lf 954862087519248530)) (node (lf 1414164371814563866) (lf 9150503880653881835548) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101305037) (lf 8412679180088710447180) (lf 15101305037) (lf 15101305037)) (node (lf 3211543) (lf 7010438362724686807048) (lf 3211543) (lf 3211543))) (node (node (lf 4228112411) (lf 1026937269984591883) (lf 111063023288394) (lf 4228112411)) (node (lf 1017928978064244931) (lf 9371900847131911159852) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 6778560549) (lf 1130494775062216712) (lf 6778560549) (lf 6778560549)) (node (lf 3162439) (lf 855758702970912776) (lf 3162439) (lf 3162439)))) (node (node (node (lf 73735) (lf 100064618266635) (lf 8191264172823892541452) (lf 73735)) (node (lf 1417261) (lf 100067638165556) (lf 1417261) (lf 1417261)) (node (lf 5436448837) (lf 9150566945342316298294) (lf 5436448837) (lf 5436448837)) (node (lf 2056419) (lf 137999447556128) (lf 2056419) (lf 2056419))) (node (node (lf 2214731789) (lf 981870489734168604) (lf 8191210135125922136086) (lf 2214731789)) (node (lf 12148170899) (lf 139652204838996) (lf 12148170899) (lf 12148170899)) (node (lf 47834326425623) (lf 8412634137495366893632) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445881521099734106302) (lf 134703328313412) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 117659959222406) (lf 112155286781963) (lf 828759099599880230) (lf 117659959222406)) (node (lf 34638576148527) (lf 7379508371979579588652) (lf 34638576148527) (lf 34638576148527)) (node (lf 105785658228184424395685918) (lf 9371981929517390020684) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211553) (lf 8191047997842755108872) (lf 3211553) (lf 3211553))) (node (node (lf 105563922071696) (lf 1144031961552699403) (lf 107757508804676) (lf 105563922071696)) (node (lf 117111747289283) (lf 1144008871808679980) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941351) (lf 1130484879725854732) (lf 135805726941351) (lf 135805726941351)) (node (lf 3211601) (lf 999873891047030792) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1138699) (lf 475147) (lf 6125039689778361270292) (lf 1138699)) (node (lf 1433647) (lf 116560447045686) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 981890277923356730) (lf 7449747535) (lf 7449747535)) (node (lf 8523800679) (lf 1130500274633703462) (lf 8523800679) (lf 8523800679))) (node (node (lf 1204243) (lf 94567328596012) (lf 828753601236353050) (lf 1204243)) (node (lf 30239992635415) (lf 139653010145376) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101239497) (lf 9150593972437638709312) (lf 15101239497) (lf 15101239497)) (node (lf 3219847) (lf 16442523728) (lf 3219847) (lf 3219847))) (node (node (lf 1286173) (lf 900825487650652224) (lf 7453277332776530870314) (lf 1286173)) (node (lf 175926223028272) (lf 918828887084318764) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332689952801) (lf 9371972927815693402198) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211569) (lf 7010510420318724866056) (lf 3211569) (lf 3211569))) (node (node (lf 15235113123) (lf 1144037459110920203) (lf 1071978764487688286) (lf 15235113123)) (node (lf 8412670170696942895236) (lf 8412634130898297126964) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449960491) (lf 1130491477332590612) (lf 7449960491) (lf 7449960491)) (node (lf 3539291) (lf 666609717644263436) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 286725) (lf 3342687) (lf 675616914617319436) (lf 286725)) (node (lf 10773132750418740527108) (lf 1117018059967332363) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56630687899719) (lf 8412697181293080428596) (lf 56630687899719) (lf 56630687899719)) (node (lf 876645) (lf 1130507970007253012) (lf 876645) (lf 876645))) (node (node (lf 1155211) (lf 13422878792) (lf 7453205263087864905748) (lf 1155211)) (node (lf 3154468903) (lf 12214681654) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 1116998268757737530) (lf 7449731143) (lf 7449731143)) (node (lf 7986667575) (lf 137999849930790) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812127763) (lf 981879286095626284) (lf 84667764621338) (lf 1812127763)) (node (lf 93696104730988573316399126) (lf 15435907174) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123159665344712) (lf 9371972915721065496640) (lf 123159665344712) (lf 123159665344712)) (node (lf 3326211) (lf 5460866824533992112136) (lf 3326211) (lf 3326211))) (node (node (lf 1279039888305635348) (lf 1008911876090232843) (lf 1071957877793341482) (lf 1279039888305635348)) (node (lf 106115691421857) (lf 1144008871808286764) (lf 106115691421857) (lf 106115691421857)) (node (lf 15101321437) (lf 9150593986731289870426) (lf 15101321437) (lf 15101321437)) (node (lf 3391797) (lf 8191102041038283653128) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335431) (lf 3244399) (lf 8191075021639542636556) (lf 1335431)) (node (lf 8486322024707295297670) (lf 105563585773596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12101532530700077023300) (lf 7379562420672666271798) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040911023) (lf 1130525562327777302) (lf 16040911023) (lf 16040911023))) (node (node (lf 95118293049477) (lf 15301927012) (lf 101165002719252) (lf 95118293049477)) (node (lf 1450033) (lf 119859653066816) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 117654858416186) (lf 6107603027) (lf 6107603027)) (node (lf 25233924200) (lf 138000118644778) (lf 25233924200) (lf 25233924200))) (node (node (lf 10182836931262867980292) (lf 1026919677798285323) (lf 7231979448788838760480) (lf 10182836931262867980292)) (node (lf 12953526455) (lf 819740901202378780) (lf 12953526455) (lf 12953526455)) (node (lf 120410684874907) (lf 8265123239698251857992) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326221) (lf 6272559592575707807752) (lf 3326221) (lf 3326221))) (node (node (lf 6936696433977169445004) (lf 1117002668079775816) (lf 104465953325118) (lf 6936696433977169445004)) (node (lf 4765294659) (lf 7896125292435443646508) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 1144039658134257764) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 101164197134344) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3539321) (lf 855785093665898508) (lf 4630618117)) (node (lf 58827831894059) (lf 109962706092076) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410416455883) (lf 8486421108292781178934) (lf 120410416455883) (lf 120410416455883)) (node (lf 679987) (lf 1130534358689366042) (lf 679987) (lf 679987))) (node (node (lf 1187975) (lf 810733704162213916) (lf 720658410730946582) (lf 1187975)) (node (lf 1450129) (lf 123158993305676) (lf 1450129) (lf 1450129)) (node (lf 186922681647124) (lf 136347495776314) (lf 186922681647124) (lf 186922681647124)) (node (lf 2089087) (lf 138003608961118) (lf 2089087) (lf 2089087))) (node (node (lf 47832446984211) (lf 1035927979182309430) (lf 96761721258020) (lf 47832446984211)) (node (lf 12685058221) (lf 8486466129995403804700) (lf 12685058221) (lf 12685058221)) (node (lf 8265136760400524181660) (lf 8412697194487219961932) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3162395) (lf 8191029983444245594120) (lf 3162395) (lf 3162395))) (node (node (lf 1318945) (lf 981902375571374166) (lf 130854232637544) (lf 1318945)) (node (lf 55531042054213) (lf 8412697176895033917484) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616135) (lf 1130507969201946632) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342663) (lf 8191237149027105013768) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1237127) (lf 10470121500) (lf 5903633724897170210836) (lf 1237127)) (node (lf 3020251173) (lf 116560312827956) (lf 3020251173) (lf 3020251173)) (node (lf 121509793849485) (lf 1026920777712959542) (lf 121509793849485) (lf 121509793849485)) (node (lf 1728691) (lf 16443179044) (lf 1728691) (lf 1728691))) (node (node (lf 5435957257) (lf 1026906486276390940) (lf 82470351978518) (lf 5435957257)) (node (lf 169328347856932) (lf 139652339056726) (lf 169328347856932) (lf 169328347856932)) (node (lf 14967038163) (lf 8043735284817523802176) (lf 14967038163) (lf 14967038163)) (node (lf 17249067233) (lf 138002265882694) (lf 17249067233) (lf 17249067233))) (node (node (lf 50029859659795) (lf 123154631229498) (lf 101166210482214) (lf 50029859659795)) (node (lf 96114251527134608588390430) (lf 819749694074175532) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202833862871) (lf 8486529211176512684116) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162407) (lf 7453205256490795139080) (lf 3162407) (lf 3162407))) (node (node (lf 1335331) (lf 1035947770123173978) (lf 111056043720774) (lf 1335331)) (node (lf 112713432342661) (lf 981883680853540916) (lf 112713432342661) (lf 112713432342661)) (node (lf 135255904018598) (lf 1130496974353940492) (lf 135255904018598) (lf 135255904018598)) (node (lf 3424597) (lf 666609713080860684) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548875) (lf 3490145) (lf 6493947545257412608012) (lf 548875)) (node (lf 56628540203047) (lf 1117019160754192486) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821735768159698950) (lf 1144013269855191092) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 827437) (lf 137998642249748) (lf 827437) (lf 827437))) (node (node (lf 1155085) (lf 14228185172) (lf 81368558370836) (lf 1155085)) (node (lf 7449468967) (lf 13422362682) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 109958276907066) (lf 16040845519) (lf 16040845519)) (node (lf 16712130743) (lf 1130525563401519142) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013707411) (lf 1116987274916986924) (lf 87967909838880) (lf 12013707411)) (node (lf 105015642841239) (lf 17046683754) (lf 105015642841239) (lf 105015642841239)) (node (lf 136354475966664) (lf 1144019866924957760) (lf 136354475966664) (lf 136354475966664)) (node (lf 3547567) (lf 6124949611188743929864) (lf 3547567) (lf 3547567))) (node (node (lf 88521223397525) (lf 105562445267008) (lf 8781505956480817807402) (lf 88521223397525)) (node (lf 106115691323553) (lf 8043645201829859950636) (lf 106115691323553) (lf 106115691323553)) (node (lf 17248821409) (lf 9371981937213971415130) (lf 17248821409) (lf 17248821409)) (node (lf 3408183) (lf 828755799051681800) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597579) (lf 3482023) (lf 6272640659568023879692) (lf 1597579)) (node (lf 12416589961) (lf 117658213859356) (lf 12416589961) (lf 12416589961)) (node (lf 13490487432) (lf 8043645207327418089526) (lf 13490487432) (lf 13490487432)) (node (lf 1144045712428351662) (lf 137999044345882) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 6346382602072256233604) (lf 15435874315) (lf 81369229738004) (lf 6346382602072256233604)) (node (lf 1369121227842879504) (lf 12885770304) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430150867) (lf 1035947767908483130) (lf 14430150867) (lf 14430150867)) (node (lf 2089211) (lf 138000521019440) (lf 2089211) (lf 2089211))) (node (node (lf 117110136283283) (lf 1144013270459334708) (lf 882793494874718240) (lf 117110136283283)) (node (lf 16711622837) (lf 8043645193033766928412) (lf 16711622837) (lf 16711622837)) (node (lf 9224362949183415074970) (lf 1026930673317609544) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260687) (lf 8191020976244990836744) (lf 3260687) (lf 3260687))) (node (node (lf 8117414155484147122316) (lf 981896874993221643) (lf 107764488126532) (lf 8117414155484147122316)) (node (lf 6644359235) (lf 8486421102795223040044) (lf 6644359235) (lf 6644359235)) (node (lf 1876069) (lf 1130480481410842632) (lf 1876069) (lf 1876069)) (node (lf 3506497) (lf 101164197412872) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9463472261) (lf 3359103) (lf 1071957875780075532) (lf 9463472261)) (node (lf 90068884532267570048622602) (lf 119858310889516) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 981897982156300426) (lf 8486457137089800208438) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007267) (lf 138001058627616) (lf 2007267) (lf 2007267))) (node (node (lf 1695883) (lf 864776899690758172) (lf 6494019608349008805910) (lf 1695883)) (node (lf 3959857203) (lf 136353133035596) (lf 3959857203) (lf 3959857203)) (node (lf 117112149942421) (lf 7822320312737077985344) (lf 117112149942421) (lf 117112149942421)) (node (lf 1720444884563509310) (lf 1130511271360757822) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10256777044238822162438) (lf 1144014369970962486) (lf 107757508788260) (lf 10256777044238822162438)) (node (lf 1564735) (lf 8486484144393913319452) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 8412724216084984234060) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293467) (lf 6272586614173472079880) (lf 3293467) (lf 3293467))) (node (node (lf 10625612834976808796176) (lf 1026938371845161046) (lf 882809987549134910) (lf 10625612834976808796176)) (node (lf 97926090784102505085681668) (lf 1008900881645305900) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029808365607) (lf 1130514566271811592) (lf 61029808365607) (lf 61029808365607)) (node (lf 3162443) (lf 999873890375745544) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740205138888510980100) (lf 12080021511) (lf 693635708891643924) (lf 9740205138888510980100)) (node (lf 97318390292621) (lf 125356405981236) (lf 97318390292621) (lf 97318390292621)) (node (lf 120960038027404) (lf 1116992771199942710) (lf 120960038027404) (lf 120960038027404)) (node (lf 2007253) (lf 16844898340) (lf 2007253) (lf 2007253))) (node (node (lf 9731940489) (lf 85771235967004) (lf 6125039693076896153626) (lf 9731940489)) (node (lf 103916265447573) (lf 14630600794) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108007568553951382) (lf 8412679173491640680512) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249018049) (lf 16442523718) (lf 17249018049) (lf 17249018049))) (node (node (lf 85232590831888008332066826) (lf 7114014731) (lf 882796791127900198) (lf 85232590831888008332066826)) (node (lf 105565935550638) (lf 7822239236948668891180) (lf 105565935550638) (lf 105565935550638)) (node (lf 140202699579599) (lf 1144030862041235540) (lf 140202699579599) (lf 140202699579599)) (node (lf 3309863) (lf 747672307484622856) (lf 3309863) (lf 3309863))) (node (node (lf 2886000675) (lf 1144034161180262490) (lf 6979977286) (lf 2886000675)) (node (lf 125908377247941) (lf 8412580087702768582708) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500755017) (lf 137998105100300) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359063) (lf 828743704692031500) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228009) (lf 7453178237092054122508) (lf 77978150488493595035746308)) (node (lf 10847144912193109417990) (lf 139647037456490) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 40136939708425) (lf 954863182198292534) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324327) (lf 1130494776001740822) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81000833945388945089052676) (lf 14362435670) (lf 747678907372978196) (lf 81000833945388945089052676)) (node (lf 12819243183) (lf 15301640250) (lf 12819243183) (lf 12819243183)) (node (lf 53331750363153) (lf 112157300195386) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577781975) (lf 138001058709546) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 98959939239947) (lf 747685506053357600) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 7895981168451274506268) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224275482) (lf 9371864833728054919240) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227913) (lf 7453115184498247565320) (lf 3227913) (lf 3227913))) (node (node (lf 103914386186381) (lf 1144019867797536832) (lf 101166881488944) (lf 103914386186381)) (node (lf 106115288670369) (lf 9371810775139363586092) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181475939) (lf 8486529217773582450784) (lf 7181475939) (lf 7181475939)) (node (lf 3359035) (lf 7453250292487068925960) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3506547) (lf 765688907164893196) (lf 7158066364012550996100)) (node (lf 12349390984) (lf 126454307012636) (lf 12349390984) (lf 12349390984)) (node (lf 58829174300739) (lf 864791191127326774) (lf 58829174300739) (lf 58829174300739)) (node (lf 1949872) (lf 138001058578458) (lf 1949872) (lf 1949872))) (node (node (lf 253969) (lf 1138794) (lf 999880488116797460) (lf 253969)) (node (lf 12953460911) (lf 116561655005256) (lf 12953460911) (lf 12953460911)) (node (lf 14698602707) (lf 123152416636986) (lf 14698602707) (lf 14698602707)) (node (lf 2056381) (lf 134702926594110) (lf 2056381) (lf 2056381))) (node (node (lf 117110136283269) (lf 100064886734902) (lf 87967910117408) (lf 117110136283269)) (node (lf 34638576050203) (lf 7896107269240841109532) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853197) (lf 954875278302806092) (lf 14832853197) (lf 14832853197)) (node (lf 3195157) (lf 6124994647185017716744) (lf 3195157) (lf 3195157))) (node (node (lf 4228128799) (lf 1117004867103031372) (lf 122058139484230) (lf 4228128799)) (node (lf 15235326147) (lf 8412670155297269645356) (lf 15235326147) (lf 15235326147)) (node (lf 7047258181) (lf 1130491476527284232) (lf 7047258181) (lf 7047258181)) (node (lf 3195205) (lf 7453340364479616499720) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221601413) (lf 3506559) (lf 76971183226892) (lf 13221601413)) (node (lf 95669055742090) (lf 11543593004) (lf 95669055742090) (lf 95669055742090)) (node (lf 44535388921925) (lf 8043744286519220420662) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023651) (lf 137999447359520) (lf 2023651) (lf 2023651))) (node (node (lf 927837190414745734) (lf 963856091224653852) (lf 999900282413105174) (lf 927837190414745734)) (node (lf 3959840787) (lf 125358553464916) (lf 3959840787) (lf 3959840787)) (node (lf 9003002017000365523092) (lf 9371846814931498893376) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310257855) (lf 1130525565012131902) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 100065692762246) (lf 105562444922938) (lf 122052770775076) (lf 100065692762246)) (node (lf 35738356211759) (lf 1026906484061798428) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825364418639) (lf 9150611993433217990732) (lf 69825364418639) (lf 69825364418639)) (node (lf 3490077) (lf 693629114103578632) (lf 3490077) (lf 3490077))) (node (node (lf 123705863938193) (lf 1117010364392734806) (lf 999903577189777470) (lf 123705863938193)) (node (lf 112713432342723) (lf 9371972904725949218860) (lf 112713432342723) (lf 112713432342723)) (node (lf 108203214782563847118798886) (lf 137997836943368) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293515) (lf 909801898499457032) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13490004101) (lf 12214919222) (lf 7010456383720266088468) (lf 13490004101)) (node (lf 846773498580123788) (lf 139650057355316) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5436465227) (lf 918839882200645690) (lf 5436465227) (lf 5436465227)) (node (lf 8121147495) (lf 16442523684) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456905) (lf 1144000076588236828) (lf 720660607472500762) (lf 11879456905)) (node (lf 1098981675319574676) (lf 126458870415456) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 15101255881) (lf 981890278997311552) (lf 15101255881) (lf 15101255881)) (node (lf 3162371) (lf 1130525565817438282) (lf 3162371) (lf 3162371))) (node (node (lf 119857237680266) (lf 139647037456442) (lf 91266445082662) (lf 119857237680266)) (node (lf 139650796011694) (lf 819749697295401004) (lf 139650796011694) (lf 139650796011694)) (node (lf 1144037465621446862) (lf 9371927891819419615318) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3309867) (lf 74773770305544) (lf 3309867) (lf 3309867))) (node (node (lf 12013854883) (lf 123152416636939) (lf 111057654382666) (lf 12013854883)) (node (lf 8412670172896167502018) (lf 900818888634728500) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1621361843598311496) (lf 134699570495500) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3391835) (lf 7453151215494289850380) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3441003) (lf 828750301761896460) (lf 1335429)) (node (lf 12282355879) (lf 94568469331996) (lf 12282355879) (lf 12282355879)) (node (lf 57729796874309) (lf 1026920777309962294) (lf 57729796874309) (lf 57729796874309)) (node (lf 13503516619794991923246) (lf 1130507970141470742) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112709673787525) (lf 15033491552) (lf 792714903646765076) (lf 112709673787525)) (node (lf 16040452267) (lf 17046683706) (lf 16040452267) (lf 16040452267)) (node (lf 12396644407632502259728) (lf 1144030862041055290) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2039929) (lf 1130514568553513002) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 918833289358835764) (lf 101165807747104) (lf 1220629)) (node (lf 9076653869361651826838) (lf 8043591149838238384156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610379350219) (lf 8412679177889687191624) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178765) (lf 5682263782215928414216) (lf 3178765) (lf 3178765))) (node (node (lf 103914654638221) (lf 1026930675263766600) (lf 96762392526896) (lf 103914654638221)) (node (lf 9445602264933595545760) (lf 8412616112101741101100) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6913024035) (lf 1117015860944126048) (lf 6913024035) (lf 6913024035)) (node (lf 3506491) (lf 7010555456314998652936) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483101701) (lf 3424633) (lf 8781415867995595816972) (lf 2483101701)) (node (lf 32438747504683) (lf 98967589650476) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291179273090748661770) (lf 9371846809433940754486) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974931) (lf 1130514567479771162) (lf 974931) (lf 974931))) (node (node (lf 647199) (lf 17046683659) (lf 8191048005539336503318) (lf 647199)) (node (lf 1450157) (lf 136352864600136) (lf 1450157) (lf 1450157)) (node (lf 14698569875) (lf 1117018059967332410) (lf 14698569875) (lf 14698569875)) (node (lf 2007261) (lf 134703731900490) (lf 2007261) (lf 2007261))) (node (node (lf 954862087049461892) (lf 954863185621057590) (lf 999887085186564128) (lf 954862087049461892)) (node (lf 1414162721943142426) (lf 8412670146501176623132) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101304989) (lf 8486466156383682871372) (lf 15101304989) (lf 15101304989)) (node (lf 3227927) (lf 7231799291609604079624) (lf 3227927) (lf 3227927))) (node (node (lf 6375596059) (lf 116555346771979) (lf 122058139484240) (lf 6375596059)) (node (lf 1613893) (lf 8412679162496524402732) (lf 1613893) (lf 1613893)) (node (lf 134155788370116) (lf 1130496974085505032) (lf 134155788370116) (lf 134155788370116)) (node (lf 3211591) (lf 8781505937789120135176) (lf 3211591) (lf 3211591)))) (node (node (node (lf 188423) (lf 117656804573195) (lf 909804097522712588) (lf 188423)) (node (lf 26941055131685) (lf 12080070708) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 9371927874227233570870) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056403) (lf 134701314785316) (lf 2056403) (lf 2056403))) (node (node (lf 3288473613) (lf 981870486713761803) (lf 882787995034877974) (lf 3288473613)) (node (lf 12282388643) (lf 119861129461846) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 8486421113790339317824) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445881521099733975230) (lf 138001863196740) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1269787) (lf 117656804573242) (lf 855785095410728998) (lf 1269787)) (node (lf 69823216705591) (lf 7527082324569524437036) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658223678075989245982) (lf 1117004865827848268) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244321) (lf 693629116385280008) (lf 3244321) (lf 3244321))) (node (node (lf 123156108116112) (lf 1144031962425442390) (lf 999906875724578884) (lf 123156108116112)) (node (lf 125907840311491) (lf 9372062976718496792620) (lf 125907840311491) (lf 125907840311491)) (node (lf 135255904018658) (lf 1130485979237498892) (lf 135255904018658) (lf 135255904018658)) (node (lf 3244369) (lf 8781650052977196253192) (lf 3244369) (lf 3244369)))) (node (node (node (lf 106507) (lf 1138746) (lf 6272613642368306118676) (lf 106507)) (node (lf 3288719403) (lf 117659958689846) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 1008911876090232890) (lf 5302214727) (lf 5302214727)) (node (lf 8523800663) (lf 134702523793446) (lf 8523800663) (lf 8523800663))) (node (node (lf 1543675923) (lf 864785695783780396) (lf 8191102050933888303130) (lf 1543675923)) (node (lf 34638307581975) (lf 126459138850916) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711950549) (lf 9371954901322555981888) (lf 16711950549) (lf 16711950549)) (node (lf 3227907) (lf 16845176912) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236565) (lf 954868679756480523) (lf 792726999885283370) (lf 18143888236565)) (node (lf 175926223028256) (lf 981879282807029804) (lf 175926223028256) (lf 175926223028256)) (node (lf 193520556818512) (lf 1035945569153761366) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244337) (lf 7231871349203642138632) (lf 3244337) (lf 3244337))) (node (node (lf 1017911383730471075) (lf 1144037459983581280) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 8412670172895966150788) (lf 918833287144243252) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181262891) (lf 1130494775867523092) (lf 7181262891) (lf 7181262891)) (node (lf 3211615) (lf 8781316788803793485836) (lf 3211615) (lf 3211615)))))) (node (node (node (node (node (lf 548869) (lf 3375457) (lf 675616916899020812) (lf 548869)) (node (lf 10773348923200854310916) (lf 1117018061242564708) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98530627489893313900199942) (lf 9150566944242804670516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 876621) (lf 137998641971220) (lf 876621) (lf 876621))) (node (node (lf 1269899) (lf 13422911560) (lf 720657309608706068) (lf 1269899)) (node (lf 4228243499) (lf 136351656640566) (lf 4228243499) (lf 4228243499)) (node (lf 7449862223) (lf 954873077803057210) (lf 7449862223) (lf 7449862223)) (node (lf 17114800375) (lf 1130514568285077542) (lf 17114800375) (lf 17114800375))) (node (node (lf 5570224147) (lf 1035922481624170540) (lf 84669375234074) (lf 5570224147)) (node (lf 105015777091751) (lf 136354877866086) (lf 105015777091751) (lf 105015777091751)) (node (lf 136354475983060) (lf 1035933474525855808) (lf 136354475983060) (lf 136354475983060)) (node (lf 3350935) (lf 5534653800828964536328) (lf 3350935) (lf 3350935))) (node (node (lf 1279039888305635340) (lf 1026926274868150283) (lf 855777392386883626) (lf 1279039888305635340)) (node (lf 106115691389105) (lf 7527136367765052981292) (lf 106115691389105) (lf 106115691389105)) (node (lf 17248821471) (lf 9371954915616207143002) (lf 17248821471) (lf 17248821471)) (node (lf 3424565) (lf 747672311913824264) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597575) (lf 3285391) (lf 720652913172807692) (lf 1597575)) (node (lf 12416589991) (lf 109961632350236) (lf 12416589991) (lf 12416589991)) (node (lf 12101532526851584983048) (lf 7527136373262611120182) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 17114718415) (lf 137998776467478) (lf 17114718415) (lf 17114718415))) (node (node (lf 112710479093893) (lf 15301640203) (lf 855765298430066708) (lf 112710479093893)) (node (lf 35737416622125) (lf 123158187999296) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107619411) (lf 1144031961552699450) (lf 6107619411) (lf 6107619411)) (node (lf 16712130745) (lf 1130534359763107882) (lf 16712130745) (lf 16712130745))) (node (node (lf 10182981046450943836164) (lf 1035926879402246196) (lf 855771894828744736) (lf 10182981046450943836164)) (node (lf 136902151184567) (lf 9150404801462079504412) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029675210) (lf 9150566955237920948296) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162383) (lf 666607516339306504) (lf 3162383) (lf 3162383))) (node (node (lf 8117288054694580748428) (lf 1144024265575612488) (lf 999903583229689918) (lf 8117288054694580748428)) (node (lf 5033730115) (lf 8043699245025388494892) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 1144040757645885542) (lf 15504007363) (lf 15504007363)) (node (lf 3375425) (lf 909828288926007304) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 101164465569804) (lf 2483200005)) (node (lf 58827831861283) (lf 112161729380396) (lf 58827831861283) (lf 58827831861283)) (node (lf 120410282221763) (lf 918834386655871030) (lf 120410282221763) (lf 120410282221763)) (node (lf 1666396739890462770) (lf 137999446999072) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433745) (lf 819740903148535836) (lf 82470351699990) (lf 1433745)) (node (lf 12953460881) (lf 125358016593996) (lf 12953460881) (lf 12953460881)) (node (lf 1531270608053633044) (lf 139646433312826) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 69826438225983) (lf 16443179112) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 47832447049751) (lf 100064618692662) (lf 96764002959396) (lf 47832447049751)) (node (lf 12685058205) (lf 963856089278496796) (lf 12685058205) (lf 12685058205)) (node (lf 1826911) (lf 981896876067078220) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 675614717875765256) (lf 3195163) (lf 3195163))) (node (node (lf 53330676293663) (lf 981902375839809622) (lf 882809985267433534) (lf 53330676293663)) (node (lf 55531042086981) (lf 981879283881033772) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616103) (lf 1130511267736879112) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424585) (lf 882780300735184904) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1368199) (lf 11543830572) (lf 675621312663830548) (lf 1368199)) (node (lf 26941055082509) (lf 117659824472116) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 9371972910223507357750) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224480056518695862450) (lf 16845832228) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288604689) (lf 1035913685531148316) (lf 909809595080851478) (lf 3288604689)) (node (lf 169328347856916) (lf 123159932829786) (lf 169328347856916) (lf 169328347856916)) (node (lf 16577716439) (lf 954868681233039424) (lf 16577716439) (lf 16577716439)) (node (lf 17249067201) (lf 16442327110) (lf 17249067201) (lf 17249067201))) (node (node (lf 50031738740763) (lf 125351036928011) (lf 999900283486847014) (lf 50031738740763)) (node (lf 140200686117047) (lf 7084369473998944649260) (lf 140200686117047) (lf 140200686117047)) (node (lf 140202833862863) (lf 1026937270387376212) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211559) (lf 720650712538939400) (lf 3211559) (lf 3211559))) (node (node (lf 2617548835) (lf 119853881704459) (lf 999910174259494982) (lf 2617548835)) (node (lf 125908377215173) (lf 1026919677798334516) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720846502) (lf 1130500272888872972) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3473749) (lf 6124985642184786214924) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 286739) (lf 3514795) (lf 828747003226963980) (lf 286739)) (node (lf 10846928735012479320070) (lf 136348502524010) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1646665) (lf 864791188308705334) (lf 1646665) (lf 1646665)) (node (lf 630829) (lf 1130488178931875862) (lf 630829) (lf 630829))) (node (node (lf 42333143932933) (lf 14227767307) (lf 81369229459476) (lf 42333143932933)) (node (lf 7449600047) (lf 13690830906) (lf 7449600047) (lf 7449600047)) (node (lf 130856783569098) (lf 1144024264971190330) (lf 130856783569098) (lf 130856783569098)) (node (lf 17114783975) (lf 134701315325990) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161191059) (lf 1144008871808172043) (lf 828753601639006240) (lf 14161191059)) (node (lf 105015642742935) (lf 139654620758136) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 9372062987713613070400) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 6272523563778688778248) (lf 3383707) (lf 3383707))) (node (node (lf 88521223397517) (lf 1116998268757737483) (lf 882798990822244394) (lf 88521223397517)) (node (lf 141300197744801) (lf 8412580083304722071596) (lf 141300197744801) (lf 141300197744801)) (node (lf 1153045214564941984) (lf 1117012562409242714) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3424567) (lf 7010528434717234380808) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335443) (lf 3359091) (lf 828753600296828940) (lf 1335443)) (node (lf 101166882275464) (lf 119857237147676) (lf 101166882275464) (lf 101166882275464)) (node (lf 1663051) (lf 8265006136212335362102) (lf 1663051) (lf 1663051)) (node (lf 17248936113) (lf 1130494776270176282) (lf 17248936113) (lf 17248936113))) (node (node (lf 7526974222789667537028) (lf 15436177510) (lf 81370840350740) (lf 7526974222789667537028)) (node (lf 1369129474381430800) (lf 136352327729216) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14698586323) (lf 119853881704506) (lf 14698586323) (lf 14698586323)) (node (lf 2056411) (lf 1130514568956166192) (lf 2056411) (lf 2056411))) (node (node (lf 99516339626117) (lf 1144013269854748683) (lf 909815090625691680) (lf 99516339626117)) (node (lf 16711688377) (lf 8412580074508629049372) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956382669815962) (lf 1117002666804592712) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293455) (lf 666607518621007880) (lf 3293455) (lf 3293455))) (node (node (lf 8117414157133615890572) (lf 981896878281670732) (lf 107764488208452) (lf 8117414157133615890572)) (node (lf 6644392003) (lf 918828889097732140) (lf 6644392003) (lf 6644392003)) (node (lf 6778806341) (lf 1130484879457419272) (lf 6778806341) (lf 6778806341)) (node (lf 3522881) (lf 1071957875511640072) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 8191210129628363997196) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 123156845821996) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 981896882577490058) (lf 954863183674900534) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007251) (lf 1130507970812559392) (lf 2007251) (lf 2007251))) (node (node (lf 1433735) (lf 918820095219302428) (lf 855785094336987158) (lf 1433735)) (node (lf 3959873587) (lf 117661971955796) (lf 3959873587) (lf 3959873587)) (node (lf 14832804037) (lf 7896107289032050409536) (lf 14832804037) (lf 14832804037)) (node (lf 141304358756543) (lf 138001460543550) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10256777044239291965446) (lf 1144014369366392843) (lf 5369282596) (lf 10256777044239291965446)) (node (lf 35738356244535) (lf 981870487788011548) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701911) (lf 1008918473831350348) (lf 69825498701911) (lf 69825498701911)) (node (lf 3375389) (lf 828747002958528520) (lf 3375389) (lf 3375389))) (node (node (lf 10625756950164884652048) (lf 1026938372113596502) (lf 104458973921342) (lf 10625756950164884652048)) (node (lf 97926681079912863791333380) (lf 8486529189186280128556) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 56631493189671) (lf 137997836746760) (lf 56631493189671) (lf 56631493189671)) (node (lf 3195211) (lf 74773770584072) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9740205138888510980100) (lf 12080701492) (lf 6125012668180596998164) (lf 9740205138888510980100)) (node (lf 103915728511117) (lf 126455917625396) (lf 103915728511117) (lf 103915728511117)) (node (lf 990904631520952460) (lf 1144014369366818870) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007221) (lf 138002265882660) (lf 2007221) (lf 2007221))) (node (node (lf 10805715085) (lf 1116978477548142603) (lf 6272613645666841002010) (lf 10805715085)) (node (lf 1098981675520925874) (lf 136354072559706) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 15101255893) (lf 9371909865326282195008) (lf 15101255893) (lf 15101255893)) (node (lf 2105569) (lf 16845176902) (lf 2105569) (lf 2105569))) (node (node (lf 85232590957989897410068490) (lf 9329000506) (lf 91264834388006) (lf 85232590957989897410068490)) (node (lf 139650863194294) (lf 8043600165833586163756) (lf 139650863194294) (lf 139650863194294)) (node (lf 1008928926708973774) (lf 8265123247394833252438) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3326247) (lf 74771488604168) (lf 3326247) (lf 3326247))) (node (node (lf 3422871587) (lf 1144034160575987723) (lf 122052770775110) (lf 3422871587)) (node (lf 117111747289221) (lf 864790091615698996) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500738633) (lf 1130514566540247052) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424599) (lf 7010429357724455305228) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 8191048000041778364428) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 139646433312779) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 963870381587251254) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826438324303) (lf 1130496975025029142) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 81000834017446539126980612) (lf 14630838362) (lf 747678908983590932) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 15435874362) (lf 16040468655) (lf 16040468655)) (node (lf 101553310987325458780586000) (lf 1144026463994478650) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577781943) (lf 1130507971483648042) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 864790088797028363) (lf 792721502327144480) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 8043555121041219354652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224209946) (lf 954873079279550536) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260681) (lf 8190984947447971807240) (lf 3260681) (lf 3260681))) (node (node (lf 121506572230797) (lf 918844284206678088) (lf 101166881570864) (lf 121506572230797)) (node (lf 141300197695649) (lf 7822320301741961707564) (lf 141300197695649) (lf 141300197695649)) (node (lf 6778806307) (lf 1026943867457142880) (lf 6778806307) (lf 6778806307)) (node (lf 3391803) (lf 765686708812726280) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1089541) (lf 3252619) (lf 7453250294686092181516) (lf 1089541)) (node (lf 101166882275464) (lf 10469851164) (lf 101166882275464) (lf 101166882275464)) (node (lf 58829979639883) (lf 9150449851752004452406) (lf 58829979639883) (lf 58829979639883)) (node (lf 17181819056) (lf 1130507970409906202) (lf 17181819056) (lf 17181819056))) (node (node (lf 647185) (lf 16644104312) (lf 6125012669280108625942) (lf 647185)) (node (lf 1450159) (lf 119860189937736) (lf 1450159) (lf 1450159)) (node (lf 14430134467) (lf 1144037459110920250) (lf 14430134467) (lf 14430134467)) (node (lf 2105589) (lf 138001461477438) (lf 2105589) (lf 2105589))) (node (node (lf 810733704834072708) (lf 864791188308672523) (lf 909815092638990368) (lf 810733704834072708)) (node (lf 1414164371814629418) (lf 900805694495195164) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832853149) (lf 9150539935839179931724) (lf 14832853149) (lf 14832853149)) (node (lf 3277077) (lf 6272568599774962565128) (lf 3277077) (lf 3277077))) (node (node (lf 6375612447) (lf 1144026463994478603) (lf 12348883014) (lf 6375612447)) (node (lf 14161633475) (lf 954857686116761644) (lf 14161633475) (lf 14161633475)) (node (lf 7047258149) (lf 137997836386312) (lf 7047258149) (lf 7047258149)) (node (lf 3227973) (lf 855758701360300040) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221666949) (lf 3539327) (lf 999876089399001100) (lf 13221666949)) (node (lf 94569476931722) (lf 136350985551916) (lf 94569476931722) (lf 94569476931722)) (node (lf 44535388921869) (lf 8486466144289054965814) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023635) (lf 1130525562998865952) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 963856087935844363) (lf 101165136936982) (lf 1187857)) (node (lf 12282405043) (lf 126458065109076) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 7896125303430559924288) (lf 1761367) (lf 1761367)) (node (lf 140203773386943) (lf 138001460822078) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 117657878806662) (lf 109960223064122) (lf 6494019617145101828134) (lf 117657878806662)) (node (lf 35738356211743) (lf 1116978477548781596) (lf 35738356211743) (lf 35738356211743)) (node (lf 69825364418591) (lf 9371972922318135263308) (lf 69825364418591) (lf 69825364418591)) (node (lf 3522845) (lf 7453178234893030866952) (lf 3522845) (lf 3522845))) (node (node (lf 123708011454621) (lf 1117010364661170262) (lf 104460584615998) (lf 123708011454621)) (node (lf 117111478853827) (lf 1035922479409578028) (lf 117111478853827) (lf 117111478853827)) (node (lf 108203214755541699262988326) (lf 1130534357481406472) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3342667) (lf 999873890375827464) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13490069641) (lf 12214951990) (lf 693635711173345300) (lf 13490069641)) (node (lf 103365704237196) (lf 12214288438) (lf 103365704237196) (lf 103365704237196)) (node (lf 5436465223) (lf 954868679756480570) (lf 5436465223) (lf 5436465223)) (node (lf 8121147479) (lf 138004682096676) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879587985) (lf 810742500255236140) (lf 7453205266386399789082) (lf 11879587985)) (node (lf 1098981675520925844) (lf 15033253984) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 16711950551) (lf 9150566950839874437184) (lf 16711950551) (lf 16711950551)) (node (lf 3187075) (lf 1130534361910591562) (lf 3187075) (lf 3187075))) (node (node (lf 981870491076804746) (lf 139646432919563) (lf 7010555475006696325162) (lf 981870491076804746)) (node (lf 1581121) (lf 9371765739143089799212) (lf 1581121) (lf 1581121)) (node (lf 1144036915530088654) (lf 8412724221582542372950) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3326251) (lf 6272640657369000624136) (lf 3326251) (lf 3326251))) (node (node (lf 15235080355) (lf 1117015860944044043) (lf 999910174930747466) (lf 15235080355)) (node (lf 7822338331541218279556) (lf 9371846808334429126708) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1621361843598295112) (lf 1130534357749841932) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3440987) (lf 666609716033650700) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597573) (lf 3457387) (lf 7010483400919983849484) (lf 1597573)) (node (lf 15503581351) (lf 98966515908636) (lf 15503581351) (lf 15503581351)) (node (lf 44535120437257) (lf 1035927976698921014) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503584176538181550126) (lf 137998776188950) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 95118293082253) (lf 15033171979) (lf 101165002440724) (lf 95118293082253)) (node (lf 12819226791) (lf 109964048269376) (lf 12819226791) (lf 12819226791)) (node (lf 12396644407632368042000) (lf 981902372551442490) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 206716307161192) (lf 138000118448170) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 46732801122323) (lf 981883680853491723) (lf 909828290536620064) (lf 46732801122323)) (node (lf 9076653868811560468630) (lf 7379517370382741323804) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733373595) (lf 8486466154184659615816) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195149) (lf 5903624711100845686792) (lf 3195149) (lf 3195149))) (node (node (lf 121506840682637) (lf 1035937874518523976) (lf 96764003139632) (lf 121506840682637)) (node (lf 9445602264933595480224) (lf 900814490588217388) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7181459523) (lf 1035953265735155812) (lf 7181459523) (lf 7181459523)) (node (lf 3522875) (lf 792708305905909768) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 7010555458514021908492) (lf 4630585349)) (node (lf 58827026571307) (lf 100067101294636) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291233317385855918090) (lf 7822338321638029361206) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974899) (lf 137999044706330) (lf 974899) (lf 974899))) (node (node (lf 647215) (lf 17046790270) (lf 6125039690877872898070) (lf 647215)) (node (lf 12953460909) (lf 139651399532616) (lf 12953460909) (lf 12953460909)) (node (lf 1744981) (lf 1144039658134208570) (lf 1744981) (lf 1744981)) (node (lf 2007229) (lf 138002266783818) (lf 2007229) (lf 2007229))) (node (node (lf 7822230220957683957892) (lf 963870384875814966) (lf 101166210138148) (lf 7822230220957683957892)) (node (lf 12953559221) (lf 8486457122796149047324) (lf 12953559221) (lf 12953559221)) (node (lf 14832804045) (lf 963882477557563468) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 675614715594063880) (lf 3277079) (lf 3277079))) (node (node (lf 4228112407) (lf 116557561544788) (lf 12348883024) (lf 4228112407)) (node (lf 55531042021443) (lf 8486466138791496826924) (lf 55531042021443) (lf 55531042021443)) (node (lf 16376439010) (lf 1130500272620437512) (lf 16376439010) (lf 16376439010)) (node (lf 3227975) (lf 882780298453483528) (lf 3227975) (lf 3227975)))) (node (node (node (lf 319495) (lf 136348770959367) (lf 8781559983183671934988) (lf 319495)) (node (lf 26941055131661) (lf 105565196386356) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436448781) (lf 8412724203990356328502) (lf 5436448781) (lf 5436448781)) (node (lf 2056371) (lf 137999849668644) (lf 2056371) (lf 2056371))) (node (node (lf 5435957261) (lf 1008892084880637963) (lf 909809593067552790) (lf 5435957261)) (node (lf 12282388627) (lf 123159664394326) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 918839884214009920) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445881521099197104318) (lf 138001863278660) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 32437673631771) (lf 117653516009483) (lf 882806693175001126) (lf 32437673631771)) (node (lf 69823216705583) (lf 8412526040109193527340) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025195727) (lf 1144026463994724428) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277089) (lf 6125039683181291503624) (lf 3277089) (lf 3277089))) (node (node (lf 123158188531868) (lf 1008926169741606923) (lf 107759119417412) (lf 123158188531868)) (node (lf 125908377182403) (lf 7527091336166825705524) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720846502) (lf 1130488178260787212) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342673) (lf 5534689831825006821388) (lf 3342673) (lf 3342673)))) (node (node (node (lf 221195) (lf 12886007872) (lf 828750302298767380) (lf 221195)) (node (lf 3288719399) (lf 123157516910646) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 1026926274868150330) (lf 6375989323) (lf 6375989323)) (node (lf 8523800631) (lf 138001058676774) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812111379) (lf 900814492534374444) (lf 6494019610548032061466) (lf 1812111379)) (node (lf 65424633159703) (lf 15301689444) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711852233) (lf 8486529200181396406336) (lf 16711852233) (lf 16711852233)) (node (lf 3252619) (lf 138004682096720) (lf 3252619) (lf 3252619))) (node (node (lf 18143888236557) (lf 954868683447631936) (lf 855785095679164458) (lf 18143888236557)) (node (lf 1441187619047604256) (lf 1026915279751823404) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 193520556818464) (lf 9371981935014948159574) (lf 193520556818464) (lf 193520556818464)) (node (lf 3309873) (lf 747672309632122888) (lf 3309873) (lf 3309873))) (node (node (lf 55528894275619) (lf 1035953267949748324) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412670172896167501956) (lf 9371864822732938641460) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61030076604459) (lf 1130496974890811412) (lf 61030076604459) (lf 61030076604459)) (node (lf 3244383) (lf 5682272791614206427148) (lf 3244383) (lf 3244383)))))))
set_option maxRecDepth 524288 in
private def p35863 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x381402e81490e72211c399939f008e39a239ad3991c6e4e8c72792fd1bd6036439a53a381c21cd69ce805b00d61c4c4248735273e37ac9d0c2631cd14e7e04386af27363814092817b02e94e6e04386af27354e7604386af007200ec6f58e052737042c0c98176a7331ab49ca939306e238d49cbc32506562f829c9d3950d6a1acc35786ad010e4dec0ba938326c20dc49c9808d035e4bbc754539585460a54983539385861ad435893071bce0a8c97e9361074149d693a8370a7230b3c1ae8338909b213c426929ca71f1cd44248712a71b38c42ff8e3ca44348846d9538b9792154c5e153898d6218e29c3c5e30c594e162468572a7070a949839275255d4e061d48014a6ff1ab41848374a6fb03b499e537b82164aca9bcc06526f14d863569360a6f30c240aa41f7859a07da9aed35d1c1e06c4708476b80be1cb43b580c10c32085a9bbc24b26df03049788772a6af4dbc9ab8de4a607022414d825504b2096c0f29302a6eb030498c92c6a6e720dc3b4537181c603746d6536f84ce097c730536d8eba4dae41b8714a6d3017c9a9536780ba030498d81508def1bdc3bc82aea6cb03ac06041f785ca07dc19c5363909e1e529b0c371064a0dd29afc0e701c636d29acc04101264d6438f535d836606e4715535b8ee64d6699082aca6af09746f05355809e49229a9c03b00d54d460739324a69f1ab432f865325c20c6c1ba534d9d0e1744772534b90921c7a9a4c2f9258d4d1e4248772a6334c643b4534580be4caa9a1c1b102fe030404a93418e4e211c38e533f80aa02c299ec085009a02b299dc06500f21ad43599339809a013c0d653138902121477247078f8a030438387308e071d943b686f70e061c443e19312a66f1cac06046ff81821c9c39586f70dfe1c443df9313a62601ba99ac0c108121cac999c8370f7d4cc63b688030f854cbe02f80611d094cb60f28258a65707b41085329875213742065327805e0962962c08725894c9606087270dee1de4156532380d6000c0a4532190921dea98fd31b01814c5e98b80c0a63b20dc39e531b8e7a4c6641b872aa62f1cb492281488eff1c0c3bf5315837206f47125313800e1022988c07f010238c2987ce6704ba3a52986c8470e711bee02e86faa617017401e80e1261301ac06092c1a5821c423a5c8270e954c1e3588632a5731ad435886ad01de4ae2982c6ad070e0c1c1b7530384fe017c35680c125861cac1bb86ff06de1da417c820ea5af4b5c3b253018372052297fc29f06354bf60c792e6a5f7211c3b252f990921d1a97bc8470f754bd623b8061037a0304393872b0dee1bfc3ec87bf092e152420352f38e8e4bc64248728a5df1ab414a838d06e14bb63ac81cea5d71ab41b880d506ee11cc974c1cd01824b043ac52e78d5e4b960438174a57f197c329806500ce0c6c95f52e38dee1c4403552e18d5a0e241b846fb820a030439387290e561bdc37d86ff0eb21d1c39e81cf02da15240a552df841e4b7639f88270ed54b6e0a4806b25b31ce496bc8470e214b563ad92d390921cd2968c2c307414b2e04492caa483022c92052cf8e061db240dc84b10354b363b680c10e061cba962c6af25894b2e14d8254a593021c96252c783da083a962c11102f14b0e15580c10ef24b064238726a57f1ab40678374a57b031c1ba52bb89a604f295cc3a106e14ade907869ea56b1ac431852b38d5e4ac60438178a42719cc90952af8d5a4ab61518370a4eb1ac416186388f271b8c31086da8e1b1c343c941f7a4ea1e520fac1f503ee199a955c6870cd20cbc92d52a98fd21a8c385c70b10854a9e387927ea54b19cc94e870f8e1e2132951c2c325431bc431c529f8cea17b434f529d8ce61b32936d26d0f294a6e41d878590961e1294cc83b0d454a4633792908e1320f438487ab06f51c3e38788390d454a5e37b87d909314a5625184c4a5271a0420284e0a5230b5c178528f86e2034c2ba528d823a0b9a945c6690dd21aaa944c64505cd4a1e33986a2a50b07242bf52838e1e1e9a940c7e5098949fe33f86cca4fb1e9c3c5c84f0f1549ee3f1884b101149e60e4837c8f0f1e1c1be87090f5549de4269275909e1e0a939c2cb05cd20ce41986468fcb20fc3f252718d5a1a1c36d526f8ff2203c3ce47f3909e1fca936c84f107149ae384878f060549a632387f7107e20ca933c4e10fc21fb642787eca4cb20fc3c342b9858e0ae406a5263805e00c42d5526183f60a74129521b8cb6193490d42518536094292fc29904a549762be880b907a20fc40545bd8cd616f292dc6e10d55496633f83590601495e25184c2a4ab006c01883f6a4a719bc195833f05dd49460848136a49f0ab4926c765108e1de2925c3410d85492603180f300f1491e3e09245904e1cfa921c0cd01a200d2920c48908a148fe343868b0ae148f607981daa47718c431c82972473123406a52378a7611b291ac475093548ce07981dca46303cc031842b00f148be0848138a45b14ec238522b818a0782914c6ad198d489e24b92258f76488e42387d8a44337342888dd0a43f19bc2e0521d8a860d24361521b868648662a186c2a42f0a7412a52158a761b0a909c6a124231b2c907c839241b213c426520b8cee1a8a904c6790d45481e25884b300694816167834f066d480e0f98299044948062a491ff894e144a8fec4050849) (ReplayFast.packedGroup 6 0xa2c73792c1818200f49604f039e061374714541da7923a52398c73101814ffe2ff93fd27fd506e71285111c414f7e9ef82871d9d4f7e9e48e9aa7a320dc37e4ed9a7be3a5c1448ed8a6c34c4435786ad27a232c40b7810526c14f469e883351c2e3a8436384dd0ab95066269850ca82f392c0be8dfea82b114c24b541380b6052aa08c05b006e01baa07c65d0a8e194c27686af0d5a32c4653851109ba38829c6c23d271a3912a06c5ff08814f7e14393dea817030439388470e22016ca04c03f082a01baa03c6af0fba1f7c41b87a50f7e1cc420480c107460ea4143940588a23a72a01c57b244550069b587dca7ff0934307843ca7fb0a1c19a8011002605bc21c824ea7f7106c37fc05b0dfd4fe626e9366a6274c4c778847d1ded4fde39380c0a7eb001403753f3a7c60a0474b53f1883212729f7d3ef051a0a3c74053ef9d220a2c76c52cda59a084267cc615184120c642588310c8d31ee0f6833504b6092262ec6af0d5a31741a78359196130b635786ad185a33e41ae8c7aa7d3016c9f453ed81c201ce02d8072a7d7135c2bc8570a7d300f403553e781c209fc96d49c98d66194c358865d0102392c74d84dd09da163c74f857b13914f9602d9308a7c70a1c13e8eaaa7c315ec26e8ca0a5c7016c97153df851e3a9a9eec379055d4c8e2bd849ca5b7016c99188030eda083c007800525b54c8e02d87190e824c8a98cd3190429317635786ad18ba0d4c60c47a1904e1e82971d2e30e4d4f6e75582fd1c314f6614a8374a7af4c743a452f1802a030497886f88eeb200c3ba53d5852e18b29e8d3d11c894f4e03284e902ad4f4619a8ea68f6f20dc3db53cf8f4a1f129e6c08504da09529a0d34101814f2e39480c0a5e70cd406092f302d5488e060849d24461c9a9c7c2970c61049601d805b01c205f4036938f02494f2604493a0a78f4e941c053c5a6da07329e1c16315d14f0602d80d9012601b49dfd36b0e414ef60828148a7770cd412453b9894e152428a53b78d5a4ed614a8370a767020412453b186a60dea9d7c29104b14eb6428879790961e5a9d5c05b01c206cc0e68149263a1d729d4c7df274f1e9439253a5907a1eaa9d0c1f3053209629cfca71272f2b640908a36a72b200c38053619c4a1b1c714533d81824b06960806c8e171c2c3f4532d901615fa985c6730d411fd642587f4907b20fc41e52838e5e030293ace37258a3872730ce1b18df4b1471a4c358fe2203c42a47e390961f8a3bdc2cd05cd08f611e938882eb3aac35a86af0d620ddc1cf817902ea4bf4017810b02f637ac702807d01ba0104049871f10921dec155827b04fa096474b4c0d8d5a2e0c5ed83531725285602f92c7041e4cb4718423d858608f450a8be1a72a1ab41b84a15857a2f8471b8a150d5a2f6c1a982c317252f8650a865f0ca61ab49628be1044e0c7c6068c3505762f6c1ae8b74986b1ab461a834f06ba343261ac6ad18de0d4c61a4c0d8cb6192c5f085bf258a197c3298227063e39a476b8e61181a16dc6324c0d942a0a941678c0d0671398616182bd172530361bd8795a5061e525f0d2c5142a197c32986ad06322f8415d8bdb181a2dd25f0c65f0ca60c6450a86ad17c230d46868c0d86ba3ada5f0c65f0ca60c6450a86ad1d6e0d4c1a78c6e942b0af45c147a7a5360b9211eca990d5a08f49ca92748e731ab416183708e6b19f42a786cc856b4e549b0423d847a0ad439c8795109e1e9c39a8a151cd20dec9d54a15856a3ada39ac23d056a38dc9628e1d04b6286474b87390f2a213c3c1825d04be37ac9cd8e0501fa1cd4199c2cd05c908f615a825b05f228541998a191d2e08f417c833304b6286474b80811d6e39a412e82631d5637ac1168dc501e24b1470e80870d5e05e497e80230062393c0d9930b08e6035422882971da2120476c4a19810e3982199c6ad0665285617c82b50d5a38dc199d39506e90ad612d86ad06660ad417c835d069e286450a8d0d17c238c412b802f03e638bc17e81551c1d2f863568a1904b6197c9298c0d17c2398612b8bef805e4aca5f0c64b0cb61ab49d28e60856b0ccc1a687390f2a213c3c1825b0d6a197c32986b117c24cf41a98bef273e021c9628319186a0e6c15a82551d292fbe325865b272e0c941908bef05ca16fc9d453978c96196c61a939727420b925f0c333069a2f8239cc739069a0ccc19e82cf17c30b349cf92c5267a0d4c32f8653274e4e5c929831917c14e9e35a864b0cbe2fbc61a832105dd4e7e12d86b11c62022412a82911c5b0a7431b433386664e7c9d383531c591bde96386f70ec938b67168e352757192c32d85bf275230d46328201272d4ea6192832117de080468053a78c96196c3568c6f1c5a4ea419093a6a7531ad4325865f0cb61ab417793a7981a4e9610085bf1b490cce199939f86ba4e7a9d1c2c3073d4e7e3568b0c98db1e243d8884524110cce199834d267a0d4c96286b50cbe194c3588c6d063230d49c9c2c3073531b632f8c6d0642494c61a4c6da67a192c32d939317c230d41978c6d0ce64e7c9d0c2010b7e31929cfc2e527331e243d888450d454e4e325865b064a16fc3068d00a67b192c32d86ad0b7e18346d2473986720cec16a82cf059a1cd639a8739272636cc71a822d1c660974716473984b638dc6e293a11bd64b1470e80ed267a063c72781b32736)) (q (ReplayFast.packedGroup 6 0x50bca108ea50f76106c42387d9093a3a7aa18c2fd25b550bea158ee5285b11d4774542b88fa11dc779542785020a2c73d5425a82a4e22a10c6af0d5a12342bb84d700b6507c1d4840d080e170c20c94270c595056356848d0cb6194c9c3c297270d503e08282fd26cd502e2e892cca79b0a449e644319dc2024c218816182c20052a04ced327034c14761537f8b8a3bf299fd415089d4c5607080e301ca3b4c75892ef1ca94c0e1c38ebaa5830be41ba40bb81764ad2771c05b1de2502477152258c0e1262770c039012d25962e886fe8def135c0ad4169872a3afa0b3c965049102ee35781690176022c245844d08a23bac22983a307623b8401f84151df201fc02d80e508ee059c13d82a31daa06ec99e416788ee0394356862d0b86126491292b882cb038c23e93fa817705a477a807f00b63be40728475017609ec14b82a3053a3acc76a8ea10376098499240bb82d23be4072805b0d5a05940b38ea1258202ec0dd931503623b5472b837506e24bbc17c830f06ee3acc37b8e8ca5831ab431685c302d23bd497a8ed506ea4b047758ca188ea016c1d48ca0a5eb1ab431685c308ea039403f805b050e0304394872b109220dc3a387730f7e4ff477592b980b6328620c840882cf1ac4044825504b2009406a82c10c7105960b48ef51df203340648eeb0752106495c8ed502ca3a840b3937f2629059e3568371083205a477a80e502ce01fc02d8ca104fa3acc1c38ec4994311d465052c185f23bd423a80e500fe016c3df87c1106e209c395873f01820a14746830f277a506a0b2c6ad06ea0be41b88ef901ca01fc02d93a104b23a340f28e73007a01bc38888470dea00540b29380a57305a477584190192033423a80e502ce01fc02d81bb058e3a841438ca181821c9c394884710921f643b9849908a610cc22a8457049a3b846f9825b267d0b1e02d93a11d1a0a2c9608e7282d305a4151827b01a6032c28886af058e3b3c7688ed3089a114422983a328490b1e0b482a1052e09ec06980cb0a2206f40b3807f00b61abc1638ca1089a114422983a307624ae47588ee91dbe038c241940aa57306f403f805b01ca11e4a1280c11dba1c9c20f92969943016c7798eaf1d0e039423c81ed01821c9c394884710921de43b982ad12cb182412742c782d20a7406781bd058d05a635986af194205a404592b882d31ab4650816702d2144435986b11da23bcc1b8938925de4afc2c78e530af6259295fc2b9070e4afa650c16702d24bd428881bd00fe1acc32986ad0d621974239848b1dca3b44a158ef306ea13b4a0d940f01ca0be408284dd0a9a4d9c650827d0b1e4bbc75752f58a2206f403f86af0d5a1ac498192f5011650a42288e97004e0dc415c8638a5eb1ab47688ef31d3a0dc4072847901124bd2981c07f0d5a0334239848b1da23bcc74e837101ca4bd69d082551d0e4c0c15d8eae82d31acc35781690116122c95cd42d089905a60b48287284214440de816700fe016c356941b1de60414072847901821c9c394872b108e212441b87110fb21d1c3b987bf02d650c477980e5019a0324772841927ea4bd412441698a2206f403f86af02d24ae4045848b004e1142a10c06502ce1acc35792b9050e5084045848b089a114406a83b1285e11c2a10c511037a01fc02d86ad1de6039423c80c10e4e1cac42388370fb21efca1094318c5a170c772942388f2039402d8419093a1524205542180fe144477980e5037a016c23c80c10e5620dc3df872910921dcc3a38727108e1f643888065019a0324772841927ea092497a816b01f60044203940589ae055a9fac05b27e94bd60bd86b304b64bd405680b300aa11a297acef308f21acc356846d1bde024464b854d092d4ae628881bd00fe05a4a1482c7a8423a6a0b4cef308f2507c772416782ce058c0b482c725ea501415192b91da9501671286ad25723b541ba837105f20ddc9d58e5725c23b1297ad40500fe1abca11808b091611342288453074650c413d82a31da64bd47675431a846022c357848b089a1acca16c451076211c4013942ca85f03c49c45423a80a1444163816902c61ab4a0d8ed105460dd41b882f906ee4eac72992e11d7d501628886af066a508c0128021004e033c068825928090b1e0b48167058e4ae476a82a326ff4dfc76253819df201fc23a93811d424dd61429374a7033be423a807f0112095498182bb1d654ae603f83351d4202249d0829d285209647468ef503ca0a2c739803d1df2016c072847501821ca442486f927023baa163c065284650bc76782a30d5a0dc49bf85110d661abca15808b0916113422880d507620b1c95c8470a85f144403294230d5e50ac045848b089a114422983a3285e09ec15194251da550be288942b01161abc245844d0d6611441d8847100ca50b635880d501e218e2a15ced105464dfc75f54238a220cd4a118e9b1dca50a6044829d04b200cc357848b08a1508e19a816728435084241851100fe1acc357941f0116122c226845108a600cc1d183b108e2508c077942501aa509e14e8e9ea83f016c74e8ef301124e84072941ea843120c288807f0d661abca10808b09161134228845300660e8c1d884712846509474f829d04b1509603f92f581ca106497a542384f60a0406a825901e23a4aa10c05b1ca63a7477980e101124e84a0fc4191d0e) (q (ReplayFast.packedGroup 6 0x20dc3a387bf0176101c95c84d72606389e71385c91d1a137470a4e279e021374713530381a24aee0ab81bb01a6033403f802f01f6042412c816f02da0cd4a0b40bb837602dc03f8011075205bc19a941e816f02dc98a80b7257602ec74cd2b50d5a1ac41508ecf06e24c0c31c40bb81763a64a12940f260e1abc35685770cbe194c14a837106ea0e1c274831aa637030498d814aa84b3a647419388a81f4aec05b8ecea5774aec9c4540987460ea49f58ef2a7e30304393872b108e20dc38887bf12df25bc203531385424c4a95dc0b725764fc4a04535d82ba1ab40d8935d1c9e4ffe1878374a7eb4f2474f53f1a5760a4c35780bb0d5a3a642b985790aee135c02d8419256a4c4e23b86ad0c5a170c989537fa5de3b4a6fbc4850d5e1ab42bb84d700b64dfc1d183a927d64d346fb840aa7d71abc9c3c08b08a14dfe24286af0d5a15dc26b805b081a174474553138f76102a95dce99244b3a0c95a47bb8f76211c3ec849c9d3302ec3b8c48d2569058601c83a908ae0254390871f106e21243df87db040902de0b080e51dd202ec0b080e101ca1abc35680b70ae6162472a46f780ce0a4c06a40b78176122405b41679be24f3474f40b782c2039406c80e3016e02ec02d84311de63ac46f883a9279a3a7c0b388490f7a1bdc9bf84088def0394126c41b1df9059e3a387730f9e1bda0b0c0bb0d5e1ab40b08287066a093424485731d32059c756938882cf022c35780bb091211441d88edd00fe3a1477481ed007e016c20f806f0e22211c3b881669dbf18241244e999d321abc05d86ad049a12242b981610d6211dc76f8ead0c713b7e04586af091211441d883a30062009c143807f00b63a2c76f81ed007e10540378711108e1bd43b28015258e041417c81551c453a6635780bb0d5a093424485730af215dc26b808b08a20ec41d1844d08a6058414381bb00fe016c06087270e56211c41b87d90f7e3a6476e8ee91dc7107c24b4ead81161abc22883b1004e113414980d501e248b2752ce5f09d2387a74cc05b040a101c20a8ede849b0934a158ee5049a50aca164e838cb6194c3569386849b058414381bb00fe016c060872910921d1c3b987cf049a3a0c37b8ee49d0709340b0828700fe06ec02d80c10e4e211c3ec80bb1bfa39de35786ad0ae615e4736cee9093a108c7774e5f837601fca074dfd891a3bc26fbc4191de509360b0828700fe06ec02d80c10e5221243a387730f9e093437b8727108e1f6438883351de610649fa9225049d378602d896f800e01ba37bc335050e06ec03f93fe849b1ac431c8161050e01fc0dd805b01821c9c42387d901761abc3568de10526093477b848d0ae63bcc2bc93f0849b0584143807f0376016c060872b106e1efc39488490ee61d1c39388470fb21c4419a80bb0d5e1ab49fe86f70832081420384530866115c26b941112de09342bb825b019212340588df69bc302ec32d86530d5a378477b848d270d37860b0828700fe06ec02d80c10e5620dc3df872910921dcc3a38727108e1f6419a80bb27fa378437b82971dfd378602d86af0d5a106410284070866135c127857703da123474846f780b61abc35684310aee135c20685c30c5a3bfa218c48d1dfd081602d86af0d5a106420393eb092d05860dd80bb00fe0584102843128521bdc778847b1dd11bde24284771dfd10c674d84771d3d081635786ad091215dc26b808b08a20ec41d1802700660d3402d8205274250a412c93ef05220304393872b108e20dc38887bf1dc610c437b8e848863016c203840d082a174474142058d5e1ab424485730af2022c22883b1074611342298e9b1d32081420a87bb108e1f6424b8e9e82c302ec75293131cee0a3c0dd80bb00fe016c06087270e56211c41b87d90f7e05849e48e9d1d364f2402d86af0d5a0ea474f8419093a4fac203420580b61abc356857709ae101c20c8e9e82c339dc14781bb01763a9c0b08205037601fc742828f00b6030421880cf0def022439588370ed21c9c4238779051e016c75686f704b6095c01781e5041e0be417e81551c3d1bde14782ac8863022412a825b0e4e211c3bc828f055a3ab2102c089051e01fc0dd805b01821cac41b87690f7e0814743934d042208540f2801305f20bf412c840d1c42033c37b420580fe016c060872b106e1efc35786ad075210c410280d30aee135c20384191d150816044872910921be439388470ec21c4403f805b04aa096412d801d005e079472f803d002a081403780ff05c610546fe92bb1d0510c61d4808900b6030439588370f7e1abc35685d1081a135c2bb80d304b207949664161811201fc02d80c105224f3412a825904b607940b08ee50e52212437c8727108e1c7403f805b1cda37b401e843082c301fc02d80c10e52212437c8727108e1c746f0803d28163a1c6f183a902c1502e02d940a9bc31ca442486f90e4e211c38e807f00b639bc6f083a9007205860b080929d4f0a3c03f81bb00b6030439588370f7e3a7473c8e9b0ba2328474f4e7781763a9477b8e7708ea3bfa73bcea701124e841a693ef037601fc02d80c10e4e211c3888ef11cee106477f4e7780b601bc01e8e76a8431cac41b87691d4e02249d08e91069a4fbc02d8e770522079c12c820f004a00bc17c82fd02aa38a2752c1bb00fe1abc356848d0ae615e4a1293c91d36) (ReplayFast.packedGroup 6 0x3b121eac0bb1b0e0814356829306ea0c3c1b892ef13da02dc35986af0ca61ac432e85470b1e13b465492bf057e27a41218904817727b4102807f00b602ec9ef80c10e4e211c3ec83d51cee3baa1eac07f00b6081405d93df01821c9c42387d913da081414993c900ce02dc3578e6d1d9e3a6c2bd83351ca2258c98a40bb93da02ec95a8419040a0a4c9e4896507aa3b524b2c41900b61abc35685770ae6135c2bc931287ab02dc03486af1d424bd419a83d51de902ee95a841913da081414993c900ce02dc03f805b0d661abc05d89651c9e03dc06a8085011637ac2368ed1135f115c4d749658a8e2594a0140bb840a0a4c4f686ad0c5a170c9e48067016e01fc02d86af13ca03dc06a808b12c627c405d835f018127962a38419016e01fc02d80690d661abc358858f1ade279472580c1066a02ec1eac9631916113422883d5085935be357857b26462784a0349ed840a27b49828ebb1ade4ad26c6c3a92819361e1029305283935be4f68205260a1234762865d13da0814356829306ea0c3c329848d09da4bbc35886b30b1e0d349ae93c9016e01fc02d86af1ade361c0608ca9048a36446c1854f1ae532a635786ad196232a42a78c9e9b0f122c4f682050d5a0a4c1ba830f069a4bbc9ae805b0e5620dc39e8d871c4204146c5c4dd0295361e39588370f7e1ca442487cf0e4e211c388841913da0814356829306ea0c3c1b880c9019a02dc03f805b0752101c21d84dd08a6115ca088ddd057e02c26b7c65d0ca613b435886b30b1e1abc7258e170af613746b749eda56a08149e480b70d5e12342458cf313da3b3c74d843f1dc933ce0dd81bd1da927b603f805b19e603044f68d87050e3ada6c3c205279227b474a49658d661ac40e2857b0b1e2592679c9ed0832123410293c90e4e211c3ec849d1d8a122c20c8e951d6e02dc35786ad1e020cd42a78cb093db089c10249e59c9e0a1c72549658d5e1ab46548d871b0609141af8e9681771cac41b87bf0e5221243a38ca1257202ec7684205840a1ce614a87388f771ab414a8371070e4bbc7264431a6320302126c285258d08161028ed3040a09342398e831dd2121477f424d849a081421881bb00fe016c74193ef01821cac41b87bf1dfe37dc7744431816e1abc32d86530d5a0334069848d091210c47748e8b1de6179c2e88d8b195a36342ff83531d4e33cc15f8254849b081474581bb00fe016c1268e8327de03049f780b70d5e196c32986ad0bce27b43dd85d113ca32b46c683350d8e4aec75047bb8e5221243b980b700fe1abca10833503da3b7c657424d8376081403f805b049a4fbc0608727108e1c449f48e70887f0cd42fe8cae849b06ec102807f00b6122c7798e8b1dd20ea414580c10e5620dc3df82c7049a1022163c5c91df908164b28205058e1abc35687710aee15cc74184d70af23b3c20c87bb087d37863de8c7b90921f3a102c20512cb11cc23b847b1d063bc2102c2c7040a3a0c9f786af0d5a15dc26b8e8300fe06ec02d80c10e5620dc3df843f1d4a3a123e2c08b089910fe02d84190f8908160dd82c7016e01fc02d848d09124fbc06087270e521cac4238849106e1f643e787bf087e3a147438e910752378c102443f80fe06ec02d80c10e5221243e787730e4e211c38e848901a6033405b8965083237f47728c7b087e10ec2ff80071bd9259603f81bb00b6030439488490f9e1dcc39388470e22194c246865b0bce122406880b712ca3b9463d8de10875259603f81bb00b6030439588370f7e1ca44248747016e1abc4b2833502de32b407d8011020a174420394051c51259603f81bb00b603044b29420858f0b1c76e8ecea67f11e47754edd9dba0b1c05b8e8313d94c5607b80d493db1abc3568eeb1de21b1c65889ed066a3a6c95dc291244b022412a8f038582035276ec2c71d9e0b1c02d80b7256a06ec23980d3019a01fc2458ee51d0a0a2c06087270e52211c424871d0e8e1dcc3e78c7b0876001c9fe8ded9d364f3412a8ded04b6025a63dc28b0192033403f845308aa115c76e8ded279a015474d8c7b01610b1e16392249bc7503422b8e79279a378a77bc45309311f16203840b07460ea49f5934d1ded0b1e1638ed51d0206f495a8477016e01fc02d848b1da20ea43e28ca11a87172476b47c58f7a1efc42488370f9e1cac21d80c108ae0a14247cdeb279a3a5a163c41908ee01fc02d81bb0f8a4fbc24780c10e4e1ca442388490fb21d1c6a184d7058e3c0c06880cd0d5e055c98a80310af24cfa781c0d1016e4aea163c07f0376016c060872d104e200439488490e8e034c06680b702ba4d8478182c704b213740f2940b1c29350e39588370f7e1c9c4238711083211dc4b7c05b12dd1f160dd80d301a2033423b807f00b61f1426b8d4301820a1c1458e8d1cf2137412c8e15005e055a6a1c7c509ae350c245841908ee1c9c394872b108e212441b87d90e8e1efc05d92b9093a389c2bc93158192034432f865302b6078c1ca83168f8b122c0dd80d3019a106423b807f00b63c0406082870516507c73c83a9279a09542038de304b61f1422b93a71dc13c0602d87290e56212441b87470f7e02ec2034d43891606ec23b80b700fe016c35986af0d62163c78080c1050e0a2ca0f8e8d1cf239249e6857b08da378c22b8d429e03122c20c8477016e016c394872b1092)))) (q (q (ReplayFast.packedGroup 6 0x1234187806f1c32070475940b7935e02ec3df86ad053e0dd417c837106ee4bbc37b8771016d08fe4138736816f1abc043817901f64b9c0bd92c500de02dc9d581c11cad02de70881b71c4901be9c480bb047e01bc14f82c7016e1bda163c0bb12ca01be11f808b0d5e01bc0bc803108a202de24592b480df08fc3dd80b71c5e38cc13f806f260d08fe6f680bb0f7e1ab414f8375061e4f244f693890d5e1134043817901f64b9c0bd80bb0d5a0dd417c837106ee02dc11e92ef058e091411f82bf1481113605d86ad06e202dc11e844d1c6209f4122823f1c664bbc62e92bf057e23ea62ece3f1c56383c35986530d6219742468e4109da163c9f08e3a93db02ec3df86ad053e0dd4183837100ce016c35a86af0d6226bc04392e702f203ec4f683a103a603542398c6f018202040418c5c98df02ec356829f06ea0be402d872b106e1cf40a480bb0d5a0a7c1ba8307016e39824f6c6af010e05e407d92e702f602ec9bd86ad053e0dd418782f906e20ddc9e4806700b64bbc37b82c7019211cc04092eb018237ec01d92e2935f02ec3df89658d5a0a7c1ba8307016e38d23dfd3890f7702ec05b865f0ca61ab414a837106ea0e1c637831a80df02dc02d848b28524fac01883b1256638e47198e3b1c5e38c401f841501c601bc38888470eca361c995415f82be38a239fce310bfa08f205dc0bb27111c9e9f193f31d251bde35a86b30d5e2592226c0b727190d7e0409366858f385c9d58e4a817702ec95a415f8bfe385a05dc0b70d6a1acc35782971bda02ec71b8ed3010e4b9c0bc80230216113405b92751c6e4e7402d8473091612347688ed51d9e0ea46b740bb852e02dc35a86b30d5e02ec4f680bb02be02dc1af82c71d050d7e35986af010e02140458ddf08da26bc71e42c7858a1bda05dc15f1bda02dc35786530d5a19740668473091612344f48727017638fc0b08ef3258a05e40418e2309da03ec26e8d75193e0d7c1634727816e12344f48473019a37b414b805b195a020414380c10e4e211c3888df6817702dc24689e9091611cc066815f1bda0a5c35786530d5a197405d8c5d1c7a3bd40408287258a05e471084ed01f613746ba8c9f058f0d749b340bb858e4f2405b848d13d211cc06880cd1bda0a5c02d86af0f764b140bc802f01f61efc2e18ca101761f0414388271d42385c39f8d8a8f7f197c3298225044e0c623ddc2c7279202dc24689e908e603240668ded1c620a1c3dd845308aa115c71c8ddf00aa0af405842c7816e12344f4848b08e603346f682970d5e1efc7438c5d1c7a3bd41458081058d1efe05b848d13d211cc06682970d5e36449628179005e09643df82871bc70a2c73c47bf8752020c20c8ded00b602ec060872b106e1efc71384069b2302dc24689e908e637b4717828b0176361e2e48e4282bf37b414b80b70d6a1acc357815f1c6e3b4c04392e702f2008c085844d016e49d471b939d047a016c239848b091a3b4476a8d871d9d057e6f68297016e1ad435986af1b22057c4f6ce3f12cb021c97381790046042c226cde301a9057e6f68d91016e1ad435986af02be113471d808725ce05e437b810b1bc511366f68d911d05057e35682971bda364431685c302be0a1c04080b700b61abc23b84191d0625944f480c113da1c9c3958847106e1f643df94230932390477a8453010e11326f6c0b701c203640728e551be24bf471f4d91816e12344f4848b08e603340af82870102016c35780c10e4e1cac42388370e221cf46fb8ded1c7e058496281791b22388a6fbc0b700b61abc71d817902164d4c7034ded816e016c35789ed1c7a3bd496281791c42364607d8d8a858f4b140bc8e2101f6059e17e93f882bf0a5c05b86b50d661abc0b382c727923a7c718815f010e4b9c0bc810b1b221bdc6f1c0f101ee06ba6c8c0b71c624b1470b86af010e05e40858dff007608f402d848b091a31747508cad1b0f10e46b7c41909ba01b42038c8ba5ee1c42616c08718590b1e7418167052e02dc066848b091a322c6568c5d13d20a2c163416781b203940b342c7810611cc05b805b01821cac41b87bf13da38fc0b082c7258a4ca47114cad816e1abc71d8c2d1d35322e05b86af1c5e30b473c4c5d816e1abc71e8e9d185b4c9c0bc49ed816e08f421987ba93d306fc0e18e25258a39023ddc0830832016c383c0c1252e1c9a05dc05b01061c1c65040b78176038c0728eb1016e02ec07087ba93cb0adc06a4963a5f21ef205bc0bb01ca036407180b71d623b4c0b3833512c6089c76149639dd21abc32d86531d160b1c2f18cac920b1abc548443f98ba30b21eac3791859081619a82fd183102ee9c482050176057c774815f08e611f424186af0d5a3be47798ead0ae5057e23986af0d5a11dc23a933f0ae63ab477240bb840a0a4c05d815f03764dfc9ae415f82be02ec774415f817608149c080bb040a0a4c9e4807f02be4ad402d86ad0c5a3a7c2e18ed328123bf4143841b266905862468ef882bf02ec10293c9016e057c76c8ed300fe016c060872910921dcc3a380b70d5e058419a8caf02de003c76f416181764fd4102415f8d5e122c7798ed3087e3a7a05dc2050526019c05b807f0d5e27b405d81bb26ba4bbc07b8cf301aa021404589631d9e37ac768815f02c102ee10280bb069a3a6405d820513da0f5495a930512ca) (ReplayFast.packedGroup 6 0xe76357808702f2042c973817b037e509c962872b073a039c1bc92e8873b1cac73d8e011cc64f6c0f392df02c10b1e9628e111c32384c0da80e706f24b0c12d825d1432385a060c08302ba08f4962808700de1ad432f86530d6237146df8db1058e0a0402e81bf073e4d7c6da80c106f228649d0825b063e4b0c21b83d4858f020c973818d02f64bf4962806f1b7e36c49b88dad1b5e0a0402e81bf00820e74049871f10921ca41638dce873b01bc12d825f143236f20b4c0611c3d0306962806f1b7e4d7c6d88db5037e0de40b48daf01fa01bc9628db100ba020c35786ad25ce05ec0e6875d0ebe20dc413873d0e5a052c06084d708e611fc2bb8dd082d301bc6de8dbf0d6a4e6c6d6827504be17f4606416181fa05220afc06f02be089c1148dc282bf02dc962808700de1abc32f8653063e0e740bc802f275e02ec0b080870d5e05e401793af01ee4bf40ae823d258a05a439782c3089a1acc236815e82d30e541168168889b1abc043817901f6008c0ae823d258a1acc14b80d508da11cc24689e90ed23a747108ef31bde3bd4772808108991da63dd843e8e5f1da470d43a180de370a0b4c43f00de1acc6dd8dcd1b620bf4219846d02d10e760378161016e0e7415e8a18873b02dc1d0822d0739057e75f843f02be10cc0b482fd1cf217fc748439d8d6a1ac41ce80b7258a197c329831f01763afc21f92c50e56057411e86b3010610dc2198e951c3606fc3b4816908da4e6c73f92c70eda200c39787410182052407e8dfb01d238223ddc43302d11da617e8e7e82d305a4613472b80ba017c70a43a182ba08f4962808700de36ec6e68db51b620a2c0da82fd0742375c2ff8dbd05222fbc12c43a18106017c03782971b9e0e8423a80c10e5620dc3b487bb042e07940f682591b791eee0378dd50b92372a05bd389016e08a403782271b851dc620b93348e8f4dbc127473f8112485a39bc25d26491bde14e862c82d31ab40b483531891123e02f82108493018c12444518e5a030205bc0b727110b1e23a9364849313d403c41698d5e308460c84331825059e0378160816f4ad405b8089052209649e6806f0d66197c329865d08da092424681671c8238ec71b8e3d1b6638bc71f8ddf02d2115c18f8e0f09da0bf426e8c4082cf02dc124848d0d664f3423680890522096411d806f0d5e194c32e81671b8a3b44769848f1daa3b3c0b484570a22387427684dd1a710926044829104b20094912416780fe059c05b80890522095412d8259279a4cbca0a942f049205a41638e871c423b947798def1dea0a2c17e8105089b137406f9366858f5054329865f063e4cbc03f93cd01120a4412c81e504aa096c1638105089a144415d843e889b3be47758e731be60ea4021845701be025c00a93d10e410b1e359846d0d5e1ab4a0d8e231bba115c6488d4b06ba310a124c06f049237320b4c02f004a197c3298168849301bc6dd8dcf1b6e36b4145804308ae037c102d341012d02de05b92b502cf059c71b941513d1059ea0a8cf2816f02dc95a416182ce371205bc0b70e7e38f205bc0b70492197c329831f01764c44a0a820502c2059e1168eb682c31974329941509da3a0c19a8161120a506c0b38e871dca3bd417e84dd182d059e359941b0a223a3417e8c210866304c23686f708d1058632e865309da11cc99786b30d62163c163941b02c204147438ee51dea1cdc0b342c78d5e30646548e8d05fa38920b0c4730a22506c7468e5702c2041417e80e9262d081632f8653063e01bc3578dbb1b62371491082048493197c329831f1d2e3a7473c8e1705fa385c35786530cba505474d84ed1d4213742888c54816f02dc95a416988a2055205bce83016e03dc03781691b661d1c16182c682d3123405b80f700de05a41248dd10e8e0b1c1ca8ec482d303dc0378dcd0e8e05a4163c1e3247a13d499d4249a65e11cc05b80f7058e02ec98885110492212439487bd0ece1ff4060844d0e8e135c2ac85790586078a3a3c0650cbe194c0ad8451845a0c5a226c511265e11cc032806f0d5e1ab46dd8dc51b9e372c19a83a9196211342ac84d72692056a226c54f08a1092628884730f9e11341248ed31d9e0ea421d845708aa37ac76686f7809a48c2124c48d0ee61d1c28886af066a09243048cae889b1dcc0378dbb1b8a07b419a85fd049d02de05d844d1c7e38ac07480b71d05113674182c70176123405b844d0e6e1bdc72b80e902c11cde77980e91ca51bde19a86af0a222a42228c495080d113676980e91c9d0e860378db501d2373a163c06f1b7a08b474a40bb81760a1c1428e808177378c74b40b7a65e1234239931100de030405b82c301760b1c6d9822d1c690b1e239932f01821cac41b8769091a0b1c7408ecf1a864caa163c2f900de10fc910822d1d7e144476240bb88e64cbc060872b106e1da406682970176285471740bb88e64cbc060872b106e1da4246865f0ca602ec18b92c71d023a1c7468511087d09261638248817711cc99780c10e5620dc3b4872910921d1c246806f01760cd4163822d041e36ea163c00f03da05bc74385111d1902ee037822d1b8902de396882710021ca4424874708e63a5c74e8e311d3e3a8472585110af6156426b930280df02ec9c187bf017602dc98389af010e0a7c03392e70d5a0dc435886b506ea0c1c1d081d301aa)) (q (ReplayFast.packedGroup 6 0x363636b837487170e2c3614d8b80660fe26c3c6bb0c7135d626e81509adf203c9764d4b82964f5c0b64c5598aa0db26a1c4e902b534e617c936699e70be41b64cb1a5ae0932656c58d0d8532a633786690661327e382878298df1b5c1b8484f8b92213c9a24c5d86de0db43488c5585461b62624c80f0479310e1d2840898834dcc3ee4c27833a02b2607c6d705460dca606c24d25ba1e4a5b7c2a301a92a46151836c8fe31fc43234a15812628543904a19a6d601ca50ad36b042127b61da83b30ccd27a61b6836f0546272637286910aca1b624d7c78b0f05259613e825d03d24d6c1254905901a15f218ec1570d320c5a18ac3150cb20c72427d33108111bee0de86fa9097017c966443180be10c23b5c28d0ed5212606d934282cb020c0b2470380c21c0a423c081277520fe0728ee2906f11e499148358a8e2722419c28127b920be0418d8c905b0a2c72f482b88fe4ca2092c0ff024920a603e93c082c306cc0b048278366504a411c1b327cd208623b92b8903f01f4770481980de4882038c05b00e101b602d806c82d701fc0b5420f80be083a04bc07d012d026e03e809a84970204125416d80fe05b20b7c07f02dd10260308408812701f4049443d810610f2203c061080d1036030840c88170184205421380be084a10bc05f042d085602f821482a301740a8414b80ba052a0a6c05d0299053e02e814e829301740a4443b810610ea04ac07d0129026603e8098849f020412744418106110240bc83f10651fbe41f87ee8f8f20fc3e3478f907e1e3a3a8c84b0ea11bf641b86fc902b20dc40a480f908e4fda37ac8470de91f3642388228f63211c3e647af8f621eba3cfc7b10f3d1e263d887888eaf1ec43ab480d901e20323fcc80f0ff11fc640787f08fd3203c3f447cb901e1f2a3aac80f0ea9204e416881e8f9320b440947a5905a1f22382c84f0e0918463d28610900b1e9441548038f4a2062400c7a510091f7e3d287de8f731e943dc47d7900620a23e7c803102d1efe41388008ebf209c3af46f990921be23dac8490f691d8e42487628c8f20d43234705905e191a308c8210c21005638280148e031c0400a46fd8dfa005237cc6f900291bd637a801480d7038402d806a8f770cd40dd828706c11e8e14d8258849b017c1264793820a0174980443f836210fa3b9c6ad0f251db604492608ed3022492f4251811209423b2c66924b5112604584488163021405845bf8cd616fa179c66f05e50bd633782f48897022c225444f8116113a112c06704490966044825884a7022412942558112095212bc08904ad1b7e35686de8db71ab436d46d98d5a1b6236ec6ad0db914a635785288a571abc295452d8d5e14b2293c6af0a4d056e032815a80f3018c03c40af810a02ba056c085015902ce04280b282b301940ac415780ca055a2e0c66b0b81135633684d485e319bc17842f78cde0bda177c66f05dd1aae33486aa82e7021c0b94177810e05da297c6af0a5d030621780c08e8b0144918473d80ce480a39cc06f1ba11cbe0378dce8e5b01bc6e6472b80de372a394c06f1b8d1c9e0378dbe8e4701bc6de471f80de36ea38ac06f1b6d192e0378db0893701bc6d9444d80de3752035d3c500d510fe03f80ff02fa05aa21cc10902a910de38a88370efa0aba21ac0e326d1069e3778638834b069c36081a487ab0e5c361439d873a05fc0be8ff4873b408c0c0908482ab01940aa439ba6421dca163c1bb00be0bf49de423d8fb2126a108c05b00d508162c481dc82f316240ef41758ae615d425a852c82d3200c3d1415f8f4a1f5a060c739016d02ee4238744816f02ec75f80b701763ada05bc0c1016e4b9c0c692fd0106057432f8653258a02ec18c823d0d62057c35a839b087e10dc219816927921c9c70d805d037e05d49ab8e671c0637a402380dd040905d60af80bb1d5105a605b815d0cbe194c96280bb063208f4358815f0d6a0e6c06092fd0d661cbc2368768818302ec75b80b702be02ec041815d0cbe194c9628319047a1ac435a839b087e10dc06093c90e4e05a43938ea91c9a06fc02e80e706f24c3c961416981064b140b482c6818302dc0af839c8177057c05b92c500de02ec6e68ed11d5e3884115942700ba3a1c73782fd03ce083c3b688030e46030497e92e71bde05ec03e80dd04ce010c04940c1816e057c05d806f1b9a08ac7438e6f03ce3b44a1392c51c42017417e820f0eca211c3bc865f0ca60c7c757815d047a1ad4358839f1ca6039c1bc8c0f0556090c12d8a191d3902ee0ae823d258a021c35a864b0d5e197c32980830182018c115831f0e56084497e80f325ce05e413c817b031a006c50c82f500f202ec1ea843526ae10e41bb81d702ea020c35786ad037e1134961847308fe10dc2b98e8d05fa2dba226c0eb01ba37c221cc1e30a020cc221ac0bb0d6a09e4395865f0ca60c7c04186af1cf638046f38e631d264f6c023826303ce083c5b7876d0866200c391809a87ab38646ee8df926ae03749ac4211a58a1cac0ae839d24ea3a047278eab1dae39a40d980e72566079c13f808302ba08f407d810b1c0a011c21c92cd042210d41ea44398b923b3a1cec6b10d6a0e7c962865f0ca60c7c041815d047a10fc21b8439258a1caca1382c7010e1abc0bc80fb02160e747248e471bf60bf40f38047041e0f5600a93950ed9) (q (ReplayFast.packedGroup 6 0x40b683f907302fe3fb280dc5312035403641d87850ef52406484890082cb05944ca886a9f170484636d39905cd2426303890882cb059443e49498686021404392ba82cb0cbc45c9239010a0224043832b20a20d0c6f883950712252492f90f906560d0c6f8839507122524065808b010a02240158c6d1f160594806826720060bf4816500da19a0bf48ab4165844a08ac0b24f8b810a02248bb8267206505962e181bb06b63e2c81b903120763c3c0b290349f17170c13380431f1645f48bd80d91c4a45e2636c32b0c1231b24a4c0850486403419a903f12914036121900d12932524636c92918da0cca828c32b257e030c0148019026e4b1c1ca838907220774935908b20da4144832866d0a720f52836c029003204dc0428163066a41b47f7825f2135422e1ca8029003204dc0428089010e43e40b1909920da3fa4133908aa0db41b483250f9a01643fc13390f8a58f21941958029003204dc4a8914b848622d2836d2751135414604280871fc2098c8365009a0a2098c8a54fff9ffe402417e9010a133021404490310302426281fc26304ba40fa961c83b0f0a0cca806c085010e098c12e900ca0fb022c042846ca037022c04385610a5525460448951203605fc0c0907ca037254404280891fd205f480d52bf8196022c3568375016d4aee29e81d7035526c630489b0a573129426252758116021c2999274a0cb219443981211121418e8318fdf02fe419295ac4c5254f0b9c94bc7890fd537c604280290032021c6f881a4a50302140448274a4eb12bc29650ef810a022413b50818dce1b72838c34504ed26561a0908092a302140448087201643bc0c19070927326544a88353127126561a7835d1329389623e8e24a4d718244765081810a022484052618116021c25a85690a5d23de47b86091251420615d8274a0eb0214043908120e9489633c9260a10348948408181203d43ce9358852a0eb41d4879526186061a8c3868844a4bf18244a4525b8116021c25a852ca47b00e403693bf103d48e60148154a463205c4295075a0ea060c808522582fa05fc7f7522180aa02c2320c63b0c8213820fcc1f903f6199a90bc5890ae9480e02f81e70de947ce0828ef0a3cf112c9c3853502814796041847f101d436e14581c3266d42f6078826d016142ee14a838d06d92136426883893d327a40f150859ca64822811cc8b080d3c0e0778ff69e0300e422b8094900b144421d4777900a1dda77fc6eb0d853bf60dc810502d53be60368ef5a8021262779c11725613bc602e931a9dd703f40c081b902d64f5c0a54ee983d2098c9d9439b8dca1b62155c27d05560e6c9d94ee5890a17142044ee3822205620a7c1b3263e053a770c2d7068e0bc276fc29b06d93b7627784f507ed3b662c485289daf0d749534ed58a8602ac0d74ed189463b42769c80d10a93b4639a84c50fcb1f944294ecf8dda1b0a762c5390d85050625a85288277050400d813a9d8719a476143ff815609e21fac3f5003e0ffa761c6e90d853afe02a846307620fda75dc6550b7d3ace2a6857e9d6320ec943451b8aa6146a757c7e309853ab625784d49d570d4c19d4ea987da1352753c69909d93a9634c83189d3f153c2bf4e9b867e0bda74cc2cb06b20c0a74bc6610b7d3a5616b82f29d270fb42de4e918f3249943bd4e8d8a8e14a2745c6ef0d85202e40586a29d0f169401a4e858d7618c2741c6f10c613a062a685169cf701fc0418e431cf312943fbd2810fed0cf6322833c9cef1bc49684e7385360dc2738c6f10d8539be09884d49cdb16942d180349cd3130c1de84709ccf12bc2934e638cd61b0a730c2b31e05397e314862703aa163a72bc62901a9395633b86a31ca74e941be41d583aa0352728c13305e9393e09081889c9b4d8c3a74e4b859a0cf20c3c07f00fa07240c34e498f32391e41e86a29c87129428c4e4185360dd271fc05f0f864ccc96793370016123a71cc08501de035271bc6c108d138d629a852c9c6701540574e2b8f8a4e1c1d8922c9c5338ac0dc8e289c5738ac85d81c1220538ae0df81bb038642f2714c1bd0376436a713d34b0f7938961d4841b1c39388e02e84dd1056491c0a8436185020de4941816906c1388629e81ae9c3f00fc20a8e1d8812322e645806c9c37386c7b280d92045386e07080db1e293866298853b02ee006c0574e15809a02ba709c11102a9384608881729c1f171430e4db7812636dc0e7406b86f206d40354e09837e0bf40a44e0782e64b9408c85269c0b06743614e03807a01b2700ce0108f2120c8f24e01a3e611dc8f34dff8cde1b0a656c19f033a32b26fec5410d8537ee9e784069bf3020414392f29bef0d1c177474781020a1c19a87469be714ec23442c785fa0b1c96e820e873327b41fb439387320e4c3614df1827a15040d5426f84de06849be45678ace1b946f6c6270db137ae0f393e925ae083a6f4c6550d55379e16b82ee9bc71c4423c880e9bbf1a4437285650db9377601c841f08ba01b46ebd3bf0129375638d87df093918be31786c29ba34c349764dcf85764df26e6c06501a9372e14493369b8f14fc3614dc5866a06ec0b54dc3869209da6dfc139028204341774dbd874a101a6ddc1cf012a36de9a5875a9b6b123c00984089b670a8c91c4db1a6da073a6d7c2cd066d36b622e80949b230b943c287a906f5) (ReplayFast.packedGroup 6 0x9c00b82ed27ba46c2176c2ff27ae139c89c85870b0a01bc6ff866d09de13f444988b70cee1b0c176886f10f245469cc877a9bff01bc011801726da37fc09e513980de103c013801722a2477420c913923c24f7626993dca273163489c51dd804e005c8ee913309a60fdc2c693aea2a30194011801701c24f848ee90e309a606cc09c817b27b645429f0c419083647e29efd36d0d854f769d783f6a7b736c49f45139a272106489953d789ce22729e8c83b0f0a49ca17fc2ff215a018c9b7cf27084642ba17fc2ff075710649d042ff80c607c69b78f2a83df07c40f7870485f7174414693372666103400883ad07564d9c17f82fb279b1a7c9cec7051071139e031857907aa139c9ce8f2aa7831f049999245266e00240a5539d8af2139c1ea80631f96139c1ea939ca77f1784455539d881e1bb4031941927394cc62098fc2a53f22dc351929f0d4a19c445585ef26614ef62d085bea777018c11953af8046005c09e8139275719bc99747cb8f96210a9cecfc308263f62424c07f1091492e145943089cf4e741ea924b09ce103c37694190bcb47b420a91e289cf103c37684210836506428591dd09ce4c842f2524b87aa492c37688b70bda22aa925c6ed115622dc92e924aa74f4e549b28e70a73b0f549ce93a1883642ca9cec3d52159179645b85ef114917862f286550bc14e5606281e2a1db06cc87651b1a35a106c8d85195882a46ba8c0c00d081943d68c0825f2329404e80990f503024082809c18302fa404a9c0c70b24ad4d0637186c29ebb1b8c73143d587aa103c376850a87ab0f54249840f0dda22249a088a50a1a3aa6256853f1d513c7e33986c887ab3c7c20f842307aa1bb445b86a510761f8c08e84c9111a134c8ef4f1f881e1bb41ea80630a1a124c7e7841d1f7e22dc44485ef07da229224ac0ab08e10f5620c84170922124c24a840f0dda018c7d6850d0dda4e049ce84d701a23c7c37183d50ae53c7e3769381273a018c20b841908223f1c267840f269a506479780fd09ae019c7c38dd31e3e034431886c326ca4d0c0d9939507aa0a2c2b986d71f750f5620b841900c61bb420784111f8e5064797934d1ba64e0478f80c51eba4d0c0ee93650a1a078c2a083d49ebb06cc28780fd1a96052c7ae873b0a4631ec8068fd4a73b103c285533b8d1e4cea6f0cde1087547ce1a9929ca01b0ea421d485b837247ca1a8c351066d053e02c82fd0516216c0a74f1f81a2018c35686af0ae61ce278ed00d0d493c2e7858f1f1e0a05fc78e4f0ba73a3c2c0c08f48a73b060c0be8f08a72b2164778538da7123e929c1c0631f4a105c7d6536f80c63cbc20b8f26a6bb1d949ae4e1d8026001470e534d80ca018c7a384171e7d4d0e0318f6b082e3d8a376c6ed0d5218e445882bd0c12219a376c6ed0dd24d0a376d34d0eca4d7444286ed019e0dcc06884f910fe15d445d887506b2469a9a6c6ed00ce018c43f888509f213fc2168893111a0ef425184c30fd61ebc194934d10e91bb619786ed0d561a249b788ab236a019c9c19166a713106420f91ac9c4f389c04a53838b92470281fc68d064e40fa9c0c06326fe47bc2118fcca6874d0c03186ab26de46d49bfc419082e3f6a9bdd3e90e2208344074d918596364270fc3a51c3d4dc61a6831ea6df034434586870ae94db6011801702720d1c09e5369842e4b740a85365818a078c1a181dca3f70cbc0f151f1a3f647bc2e391f0a3f717242e891faa6c31a249455353920a1b329a1d35301a2227445d934326ba21d49b2903f0d1615d49b4834d26c14da68d3835d10f14d9643a889d26a622ec43f835926c349fc482c90510a94d76067806700ca0c54346903f06e14d0e9a988bb0d4e4d0a9adc35924fe4d661bd93578f5e215a9a1c06700c643e4194887f10ea0d6433f86cd10ae1ebc9a1837aa6a71a1c3b290f90652227443f935310e93b561a48ed4a6a7019c031857d10221ebc9a6c233054a0dec9a4c34f10f14d0e1528232a6831814458533f85fa0db48e3533b80ce18842f250e9883643a299ad32107f54cc699088a4a65f0d1c90c532b90de0ccc43c53298a6e1b0a993c8ab110a1014449532380ce019416b831aa643019c2d085e28ecb1a1c3b2496f8e2e1f0420c896ea63f09fc42547038e06123a98dc6610cca07f298cc1e726270a34247530f809a03b403c53078f6e1f426f6c6e31bd94c1614f93fea607118c980c3b108914bd62c481e0a5e703fc0c0816ca5df1a4c36d45218a424ac23eac43d0c3a1f5c3ea52ed8a2205ba975c1b9020a0542974c4b725cf0ee433352e3850a085a6a5c1b9020a05f46a552df9ca61a92968c3490356388408592b0a59b122c1dc844aa58f07548ab52bf94da28cc95dc12115a94ad6430888d024221ba935c62124bf1a3c36c524b8cea1a7a8bdc4ad22ef1a64333463f8de6492a31ec63d0c7e4ad28abc53d0b1d42063498367210143fe25a84eca1f30cbc81f50cd8b4216f284dc2db025a0bd284cc54d0a25422e1ec83eb006941ce1ac837ca0db3de48af841522c141468ac91630bfe45aa4fec9fd12191dce347877293fb182450949dd8c1a281a4e5c11d0989230693588c0938f271c4e5854d13b927c6142880e93c327f44f0854f13e127f62a4855313f940fe37686aa8fd314ec83e46478c8e1fa426150318a8611b24d8c60f1361))))) (q (q (q (ReplayFast.packedGroup 6 0x45cc8f6919f23de09fc07284350382378a624c82d00ce31248b991ed233e474c13f80e51f853126033842322de46748e7827f01c63f0a416c065189110864168db085f70bec20f842123d936c61ca93950b1636c41ca80630e56033c0628025272a076c2c686c30692094c70c8423229e415470491909c33454c8c990591c13098c4334db1872a018c395882d195b03149ca8cad03b520b620782ff105930361b28c0d2262108c89a4c49a1c2108c8724c0d9b620f541b28423189201bc070803b181a38221eac57907a9382603290e49b6331241b2806f00ca43840d980fd01c200ec20782111b621c443898579261a4b4c413812709ae12fc2824dff81c20842624c06f004605ec0be8c4902e64412624c02302f601bc1b2842302e605f48834c0d836636c24eac0cf06d927360d980e11b6120b676d84211dd91d0603393ba86cb018c0378fa5181a0d947b187411f9615e403180651e7e06cc07e814b263a1d743a188011b921cac062802301d2073c704817b030605f47898f5502ee386428786c30b0e3f3423c85588e83018c0328f3f00de3e9460683651ec606cc07e814b263a1d747e580e907aa073c0bd81830e823c4a1eac57b07a91d0603180651e7e06cc07e814b0e821dfc4e6882d1f252736074806300ca3cfc0d980fd02964c743ae80671efe008c04082851de212449cc81ce905b031400b80ad04b6019c0318f7f04da3e7c13f80e7055914760c180db01290d9603180651e7e03f44e68fcb272a0ddc03180651e7e0e247d981bf00ce3dfc1ca8f9f04fe0bf40a8874102d20d943628dff01d614749b3882d00fa3d540c78f128a3b4d940318dc90e56034423c84751f9a3f242b9851d21b9273603180651e7e16247e681c11892477c4ea8fcf0bde17b44e693bd13a1477e03180651e7e16247e681c118923f2c23c858d1bfe075c29e840f09de45b40318dc90e56009c00b83f7265e1b0c19882f923bd37fe03380631efe019479f80c5004608140ed8fcd072a0e247cf8fb31f9603ac23c882d1bfd477e03380631efe033c0628059004a0e440ed819d06923c4c129807d01be4dd47c94c4980c63f2c2c48fcd08f216342c580671efe3724395840f019e031402c8027002e009427e916d07ee1b0c229839103b605ec0ce83491e26094c03e804101be02547c989f10e3930360318fcb23be15e426b80671efe019479f8fa5019e031402c802510b24cc42c5858d0b123f340e08479181a13f499f93a108a60e440ed819d06923c4c12980df1f260a146244c0d80ce018c7bf80651e7e3e946e4872b019e031401286c30722076c1a3834903220cc41298f5505f230347c9533180c63f2c8ef857909ae3e940378f6301d238249d085390dde4cc29d0c0631b921cac2078509267e1bac90a533180de018c7d291df0af23d8c7e580e91c12372439586c29c13018c0328f3f036603f40338f7f019e01649d081cf0eba4c740b08e0905f24cc29d0c063004605ec9ccc17d1bfd4dbe0c18dbaa67f22342078063004e005c44483f707823efa8efc06323be3e92998cfb307060db28fdc66109a91f2e34f87cb084d477e26b8063081e031428586ed1f96477c8fd8f62a3bf15ec44e51db80ce4efa0f8c53f095a1352037c06f03e245b6031916d1f7e3f2c20e8fcea2db19747e384111fb1271620e8fca9033019c34a85e28cbb105c99842ed8a8e03440328063004e008c32e86530d5e192c9f592b309da137440c89c483e30bb4210841f03e247b26d8cdb10421437674593a6812f099c04b43ab8dde163a17dd1db0846477a176c06f03e246b48ef806722da019486e80cf05da22dc35390f906524cfc43a42ed8bda17bc45590cd114907c603784150832106c8f1414f80b2038442c88b7029e0bec45d406f881e009c00b936f00de0fdc26983ab00c6103c013801707ee134c0f8406fa68a01bc2a3840f004e005c9cc84d307f616fc269865b275e0bb43548508a7334e649b793a100c63caa9ccd36f00c6106420b8f2ea6df018c9cc936f21594f7e26786c2a7bb079c107539980c61cac9a2840f004e005c26983f705da1bbc9cc53d7848648129d7c0650cc219542765399a8321aa417653838fd61e24174534580c64e649c193451f514e0e9cc841927054e660318fa526db46cc21191b6a68b106c8df52e18e16130a42ec48300b2070426e885d23c3038c13f880f1de21c44001821085f70bec90951dd81a2033c01393eb25c202da8d8c1ed109544e614293449f8706fca18484d909a4c2a6ffc1731ea91c9e22c843a89cf0db47d940c180c6030439342ff804e005c336866b07f50bb626993ae80df01bc9eb82ff00c60bb42738fdb05fe4f5c03782ed09ce16142c38dff0822018c22680631ba63f0c7e340c181a2018c01393eb01821cb27e1c4d327bd37fe9eb82ff00de0bb427380631fb1139e2078063004e005c20b84131f861cbc7eb84d307ee161c9d742ed80de4f5c17f840f00c6009c00b872b1f963f342c382ed083a4f747df42ed80de018c7e7406fa7ae0bfc273806700ca01bc20f8421082a0bb427784fd23d645bc8708589226203840d988b7112619dc34f8839241a1fb427084a7112e158445d924b0d990bb620a841f00ca008c00b91eb21c2162409c913102f603840d993db229d01be9eb84e705fe44e42c3806f081e) (ReplayFast.packedGroup 6 0x174a94fc5990c2a180a938c3c524ad49ae1a08e70a4474f449044e498ce63922518c121146148662e48c48a3cf1e5c90241f786a607da48cc06f1231478e090917aa3bf2c048eec605161545ee9c184c8830b07240c251078cee1a8c25182cb2739436e34386dc9daf0d749c893ad0d953a6e94484c49c8b2684302899c8fab12043ea4e3d8a7a4b4271dc67f1dad36de06d8db69bf306ec6fc474783761d1a718c48b23cd25be072896e9c47017c86d4e0f8382388a163c4851c1d025e14582c68087010c04b465d88361972717c1bd25d93776336917a9b5b037c6d64d39852a4c5228dc4a70a35303606f8ddc908f0a1c423483581d220da419c143106920be0738832905711f4417482980c220aa40fc03910511ce623a8c0c8a3b010428e44958a861252396c35924fd0bb61958e9a82c301740b040c181b2207a013c07f010638f471d80811c624f2471794291c8a196c3299106804b0094067825900464acc988806500c6192c24d81050e56009c35780d1270e1cb423e80c100ce1c7c13f86ad05da1ce42bb84d7037202dc9a7935f1a720dd28cfc34521dd24263078908a33b1b8c93551918dc249c28bac22d0c6945be2e88702a2db01fc0408e4aa29f123414e80d4a20f17442f388aca20b1c2c90550f983ae455a874c68921f143969f88001001a408a613c0ef184d387670e8212a1bb199418d49e9871227a2381ce1d0e053f5624686d70ae53e6e0f692e29f0f15a40a04f758dca1b726d4c6810cee19f46d44f1988320bea50ac0391429148608c85209c2b079c145820e9bff03b470a4de3895e14a26d8c66713da32b62d48034989319cc95b86c8981b0e9c22a843a8ed307cc3b44a1581b228524f8c1190a4a4ac24d5c04b083a16e41e748198912148c2b9470f82224de2353c53d06923a2a31fc28101d6488a214c0550159100e03f810503724bc21b2c1dd0c7e076a11ec5d1262501be032806f00c608f49a68f42847b0d940378065083243a2037c365047a105420c841b00de478a1eac53f09a90e460c780ae847b01bc8b6414f894a130a037c36500de053c27e84f3181a1bb20a7d34500de1a9c0a7823d081e0ef41b28065004e005c1fd888d26424c9c27b889d0dda151c27684a109861f8c404858280df21640a7823d081e0ef403780fd06ca009c00b88b707220fec284850d111a1c3c351883b108220e43f187a507aa22ec40c93211156100c2f68429007626ac0e081bf109926ae26b805902961cec37c806700ca45d489d81ef0b1212842764819804e005c20783911d760fea1c8c8b7029e08f41c8889d253e36c4421458da72221e22acc03b1bfd053e2ac858d253e210c40688410f4a22dc2bc840f0a1a132c28584d7036608f41de836500ce01942be854709064ebc27688190d321a4445585ed0852053c8ba458d8ab215e42078365004e005c376854709ba224c27993af0b7e0fea2acd34506ca103c0138017113a156435384f709fa4cd4993455980de227420781b3077a03f41b28027002e22dc1c883fb0a12223426b814b0e862004387858d0d46120c6f18558905b1294757470f8ce219d499088aa8b1b103c03788b70722142426b888d10b206cc11e83bd01fa0d9403386a31076210441c87e30f4a48341ea88bb0d9a1b243098485051e178477888ab01c2171421443d580ca1a442b284ed0942130a1c8c39106ca103c03384ef18920fb499384dd09be22942f085ef0c261a7c41c920d0d924cec45d439186ca103c0338027002e0fdc1fc8edd09fa312499388b709ba137c2f093210c261a3c45d82ff8e1e1b2211ec40f06ca009c00b82ff07aa227411e83f91dba4ef4993423d80de0bfc1ea80e903660d9420b841900c6114c1c88f1908c63f5411e80471ee908f61b283a900c6106420b80671f0e01bc07483d510b211dc07e8f75240608f21c8c04126dd0bfe1b28419081e4d141c8934305fe0314013801723ba07749b28f9b0b1a4f7c1fb458da3ba0bfc90c439187220d9420b8419081e0bfc9a2806313e2477478c882d03ae32b21c8c365083201bc9a2858d0722437427793430b12439420b841900c63f549bf845709ba26aa872c08d246d4376267840f05fe27c48ee93a693e310649a14391881e0e4401380d127d601bc1b293450b1a133c20c82ff13e21b0c9a18f9b872e4e524f8c41926ca4d0a1c8c06f06ca4d142c680df0082106420782ff01fa0344031802709fa4d0c2c4937f09ba0e44225458d808227c21c8c02701a24fac22980c500c616342c492150722076c0bd8191265e0254198872105f24c74975815103823d6a4f8c40f05fe106401380d1011a43749f5801707ee1184872845301be01f420b8477019e0314033806300b200949a18f870b1a162490a937f072207040ed817b06920254129871d13e23e6a872c40f0a1a1aa49a193650d8543762078027002e0fdc06290dd246e150c0ee9342a1c30ea490150dd804e005c23683f6a0ab4b3c2474fc382f605ca76dc52302ed38660d980e71de1382617c8ede9bc712949704db1901a160a624c4ef1125303626e88928843070426e814a86cb0d949b6806f06ca1084606482d818a005c0ed81dd015a162c31f443583820522210c421019e019c416885918920e249ca8589086a108c8b7919d23d609fc07181c119e64b6a21ac06700b2)) (q (ReplayFast.packedGroup 6 0xd641bd4ceb894a128c67554e7803204f4a4754e590a64db261ac67d186a1b22a71c0c90aed504e2a394129cbf1b9429e8e5f0db132b65fa94729767182c5d945a78b4e32b2a70c3e108d1086e2d4821aa6e31fb490684a70aa6138c366814326e1537e1ed84d4986b30d427154dd81d21c1aa6dc6f11072210c906880d253a15fc1a693a3838a4e8aa6cc7e3283d4e4e3789392a9af1cd4723ce4710a553563028aec993f08041658c9ea9a7169c2f154458c0a5112a68c2cb0cfe205aa67c6091a01368e5e986091b4553369d48496a9971b8ca654bd98c1a18145ec52998cf24a62a65c6210c6153261628634993f1a1464f92e6a97b1b8486d94bd0add5106a208da4a98f05740d454c582660bc2a61c72d24ee4b9aa60c54d0a9e2b72a5fc3c5029d52f63709191091a436aa5dc11d099152e61968764a96f06a40d58053027952d60648574a4234844351541f90a2507a5fac4890f892d6e5ad860917e952ce09782f4a83f19f42a7941ea9630d349d354af80aa06b2a56c5371d8552ae84585bca95319ec68f54a78a863b0aa52c4890895528e31386308437086c2f152a98a8e1b7292ec6970bc534d633c8d34988f311c307860716e9311e6238b6b8c122daa69ad2a9029d2ff692e86a2976f2ff43078607176d2ff669a860917452d765ae8bfca94306a40d680ef0161520600e803307ed2f360288232905b20b4a4086070c122e9a5d4cba917992f265e48d8e9ad70b2c33c830097732ee46b5549f891215d24d0c9a100de182447f549d80de2212a4dc6730cf219d4635549982ae0c52a4bc7c5292b12242459420a92712342b754918186078c6f8548f810e02140d6548d8cf219dc615548b83c606aaa44cae308662b0aa43c1a9035a03bc0f154858522094aa0bc0d30add4b5609392d5039d35761d8844a97b72f6c303860917652f6e5ed860f1abd0e7ea0b8d5c83a7074c1cf54838d2e08842d085dea9032f1c3078d46a51b1284322928ca6b34d64365547f8aa63c7a5d4c6090c0e2ea2a3ed36d06b24d62a3dc11d18d951e61f390cca51b4a3426a5477a6fa10b2a3ac3b1089d50863709420a8e70554276547195fe51be3068a54979b353c3078bcca8db18345c9546b86b21cd2a34c2290bc1364e62d8cf706b2364aa33c05301e202b2053c53f014d519603c8238814f029c1f78470a8c7124c2be4d778aa635da996d32d0d4551862d285bea8bf1664a18545d83b60eaaa2dc48b0c6951661529374a8af181c69d5455839241ca384c7090d412ee63048bb8a8a74d3422754518c260a9431b544fa4ba4c2a6c8c3591b2150961529424a83f507c364544d8c16351aa25c2bd034d512630a867b0d914a66165883125312f263048bc8a88f181c5fc4d458c0e3512974c1c925d151163068bdaa88736943058d5ea88318245ea543f81de02b2a1ec6490c9a1772a1dd38f27cd50e62458630a86f184c31a52a7a54e1322a1ac7cf0f8550ce2a786c8a86310142f686a310821f242e954278c0a509aa17c2cb0d061c129eac2c50c714ade2cc8615256d3a1e2e085bf07e23a1a6b3d3d5285e18346b3542f8c124f565da8605176d4e3e9c78638966f4f5431c4b119622182459b4269a5ce09a41bd532789464c9c939542b8b42502634b940896332c64302942a96332c645aa542d84021e9e3d39208a857183458d54278c122e3a604c6051633182458c4b638dd2508a0c5c08d03152d7e5af8b630c1a3022a12c1c50701279616289e4a8471a3419486aa96bf18143048b5ea8431a1c36c541f8c2618c2a0ec2a50c692c4e3038b12a8370804973c2cb05c90ede1db92e6a82f181c3048bb0a82b1ba43184b5d8c12181c5ae5413838a0eaa6a9c2a50c712ebe24580d497572eac6a9860d0c162eba6a9cbd10c1e354aa08c60f167135765ec860f1ab92eae30386050c122eaa5fecb630c1e2ff2a07c487264950361528270a817048499754098442178a997c63d265d501e15e8270a5d30d649744d4d8c0e18146a653f5a7ea368aa02c6070c0a355266dc6070c0a336a9ffcdff04f14fe69fc844aa7fb4d3422553f9891618da944cbfb0c0e3022263d289098d4fde15e8638a7eb182c6ae53f38c0e336a9f7d3ef1812182c5fe53ef8c0e18145fd53e7891618b26ccc6051b311e9e16587a6a7c70a8c31b4e4d9c9e39348b64e7b824239ea9f0c6ad0d22199a9efc1c915e5179e34a85e6a7a301e411953cd825600d29e3c1c9146d39be29f83ef1cdd391e3398e46a77f0c9418a53bb869e42129d3c6e121b5268e03789a292f701bc4bd53a186b242124d0c06f13414e7629f83e1026e13529ccc02f006209640699386a72b057472553918062007c09e4e69815639a43524eff8cd23bfa9c1c4b700694dd69e386a2a6df0af413c536d8cfe0d643655365823a05740d64e698a8620ec3f18e68a6bf166433a93cca69f0d4c985926d1b5d49be9378e42a5371dec94d930aa687122c14e9342a69b0ee41d885bca68b07ec2df534384b200cc9c3533fa4ee1b2a99ac3e321994cc60888176a65f1a8c74dc83b0f0a1f8c74d5327a52e1312974c78724e5426697493869cf339e484c5321824228ea84cc4a521314c4e25c8666a6231a1c6f652ed8972054c7534a2582422892971cd9d0a9a363a970d20d0e593b3e3348ecea5a31b8c36f52b7880a) (q (ReplayFast.packedGroup 6 0x39c449386a310721e2c4968911019e0dd448982cf06ba484418085c70ba2474a738c69910ea19c444e86a310761e143489597068639c444b88bb0a9a536a738c3430c92009429b8e70ab2f4ad493955958d22019425a9594ab271a64ac955958ad213b2ac9c32126455646033916109ba459aac7c06700ca563633186550635562e1668704ab13038c070837eab0f14cc36152ef8dc64bbaac2c2cf069e0c02ac1c06700ca1a5c92e8663063d53ee2d0806729f5560614e957f83f209624b7c47712dd38062a38e009cef0cfc73b54e18a7e5382a59c34729653d763568f5ca1f31bcc87c557d8dd218e2021c0dd0085436e37090daa9e314dca7855798212055a9bdc05f26f54c5e02e931686c306d41b046fb80fe1bea9edc0e127b54f0602e93c0aaef06cca9f5023883e00fc036482792de106492288270022000c8115575857a08e29f3c6e50a624f9a86dc6870db20a8c86d5573809e01e2ab8c34505dd55be1a286c2aadb015c1fb541983b25062729ce530d4155ae37286ad0d85395e3138e56a7c70a549f155698c521b7aaa4c6e50d5a3b12a32c297262950661b480d4a7cf15842c74b37966e18c24d0c54d24fd158e3358563068e487c2df865b0cc63a2ca0c82f492f7021c042954892af0d24055936e8ac726842a195690dde4a8c31c8631054a184c9f3895707da158a4abc97b134601bc4d389570ce60d4c9ac53e78dde4e3c31890cd27ce11a22b1c9a12ad21fa43778639058a4e3c31892a32a1e51841ee80350a1203542b1862325da5192ab4c9a10a1a55461f685c088df0214045846eaa8f021c045852ca8cb0cc4aa380c7056e5192aa3c331044a55b41628230a9e7021c04280c329e5545e15b86250c69543e1f885c0934326841a482bd280e543c31a545381da02c29dbc5a307be16f274bc5c10b7e168c1fb49a1a77a268474b86ef254218cc309839f17b64844ab58b929d2f26846c385c113423a5c2a092a12486134cab481af2a2e031cab8524387e617024d0d3bd2a8e55bc4d085a504320b740fe49a185860adc2e089a11d2e0fcc1ef8541248655d401480230dde0b14161923b075607141528bdb073e4a1c42287af07022e4eaa88b92a48719ac74586af28a64eda4d0d56f2a8e0adc1618e9707be0fcc9219573292255e409589a12a3255dc01a524387e60f7c15b82c3019a0344a8c83712aee03441ef83f3019a5464921850b0d32054c752957b844e0c7a18cc6630caa0c62abcc3f3058a0b0c2a09570aaef169410c81fcaaeb490cab9c62d1d0955c605881e3035d55be15b82c505863a5c2e085bf07e61694112956d866201e411a556b86a62deeaaa8b7aaad3552c058555f86360c6410e83709d2f3a5c2e0555da5f21c4a92dc53724b53a5e28686ef1d2e18e22edc5db0ccd3a5e28682c52ace1ad415b853d077a3a5c33585bf0cc619541cc8019002e5574aaf81d50322157c29455678dde14f4ab2c66b0d86558e32d85beaac31a542844a7786a629daaaed55d17b5557e29e80d50abe0eaaaaec39f250e20b641d882d176d32161f98c84896712bc25992b08bbf4f242ef862504b1545ea7e9516aab7015c09e525ba4b654c401a4d0f891a18b2664ccc91a1d36a612c829d0c6912de25b83ba942b28547d04d7f9b5235faaacc27704f20acc12c554f868e06bc0d581292a9d4cfe1a9933f066545261218eaaa0974524825826323052e4e5c98607170d555e12e837aaaab183c3048c9496f72e0c3038b7aaaa709746d755518c1e182466f554f810e00d2aa6c6bb035d552ea8e8634aa93030ca455541811655025b2c35906a62d92a78c17129e1551e1488254a2ef12d48bb554582ea14aaaa1d51d0c6536b60228dacaa830ec401a553f81fa052a700c47f1c0154f69f580b6aa77055c18d47878f0e0b92a9cc6610a59527ea4f852caa6f0a8c3165527aa4e2f7274cc67f1d31216e26e885a999333241a78c70aa6b0d4c1be431d85ae0c72a99c2d722ed0c7618e8314aa6314dc25e8171186e53dea52852c986f14dca7b8529089605c492149afa5ce26bc74c4c23984630da608c353182154be01d806caa5b0c6ca95c1150ccd54a60638370aa4f36ac1218cc8a3f347bc9bf91f8aa4b105c2118fa4a6271a6498955238b7e198c2d185a505ea54860948034aa3f0b6416d8034990b0d1c1ef8c84aa330b74a8c551d818e0324316551b896a53daa8cc2df0069545e31686349e8f3d1c26e8fcea55f4abc05b52118ce6484217fc67305fd478602f91e0990b04cca894c37990a0d7461b55158926160a9dbd3b7016d37ae0728deaaa27426c17a82d90069544609982f6aa1f0a749a2d34504b1543634c84b905be199aa85c4a70aa64a4a60cc6cb18321b22745c53d1d1530669b683531836153460c5509815640c260bc35306b2305aa83c353066d53061a78a9c95cf5304573855315bd541657895038a922b92872c06121c930a663b835d1851308e1ac8353184533ee67b854d19f554063c78852a9ff1a34a7c4eff8a7a3bfa086c10d021e199aa7ec0c903c553ee34485e2a9f30b7c18b54f78a6e149aa7ac2cd0596306aa79c1e3034938f60ea80d5013e38f2a78c4bd0a5135fe33a8d7ea9df181c5604443a46e38ac2219240a9cf00a4a7353718cfa4dc2a76d49b0d3d39de1958e76a9d707142a39156a9d3) (ReplayFast.packedGroup 6 0x2746304861c935f0ec4a52499b86820aec1384997a61e08ba254d31d0dfa12a4a9f49758a6215842944969821205624aec5331f0d251e8829256928311d424c493d865a24f417786bb127f37a42df493d8cc616fa498c6ef0c6124b634683232515249e0998ee092331984294852d07725292488d2310d9923fe35794ac91b7122422448d58ad2546a463c54729620df2452d381250d221633f89ae8e6717442e391b68ddb19fc879927e8d1f50149fa458d833e381204cc3a908fa018404181b90e624f2c0af9347269610ec9d98163013116060758498875f016c99e438582da5574036438188fa0ea4203423f871e0e1436141eb838235d20a2c5331bc50346449823f0702034437080170dda151c36e889d0a920be40378025110a225c27f89d5028a0d0c4964145911a21bc95a932681a308fc17c80d10662019c031823481a322dc2858507047e1a1439980d10a6616342c040d1847e05140a383810dce22749058843101a20e43f6878b10761fd43cb878510de0b2c42c8685002e034402c856f2b2e225c36e84a724020d3443c932b0afa15fc41884e108fa0ebc6b58daf0d1e07ac0748285008e4bc22c0c86f0b0221e2399c3810dce22dc90588390fda20ec3c2823f10de0b2c283850b0d0a005c0689225069a1b742a3856f09c614cc2c6928c8da70d34954460181c601b211fc0d1047e15bc2a386ed0a0e14cc437860110f11a6e37186dc8d1f19dc8a846718b7a229211fc89d10ea21e411f8549112e21bc5b185070a6618060378885116e141c33b85810b1b0f84acd45818d3a4544283811d1d5908fe0378381113a031403280630dda22dc43788750cee482c840883b1072210c0f1887f10f21e143f6880d0b02454419992850956011c28384bf024e1ccc11f930d0e2e01b47b481611e890e062c68893002e0e04338889d0d3a03442ba88bb0a9e180417f83310c263a0a338c89d1176153c17f861323b518069058839241a19dc03380650a9e1cd417f834d0c260c7c16491f100ce01948b890cb0b96136c3824381913a482c41c920d01a215d430083811175180644e80d10aea22ec9058839241a019c032854f0e6a0bfc8da9167069a184c4cd83150bc2250a1c0c0670a9e0e0439a458d913a22dc201c9270dd90e064cb916684d7135c2834017802e09ac37688b684d7005c45b868b0d0e486200bc01710fe09ac44e8381112e15242a6868e8703227420186b90a6e19c435188450f5e21840e48d530701100e338886f0d4620ec3cb826b0a8e195c294815d0806180444986910b1a22ea300c01704d621bc32b85470a52057420182f90d3a033c198836d10f20d3c3694403913a19c4351883b0f2e18042a7840310e9180643a86990c0251ec4ae46018d321a6c300481f869e25d2369c065219e13748d146d186a624c22c0c8450f5e210c40681cb0b0203ac1c044ab81fa12ac271469b86a62572135c26b002e21fc952835310f109ae135868f91761a4444946018d321a4c4ec426b84d6100e34988ba84d722ec338869d002e1a8c41c878b06621a3c437887f115621d413586d10daa21e41a79585235617448d1426b80ce019486a91b522ce136c4558ecf10e9005e00b88bb123209ac93582ff0c26019c48c869d002e23fc2f0869a84d749ac48c806700ca4efc1a692a483df1a742834017802e1b4474140179232227443788ff0dce49ac3248657002e07bc29b891083df005c32b802302e614a429986710d2607bc73888c71f1624f20f7c2cb256a31b200bc6710d261a8c41d87f5018a005c2018341068602b40f7893f128224c44638163277107be03786710d46210c406857f0afa03a401192b110721fb41bb82cb0f4e31b402381ef069a06d413588db11aa129c27182fd21f909ae033806502fa060c7ff41ef859619c434786a3107231b43d3806f00464ac4421880d10760ddc03188970afa03a40f786d3209e3ee4881818104d6207a201c6710d1e1a4c3518843101a20e441d8377273a0d34369857d0afe03a444b81ef0fea1e5c338893f1262129c90082cd1b5e20c4300894683df01bc3f6878b0fea1e5c3c2805905960c0418193a313a225a4253920127721dec1998daf09c207bc1d4847d008e0a1420153a3a74606cc3fa878500e61c4438b930d0ebe0734939817d277254fa9d1c0631f9a17447ee539d8dce19c43518843101a4e8c2bf50fd80ce018c7c290fd00da05f49e2526b90de227448c88ff273a49aaaccc12124e5536e08380fd09894e7634986710cae1a8c41d878529b6566443a8017004604dc037888524e64ad4299939d09aa566e44483e70c162292a6dc6e70686536caccc8932b2f152444b54db8c920094994547b859a0ce2935c89d11fe249a90cc92711393b3e2e792989ce31a4c1668930933b128c270499b8ba248624cbc06505fa435248cc8ff1232141c47f889d0dda1a1c493492d8a6e3b3a493c8bb0a9e224a48cc8ff113a01bc45b86ed0d0e13fc4cd854f134d2446488852892270f9c2de4911804a008c361834302e523fe48888ff0d1613c44d148ff8d322444489806f0ce213c449d82cb123223fca3d81f091ff244403784f111fd246603784f10c92246447fc9970c1e23fc15fc6f1057e18e248cc06f004a0fb429f899d0c1a49ac47f491389e22462488c68b116e1a4434a86990ce2)))) (q (q (ReplayFast.packedGroup 6 0x4ccc20684d702ad05962e18097011602140168019010e3ccc7838f451e82144424181bd0752059421d87d10fa64ccc3a5840925e6103c2098f1b1e7a20a626983fa82cb022c7a080851e0e115c7a1414b82c6170c04b808b010a01ec04480871172059491c8963105238a40a58f071e6e3d147a0828709060ea47a1877180c2037c3b8482982ca48e44b180cd005a54f404580850032022404386fb24ea20a44248f0f1f2a26640ba85750a6a13e41fe89491f2d2666044808b1f2a0214787802d003214041fd89991f21212637d92750b86022c042802d0032021c14383351e123d5c424850107f63d4c4ccc46b0cba2662424c08701163d5c1d4847d0df6018406680c300f605d42ba853709ae07742068f591e924f3c8d548298df649d4066802d2a7a022c00c8087109205d42ba853509f20ff44144849a4ea00b400c850107f620a632e89588df703342b984f70aed052e0b2923912c6170c0428089010e052c78b8f5b1f320cd414386fb0f7a4d1c7748f728df7022c7e983a908fa021c7ad80851e2e0184061802d0032102420784131f8a0fe41fd845309fa134c79692a30082078c4248f688297170c045802d00320224043848309ba052c7ab8f95066a0a1c37d840d08160e942078fc107f649d427e84f3138d1bee04580891f2a021478a87bd268e3ba47b8414b8b86021404388290f7a4be437d814b1e120cd40828e2e8df720a43e087bf248a137424181bf0112021c7a681050a224bac37d835d0ab9052e2e188292666120c0df806100f6021c143814b266e037c7ac49638b86022c0438fb51ea2258c79d814b1f71258e0458fb5010a3c44016801912c6140427e83fb0cba3ec4235899988b226624b1c08b1f6a021478880cd005a54f400c808702ea15cc2ba853524ea13e41fe8fb71293197422b8998829706e408284dd10521f04922814a82cb1a241948164864f0af4139416382c61dca0b2c2210bc6198c18b416382c61d94509808b01123e347d386210bfe3eba0b1d5ad02c60c9c0b246fb8112021c7a68f371f3220a44b18e2e82c7058c273c6210bc1058e065830706d9025e0458089010e3f247c98f55012e139c5038fa502c643a450985ff0df63f4436b90f313d649d429a8f7f1381058e0b186211f3d058ead089492a8e27ac0438f5501123e4cad3897302c6568e19a8fb29293032c32b86611f3e178c87486d7060e0dd20b1c0cb12e60dc40b1894911e156860438f5501165692874c0871eaa02247c98fb3066a25ca7cfc0891f26022c7e48fd10bfe284a7bfc9b52b5656a237dc08b1f92281cad387e9264e26d4ad589a507863efa273c689251602247c9808521d20ca427382271f3e09cc7b7825d10d5139e2e180891f263dfc89c8767268e3dbc0448f9303da021c7aa80851e26032c131884709cd025e065802b2b4256b4ad188a90bd60cbc19482251efe171c7e880891f2607b4142802902aa3cfc0438f55010a3c4c0458fc90186221c04b8883264e3ecc0f188a1181e3d8c7e681cb02fe11fc37d55ad9426181450355ab805a00644da83fd086649d44f55327805a00643f493270859569e50d8a070e560334045802d0032021c4fc95a702ea15cc29a9275136a0ff44e095a9878e3efaad3c0871eaa022c7e690f30a9e27ac4eb84b50a5d569629590f313d5568e3b2928b019a032c015868d0c5a08947e885c71efd568650680cb005200ac5b18225128a3dfc7d2832f02aa3cfc17e84e6ab3f1aec9fb559d84420af4119930f2b37361c13c51fb8a7e0fb48fd8e92ab2f00c425d81731c69561e13b80f1015d55761a282709ddb374c7768efa9443296c53d81211441546e334866d0a11541635b86389ddb10647764e2782f6389aa58c5230add053607e814c8427079c10954ad84fe123aa32d2f70f65489e23b92270701389e06f838108ae389aa29c1bf2a7d408e07290228adb15b46f648cf8c0e233aa07c11d0d7a1afc336866f291e4192a06c6290c6528b65338a2d02422b3a573cae72a0a2beaa02c697063d4fd6a4a93fca78b45a486b82fd23514e4e1959392a3cf479c3d453bf869e48141bd823b28194ee604f82789bfb19b41a48dfca767047478e4d8b803a362a9d1caf3273b181457b5381891a519299ec33104614c9e1fe84fb07f13ffe0718ffea60f19b435795869e3f153478f52d581fa06cc96a43a7874e10f498383cea4cf0134a2951dbaa7a0ec405b50f1a4ae128c933433786ba0b3c19b501da3b643c480e526b84ce037492752318efa0ab290cc54109a947c61908de6a3b7060c80e4de9a34617248ae4d098b9237a2640c6950436534c01a4c339a1232041ae8c32a2df12148b751b581b201b28d5c1b501d21cc28b8c29d04b141ee9ab9072a0ef41dc7f9506fa0de3f9a83bd08302fe41da837d06f02fe41ea80ed01d02fa403a878c18121e14546082814aa20b043409b5103820a05b287ec4890a464c02879cfcd0a223f2285ac50f09124c02835d06b216a137485750cf8036433a19cc2cf0671402e040807f20150aae0f4825d0555433e01883f8a19703d431c5081806600c417089ec9fff09f415747258f721c927c5ca6b14ce153c53a4ecf8222055a738c04f0279381607981e29bd338fc2048de3801a004c4254d7584fa503a51dc54f13b32a8c0e48a2c93ab2ac457d81c91475) (ReplayFast.packedGroup 6 0x252c3e885e10bba09cc951890d06c626441a78a13048640cc01c80d9011602248c48e25230d09ce04280892ae2089c13945dd8cb2198c2ee47d1812e1e84042808920e2252c4b992a3121a264430986211426286c1218337275a4db23d0c32105ae55c49de87a0812f023c04b88b88f4327744864727807217dc8da86fb90061c6a26fc35306b224d204bd2a3019602140148019010e137c37d8df1034a1aec08e813d28460db493a809709e6220c45f887d10e6226c43b88950ef6154c9708782812f025c9d346fba54600b400c80c303c613f428087e907ee221c17dc41b05f5137e95180c303b6006401481370df64194042808709fe219426f88868df700640148137010a021c4328247083621cc44384f909fe14040ab88951122228483184dd252a1fac3f1878910121bec81f928511051bee939887689bf106c1234097819a49d427e84f30add023e0478b6309be05ac04b80cd0196284c506890d0df625cc12187270c5a1dc637186388e4f25cc4c880cb011218cc3718a1b06e218541a9918c8df74a8426fc08f16c60af44fe4099869237c204bc08f2856025a047c097277a023c04b80cb010a0224015822509be1bec95183630ee202643d087d104c623e447d872711f91f467b785c91ed91e867c985c91eed1dc61b1808912d625144c48a0b120e090c1a78f8e8df70af404744df845a0b0c2df86552516032c1b6802b044a252c4c88973141a0d3c6f44459a1ea411a123d01320ed026678985c91e19023e1b180970116021403d8089010e4a8c22c86fb10be252c5098991247225cc26f834f1ea23e3c7888fb51f3a3cec1228243048e037423e83a90372041404c845125e210cc3a5808f02d91c9e26f834f0b923dea37dc6fb0dc218e237dc097019a032c9de862d0dd218ca26fc089010e3e4cad18f5488b3030c00c8079085617020b5c085011209ca04bc09702d656b21b1c0cb25460db20b5c6e9019a032c0b5832d29721aac32c86890c5a3a14177416b8dd203340b587650d561a2459b416b8032030c03c8029045a0cbc0b5836309fe39c21b1c085010e06940d38e0482d70cbc1158019018601e420781db02d613fc832416b803200a409b8865010a021c4a8906f20ee172489c85f502cb200c3b741639fca16e47f8414b8a6214b204bc09702c656b43709422812f058c0a5809716c6283204bc1630296025c2e2816516c605ac4ca860d121905ae50d8973019a032c1b8899106a618b47de416596c6281a0b1c14b012e058c0b5816482eb032c066862c82cb032c01582250112021c7bb8f4b06ea3dec951833512aa24d41ac897882c7032c0158225011602240b281751f02058c7c485c5141505d62e488ae82cb05940b5c5c913fe17243028a0a82cb22bc065802b044a059491c8f3482cb032c015822501163e0423e80851e1a021c7a580891eee1b1403080cd00f604140dc81651f0a1b5c7bd8287066a05ac26b81750ade143c0b7874b08a2037c7c141758b123e0c7af80df02fe37e20b5c0891eee021c7a58f7b066a0a1c0dc810501163e0423e80851e1a1b1403080c300f605d420783810f7a1f0499992f90f424cdc0b5836301b605ec1bb81db1ebd05d60448f77010e3d2c7bd8335005a00644ac85eb0826281c4e78f7d09e60fea0b2c0871e9606e40458f81075211f4016801909ba14442ae87ff0ffa4ccc63d84070876103c209845307f23df20b1cf770bfe3e220a5c0cb02c6052c0b2869706e905960ba86fb02ca050c0a5834d02c6025c06584590cc213b41ba8b630b86022c042807b0112021c50d89eb1426275c26f84dd1fa63c5c7ad8f9908fa0ea42ff843303723f744da85d90fd23e144fc82850ee24d4a22cc5e30296058c065872682eb052c0b180cb0116021c0ba87d10a5d05d60b1814b1092116493a86af019a022c04381750a6a032c044837506e240fc4ca8a07138226d45098973121a0f1c1218f909093032c04580870a6214b43e8c6570cc2178c393c22106e9116693a80cd011600b400c808707f60ff471a8535096a14ac993857482cb058c2e18097019a022c042802d003205943e88f071e821bec28792750e4e15d422c8f3d264e0fea22cc3a908fa104c22c8de108111c9e93a850f01163d041d4847d010a3c1c0168019010e135c25a840d1c6a1ef41fe8c7b0e4e3cf237dc163012e033401680190ae615dc37d84ef09ea0fec32e89a48fa3052c0b184e90fa11f4e0bf81ce8fa303340458029010e05642ba8577061e14c4a9c925c82cb052c0b1808b0112021c0b28f4d1f2a3cdc7cc85110fa505960b2814b00521f440aa808b06123e9a3e8c16302961f4c04b80290fa210cc42481590d2e0c249458a12909325243e9c0cb06ea022c043869706120c3c92e86610a5e4a2c4f547d1812e0ea423e814b02c6170c01487d3109210ec3e8933326e6103420484d70826056417c830f1f363df2424c3a908fa170c014808712920564424876f279e10242098f530a223f124a4c3a908fa170c065808709ae10343e192cf10920dd23e9c097075211f40a585c30052021c3e98949081e258c20449498a1e052c0b185c3012e00b40148019010e0fe44a489638f864b3c424815492930ea423e85c30052103426b815906121fa44f08faa90930be41878f9b1e9614447c247d3875211f4014843b0fa2)) (q (ReplayFast.packedGroup 6 0x170c4108ff29b8720d47fc473781021cda677d3c1080d33262118ffa99871f7c24b4c5981ca03a462c4ca7882236f263ec0e701c631667f181631e090abe14182ae98a713742054c339fd630c61138fec985f03941d7484f8836172470e478184521e047f5416382c6085e1158fec82c73fcc7f38ffb0b921d147f88413074a213c7fc848308121f0c96791391fd2058c7f6822d1fca085c7f541639ff6058c7f94b67a86a17d210bc29d011203cc0318ff716ce0352005c1bf00ba0bf4005933726ce4dcc00782168017002400593688eef03ac13d829f05363f9c7f48fe5227249343bb4c239fbe0c3c7f74c1f84fa1dda0e8c57903a13076089952a98374b5c0364c0f870e303a4d8c1c1037a26c2608c29f1bb6376401781171822199c989869504493046017829f0bb20c1c1124bb3a5ee0c1c39e8ff30b86102c5d8c41b1ff52e5623c9402970b018c07a80d496f30204143933686173fb41858fde909f018c07987451fe23fcc7fb83a508ee10447fd802102c6123406a827b053a0a847f4884f1fcd2dde20b8ffa96cf079c13f847701d612342458ff91fea020c5b38fe3036e2d9498f4b67810611dc03089fd16ce1f0c99992cf266e083c0e081bd05f226c64d88fde96cf0ea42048b658b923fea53bc03d1419287601e8e249437006c9244a0d81ca01b20b1c7451fe20e940b18ffc94173fac1168fec940f03ac24e49ff8b92123a4fec41908223c143a28ff08eef097415645f386163fb20b1c5c51fe2058c2098ee5286a17ca125c28904961ddc30e4307860e3fb24f0c0812361277676f8fe893af03ac146841922dd274623b8ff6939f11ec7fb49c78dae485a412c8251fde06ec0df8fe11fbe148c96448259bb6376436b823f06e11e067fd8581850603ac2c082ad0b8a11dc3c0882513a11e0614180eb0b020ab42e28417102a18342f945818b8a105c14180eb08ee1df43bc878126661f343ef8ee50816187c2c0849d07460ea42a784531fea52947fc42c79fd63fec20c828308ee03ac7f2803d00da1c4438d87cd0fbe0b1c303858093830554088815b1fc206f44dfc4e91ff126c67098fe093330abc7f54995847a3fca4c8c34904a126361a4809f035d26263718e570c6d25e6528860f158d25ae3068bb292c718344acc60b148d255615e955c92a340748164945927225143068948929730cc661834f18d525266338d05069e32fa4a2c60d12832504618835d18fd25061ac83531839137e619835909bd24e649c8b6716f20d745ca493996ca2ddc1a78b84926b234ca608ab091a7234c544492998463322490d20918cd2476617835d18f9242607081cc920f182c5d848cd919a2b6a480d5191d4923f65248a1d024228f247dc54308d123e6371862c91ef039c4b248f581b248f2476c4551281239e9d4849891cb3bc49e088e18022101a469ca7714f1233e20d8726919b4c8453a47f7894a1fdc28948c586a60d6460d48c19466182c51448bf86b23042457cc53193a0d3c6744887994e31641a78cee90fb19f4a544873a4f64ae23f2c7e5029d21ae25184c3a9b2130a432c0f50fff014403c44df86a6307a1cec41908223f1a0eec01d00660fea0b5cfd7083647aa04cc133068e1504a47408f857a05aa010c099233e023c00c81dd010a00ac010802d0132553c2a18882813307740478887013223da047c88710e607741ce87ff011e4a8c43288bf115e137c43e886b06424a42435c345229621aa26fc7ff24ea1a74065836d20ea137c46288c112f123163ff80cb06da41d493a869d1272230680d92610a0d22fe0ee839d0ffe254445748b9a41249b490248afa33e2302432d2a3119a25444aa919f10ca090c4c648659cee23f21cec865073a22a6042808920e2220a1cec865110e07740148019026e2484462891d125210cc1ce4865811602143f4846d0a7e22a444d808b010a11ac1f1840f003200a4236853f02721ae431883bd0fd2114c0ee808f0d3a021c4328951073a141c12384d708fa22fa432c613011e23844698865029e18843f088f5241a3c7a454c08f11171a74286488785c60774047808b005200644579275119e05ec09b839d11162254a7088a90bde221a445c89b111610cc45a439d81160214043839d117243dc0c19014919f22bc0ee8085010e239444a88e7034a233c47648e7915e239444a82e303ba00a400c81370132220a472c8af05c60774042808711ca06942a0809909a611bc44148e591ca181447648bf87020ea43de8c7b0bfa10f2457c08f05c607740428087003200a409e81a520ca22bc04382e3010a0064014813d034a419445f932f137d22fe1718019005204f40428087034a419445c85fd12a122e60458085010e0e7483c48afa65e234a44ac53f07da11ba0eec0c3112a078c0ee8995011602148188882914302140448dc2912b1fa40d382bd110726c44804865811e239c2f488e490bf4a8c0ed4849a0f61cb2404d2a303c51ffe93a8021010a00b40148019005604e409e85372a9d1ff61a3897b0a8626d48cf89088fd71b8c31847d1811602141f1846a8f431abc066808b010e55122eec2bd0c6509ce4da86071425025e16181a6811f025c0478b6306420b5cab889fc811f09cc04b808f00d222e4065802b044a0cb411a4273812e09cc1b1c32d26c109ce2e18097011e021404489730f42) (q (ReplayFast.packedGroup 6 0x5a47f08031010600047fa806d0912148c224871b0ade114c3ef82ab8af2125a0f6c05d262e1cc49f282f9279e001c11285c3104107ae1b08fe703d631f461941eb82d23f842a381eb05560be401783611fce0a7c1128dd91bb6046408b85d908623fa404081ec88633b7c72086e724bd0aae1b08fe7016a3f7c0e08ff309ba0a1c07d862b26ce02049e48fe883d718ac7f78ff301f602d47ef82ab03d64c741b08fe70382137402e828726ce2de47f4829907110aae1b08fe7016a3f7c0e08ff309ba0a1c17c8c311fd63fb463e822b08623c147f2803d00da1c6c15583af279e170c8c0443184563fec20d8f0486c318ac1b04389805e02042ed4361816a3f7c0e08ff309ba0a1c01781790ba23ff40f6808122e23fa20f6c0b51fbe0a1c0e08ff309ba03ec77841799c7e378c206416982d20d847fe81791fce02d47ef81b900fe3fcc14380fb0c563fdc23b8fed10b64c5c7fc82f905fa303c7f741699fd631f405a8fdf03720a1c03f805d08621cc440081791fce05a47f682fd1fde0be40f683611ffa36347fc83751fe602d47ef84dd03721b142ad836d07123f8c2bd8ff6886302d47ef81791fce05a417e8fef05f23fac0f683611ffa3fcc2418d8d1ff105a67f989d11fd605a47f78c7d06c23ff405a8fdf037201fc7f9828701f64d9c26b84dd1ff2123436b85750b0e18e20b4c1ed18fa00bc37f81690bb507b663e83611ffa05e47f380b51fbe06e47f9828701f600c406982a3053a3fbc7f482fd066a07b43df816886c318ac05a8fdf02f23f9c7f9848503720a1c03f805d25064b3c2e893191fc905e631586ff016a3f7c0dc807f1fe60a1c0bc8ffd1fda08ac7fd8f050b8a4fea0bcc07f016a3f7c0dc828700ba05e437f8451248a03ec01782a1044a0be40a443138dae538a0bcc3131ff505a67f980b51fbe01fc0dc80fb050e4d9c26e8ff900ba4a0c0b493cb25f2371419a87bb02f60d841bb81791fc50c4e7f989d10c56170c05a8fdf037201fc7f982871fda08ac9fd8f04842f085c7f342af8e2e01ca155c2870e7a3fa404083ae849f1804002820e842b30c47f341ed8e924dcc0f6816f85fa083a05acff3042a05bc7fe82a11fce02d414e8fe903da0a1c5b2848e816b08540b78ffd05423f9c02f81111fc20a8c7f7829d1fd20cd414b8feb18fa02d4069807f050e03ec018876726e64be43df933682df05bc3b3821505563fac1498fe705223fa40f6899482df04447f0821505563fac14a8fef05223fa419a82931fce07b405a80d3050e03ec018934725f2093c0b785ff0ee90aae7f983131fce0aac782805b02223f8410a829f1fde0a647f48c7d016a031c03f828701f612149418df90efe05ec157837706f2076c7f142af98fa0aba155c1111fc208541898fe7053e3fbc14c8fe9066a3fbc0b18fe306f231f41558fe4862731f41898ff9090e02d402f81111fc201fc143933726664a0c9678ff30ba208f4218801305f2103426b815a8627273c63e80b502223f8403f82871fe617443bc40b5842a031c0888fe1050e008c01480b5037a06c40dd8ff91fc63fbc6d98163053e3ff47828fe71fe62ec48b742159fe612047fa82151ffa00a4011844101aa035c1898fe702223f8408a828700621744242855d1fc606c4423870e890308547fe80290046110406a80d706263f9c0888fe1050e00bc2408ff30ba215747f181b113c2176a2aec0d702c63c0c126c9fd22de3c1210ac24d0052008c22080d501ae1d1c7f783131fce0a1c01895370b863fcc7fd855d1fea112c22983751fee0be423b84170932310410a455d8052008c22080d501ae1d1c7f783131fce04447f0828708fa15747fc884703623f8c0b18f0313fa1c0c782484780fe1de621882f91a85157603f81bd258210c2126c0290046110406a80d70e8e3fbc1898fe700be04447f0807f022a0a1c018802f0dae3fe40de870f1fea11fc8f292830ef24b3c12c8fe9049a0be41b6837705722662220cff31fee0c4c7f3862b0aba3fa4239805f02223f8403f8287108e3ff4246848b1ff23fd40de851107521cc40af85fd0881211e0f6847302223f84143801b047a17443b789e1279e06f44238ff9075212247fa484788e603242048821081e01e478247bf82de11f43bac50f270e3fd23a3c62b02223f8403f828703760c4c7f3805f0dfe4a0c3ba802f04b23fa40f688470c121d1a387d387089614d429446ff9fee11dc7f943138be63fcc08a8113005e08940888fe1050e0c4c315cc591fed176e12c8fe88627085c7828dd91bb617647fe84850b8601fc7fd841b13821bfa187cff3044a170ca348fe51e0a28747fd42878e1e0a1c7fe8283186505461898150850f1c3c13d80fb005e176c246848b1fee3fcc7fc8ff5050e089417c8b77061e3f7c26e81eb0627491c1c0430f805e1c3c13d8287044a376c6ec811506260c3c7f795811be10a1e2ed862b0b86122c7fa848d1ff23fcc387827b01f600bc12c8fe9050e3fbc1ba930505f2383c7ef45db84f6008c014802f01aa09647f4827d058a3faa2ecc5d90bb51c3e7f382851fd209ec2aec02f04b10c2613d84790a8e1c3c1848fe102b6135c7f984191c3a3fd428883810f821efc2ae86c506e938769bc80310612056c3878e1d1fd638c47fe828d044e3f9a70ec2831c623ff25cac1b7172937c61438fe89bc3) (ReplayFast.packedGroup 6 0xa0c7fe827f1fce02fc0038fdf02c63c147f980090e222ecc26b84dd08823fe2004c1690005000637f8000800b03e40014001801205e438c877f000e3f7c0dc8fe100d600147f38001016a3fac0058fe500263fa40f981168027000c06b8c1e801301ac0028fe70002004c0014001800e3f7c00180d7018e058c782800b1bb63764040808300fe02e400080091fd23fd47f0821103e605cc388825125624c3428f8149131a08fc67940058006035c08c8feb02a20ddc21b800301ae058c782821102f20004002415182323fac03580071fbe000c06381631e0a054400281c103663fe47f18f031fe6275c6378ffc82f3000c0038fdf03663f8c0b4cf0301ae058c782807313fa3fca002c1191fd6001c7ef800301ae058c782805b101e4cdc98491e10e224dcc0028073091e10147f94151800e3f7c00180d702c63c1404080b91fd2382496d411980d6001c7ef800301ae058c78280f71fc606cc96d8fed05f20e1c05a808113b902d60038fdf000603dc7f181b300273fdc06b816300263c12035c0071fbe000c06b81631e0a3fbc0df80b51866058c7828217000e3f7c7f781bf02c63c1402d800301ae4c2415281630466000c7f7811900d63f8c78181631e0a02047f4800d0002035c39e8ffb084601b438892f71bc101ae0b18f0500fe3f84000800b1f8601aa08cc0071fbe3fbc0df800301ae058c78282f9023200240a88fe482bf1624218415182924b649f441199fee001c7ef81bf02c63c1400180d700273f9401e8cc9075d001e00382150006001c07b8fe31fee004c26b81631e0a13a47f98ff908ee06dc0af828b1fda0c247f740079fe6001c3888feb02a23f9c13f801309ae2d9427481191ff1001e00581551fd605447f3801309ae0be44df827f02c63c14001848302be06dc7f18f0313fa08f412780071bf61dba0afc00301ae05e20a8c00b0be6055208cc48325ee000c06b81631e0a016c205840d0832003478181d1101d000e0018ff28027002c0ab40039fee004c0018fe704fe058c7828c7d083211dc5b287028007004c15281631e0a04647fb80670026058c7828ffb0042108c06a824d1fe616047fe8169091a122c1128ff91fea0be40af830b09ba05441c08003279e1c6c11e424d9ff63fcc2e1847302c63c14211801318fa16047fe848d09163fe47fa8ca10f864ccc3bf87dd140e20d42bc8fe303c60ddc7ff82b11fd2096c3b4401380263faa11ec4191419004e0098ffa842737545064013842a004c2e48ff28027058c782823d00ca019c7ef862b1fce3fcc20d824d0426250c17e8fef1fda3f940f3803d00da1c4497b92fb0026123c7fe80bf181e314c7fc4213847a058c7828ff30836019c7f3862b042509360b18f05047a3fcc20d80671fce18ac126821385f23f94109803d183509367f6823d049a019c2f080cf181e0e1c8ce8372849b058c78280671fce01943158fdf1fde06fc925423d842a08f47fe81631e0a0a343158ff3090a106c381423d8042058c78282971fee035462c848b1fe63fd47128217807a3f920f5c283266d058e5058ff7042e3fec0b18fdf03d63fcc13f8477082e172450387dd26664dcc6da416384fe31f47fd81631fc606cc7f98477082e34220f6c48b052e2e120f5c1631fc6002c2bd93d31ff1078623b8411188507460db8fe282d33ff42468ff900c2316423981f31fca3fa413e87371362057e0e081c31845004e97d92f7047a004c772411782e609444c88278816b492c7f3400b80623fcc0b48fe1001611cc241847d03a23fe2005cff70c56057c08b8fe71fe602d47ef828700163f8c0d9817996ca05e2005c62b1fe6058c4fe8f0500164f3c38d807280173fcc4fe81e11ffa07ac7fc81631e0a02d47ef828700ba057c005862b07124fc424681691fc200c41c084071fea0e9429184491fe2118441241e19fee3fcc08b8fe70ba218ac0af80b51fbe0a1c0bc81b31fc6058c126400b82be045c7f38ff3016a3f7c143862b03c23ff42e8800b1fde0a547f587771fed07860af81171fce02d47ef828701f60a8c14e8fef1fd206fc17e835e82bf18ac7f980b51fbe135c08b8fe703d63fe40b48fe1004600a40af81b3037e3f8c7f781630b1211047828ffd03c23fdc4eb8feb262a0e34a7e41e18b12031c06992170ade0da40b881e082bf057c08b8fe71fe62d9408b8fe7050e212c0f38fe482bf07ac7fc81691fc200c40418ff50912057a0e8cff502bf148c9c3411783d63fe408b82991fd20a847fe8081050e0a4c7f58c7d016a3f7c02e829f1fde06fc398815f058e203c3ac80d301f607b47f183791de206fc26b81d10add0b1e0b48fe11fe6143c291882b1fe907b60b18f05022e0a4c08cc2a11ffa3fcc1638ff6822f07ac7fc81691fc2046408b80b51fbe0a1c07d8023005200bc6ed8dd90c5607b41838ffd0bb20e24246822501aa0be49b381b3037e3f8c7f786d7182215d40ec8370860f3fdc1838f051fe630c416341ed9fee18ac0b48fe10232045c05a8fdf050e03ec0178ddb1bb207b478281631fc606cc1838ffd0bb20e2411282f9262d0c1e3c08ff283db3fcc05a8fdf09ae3fdc0f58ff90c5605a47f0828701f600bc1b081ed036606fc7f18fef0b1210c47fa84411ffa3fcc7fb862b005e3fec1838581061e3faa220c48d138d10c624494b086c33fcc20c81eb1ff2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x480a0dfc8590af2019c032806300b20d340df8e2f062a3de4ac888750b120d54887916501c211dc6b74e2980ce0194952872d069a38a2717c06700ca0d3417e8e29862a21d270ec403265e22da4a6c4f109f6034240fc81f129937a6337956a9a5b019c03289991d4d269e37781628e171a8c3859294933f04cc1a392190cca0bc249dc4f90a020342201d35d0eca24ec28084f90806227249dc0cf0eca0dcc43f876500ce01bc49d89a706b21ba469686ab0d1237a44cf4d2d80ce01949e2464180ae52ba2f2c7ef0c810e761ce85e51fb12e7669686091739384614d8c2a9c1f182c648439d9e320e747e740c188ae0302704c6b70c61381e6f98dfe9bf74f241384cef810e0352472c45d008a10441d281e128ca0f3a006c8e5001a33ba30fc07d0106405223dc47b0506187a6f8d20709a933963de87b507a112f62538ce489771abc33384bd097600d2182d5010609378e23d849c845f08641174de19e8e3f6a6edcddb036206e485f4ddba1da42da6ecc06d16ee00ec0004d9b8916112a699c089229d27fe0f389fe9a23344469983c51aa135de6bb8d9a9b8f15342a48d229b8719b46e34db5a412483c9b64d8d836e07048624d838db64e0436e4d7fa48e27026a5c08100fa40d26a4c0e101b240826a1c6ef0a7634a631c846d01e211a2692c3211dc12f4e24492b300624faa234c46d085211a2483c9071aaa183c5e949078c1a241a5eccbd91b45342e6c786071a911d9e3b3837c9a07340c3028d0a9a334a5c95c424d8d820932647c8bf191d331636e880d0ec3151c942454b86a6331219cc6f50ec2081a13ec34f059e48248429225107621140db80fd2aee1e5c3d7931d240a0ce41bd875d010209f40be8d4b01ce38642a581ce9a1b4f8c1b84cc586fa4e949854cbd997a18146624d098cc619840a9811a9203181453840cb8196546434c92ff120133ce568812114d13356207806c99930d3c19c4c598d7615a43488c590901329e0e4953495732ae4650c6051575322e56a8c7d8c0a2b62637ce491861316625a86c10ad23e1c7088ea698ab34143028d0c98a74f241194c4393222bda620d2cd0a4d25260be9534828343fc2748e11028125064a08948986705747464c3186a651ea615c6590ca2197c332957e9847044c0ac45df8cc6196432f866503f2177a60fc4a70aa6138260dc35d24fd30466c086051b051f4e0d887d28bab19ec2ea416f851605ba607c67d28650e7620b839c8687111cacb41d38686074a484c1b3121127f601789fc97670264a484bb188fa403253bc42314ed0e1e3788386975f11dc65341ed811607b25cfc53f29bd2dde01c91b496cb1a54a6949d78d3a275a545c5331ccd15b6348856c943b01f48054a0b868e548a16fc2df2a59281e33b943093fb006ca9849e18cde54ca4eec6af22ed275e3398d7e93a31b8ca5149cf9a3234a42a78d24938f03bc719439181de0e423e9c0db0fa527060dc9150937f09fc4ff49b180aa0ec423183f89333195c86e4995a71a46ca2d3c1310256169a3b9c53b07c611a2230c4610ee526469e38aac931b54d49d292869287144c21788fa926b153c9a948d387da4edc2de86610b4a486473793cc914b1e3c180485b8a9e51ac76992848ad715ac6f6484f8d5a4d02425c3491d85088e11181fc908f19f41a993b126ae1b3228ac4a52572145408e94c6860f19b4183482b8dde14ec2c7482987da4332413c5930bd6174a412d185209a097c8cc48218c0a51b22eac5990c2a1752402ce070a5520062d482588f87134c2ec47bf81024dda3ddc05710511e0607b81e28ef31abc994477784120a94118477580ae134c92a813c8edf18145cf4767a4fa0c023a4c2cf10611d1e23b84988e4b01141e6872501291cde96192868e6b0d4c39a44b389660692381c2a318dd1bfe36b848d2a6d18ae23b88268c0306cc0e745ff8cc60b7c16e94aa8be707cc2d59263003a04da2eec6e90bb912462488551289d176e1f185c0842f122410b45d980ae4e441fd4581803a00bc09c455d818e076a2adc02f0066520474383fa8a3f432c03c448f946a2b5c0908a6e8903315436e4461853e0db2220c34f06ba335221bc28b185d0ebe23f8804871b322c1c0410f821e4e0a1c4c60b0c0e36921c3c341260d0de602980ae86d3181c586436186464a421afc6910dc61b6a187cc1718550c2e245930286131bbc90a43078dde3b12163c6e3056e5032158d4612116170214cd2e724ee4db2143c3ef07a90a161a481a884a308842f0424f868a47c2126c47108da085e1d89386842b090c8c141f38062007c09b41eb8116019c1508bae83a3022c24480d4800f001c821902b04ba40ea0bcc28513c104a61a282db02520bd20b4c6af0a6a058e337956e82a30d1c72841498c0a32d208cc243066d045e9438359108a48443d7861301f350741bd40b9877a229205ac3e10a1501ae3318655062d004e23c81c3101d002e07381ea8013234c49a835906ba2a2a003c00722fa098c8a3400784ce097c8a140058d725532001c0552a8100060008fe71862058c003800480033fb4000828b1fde0a347fe80031fee09fc7f581631e0a001c7f180d71fca4fa438d87df1ff6108c0048c0f1b8500260008ffb02c63c1400180d71fca4fa438892fb017e0be44278ff2800f000400180f71fd60a047f7827d1fd2) (ReplayFast.packedGroup 6 0x22dc118486590ca08c245bc0f500f122c6709948691571984a04489d8e8a4c3c71043cd879a289a44bc58105e902ce07880b2802f005c6f84893802e34ca446c01719dd12ee00b84ba9113005c6c140cb802e032a2d3c0170b4d21fe00b88d290f3005c4f245ff802e17fa0e8c01703a1156e00b855a821f005c0874875802e4b1a001c017000521be00b8b6e90cf005c4c44861802e39b242ec0171901216600b94189047005c72b481f802e4e02158c01705611dbe00b925a8e83005c505470b802e397a36dc0172a3d1b4600b8c848ce3005ca894645802e54622f3c0171c7916be00b8e868b07005c6d8457d802e422a2abc0171a71145600b8e6089c7005c71c41d5802e0752262c0171b650ae600b82b88943005c91d40d5802e035201ac0170069100e00b9206879b048453041418d2205021d3c0170d26397a14dc25922e20a6c36d439b973a0d86306876e862b272c1b042d18d5a4eaa160c055184d09de0558276856730f4a168ba084fb15841cd41c3802e04bca9040d1802e02ac01282b30582150c0d68cef2a121114aac802f2561033e60e8156818b0e941e64017802e0b0c3a0406f85a220c2033c4a105e9019609981510cca4862031d24512dd01662518646804714cc756401790f2005c43780231126016444684a301a2100c45586750d4620ec16688310b3222c200bc0231126016444684a300ca005c068887f080622ac33a86a3108a1ebc41c878b10761e5c03780cf00c60b8c190887510f20db4ac2834f0e9233241be85cf024a3eca02cc065023a005c068887f080622ac33a86a310761e5c02c949d018a13ec4a6854103c60d1c19081a904fa21d2032c01701a221fc20188ab0cea1a8c41d879700b252740328347064221d4033888d09f61504099827d290d019e011889301a2100c45586750e150196068949d129a21bc997888c80470344a4e84f1111a0194ac98023265e21ba032c01710fe034420188ab0cea21e435188450f5e20ec3cb869d066221d41a7920506f608ec13082a52aba219a011d49d09ea2274278888d10fe034420188ab0cea21e43518843101a20ec3fa87e30f0a01bc03380652b261a64437932b02460b34011834d06a60c7c45d86652b2a3a9c44b8547094a053c2be8513106216ec22d84750b320e9a011c87f01a2100c45586750d4621143d7802306f506fe23b840681a322dca4e84c5002d0166a4e80d109f222dca4e80d109ea2274430887f0392100c0378059115619d49ba86a31076210c4228751101a1ebc0c392850b060df423c80eb0502070c992860f0e0d03464308315293a005c43f80d1113a140445b8893111a482c41d88450f2e1f8c3d79295256a0c8443a84e302fa06fa271c87f26920df2068c0170af203441968506862b100c455949d09fe22dc33a886110fe527427d889d03920c52250c66509a9100e03784030942268ca7d8e448943005c20184a1098a283a250c01709421316196893a8943100c30293bd1405100e99d80670bc2184c43f8403069a560c2508db50da1128640f887e8807019c2f08613242222ea1ffc34f2aae48121aac34904e10c56a2c8740804b0d241ff4023854a1d0200bd49d002e223427d8017111a527427880c503c6227400b888d080622dc43f889301a2482c171883b004a1e5c43a80230a8204cc1a381a904fb05740dfccc910f1008e20188b7113a224c9058843101a19dc43f8861039209f49424017880622dc00b949d10fe019c03281bf10de128418a889d00ce0194031802309ea224c9058e55107621143cb87e30f5e0d54430887902e60dec94a817d1e9e332487d882321710d5644e84f51126482c42287af1072483441d87f50fc6395442c806700ca01640bd853d068e13146f488bb253a48441aa85570aaa56246b7828d1c5d131629e8547254a22ec2b08515112d12860df889d293a21fc0e284a11caa13d444944a180ce019418ac34d062a4d2443a402580ca019c18a834d2b1e2664012886f13c24c8c449869329ae22ea0dfc1bf2b1e019403389990af2005c25f8403004a21bc4f0850684fb21fc033806500c648ac860911d221e3d8442e9374837f09f40df857910fe0314033806500c621640f18875218244748878f610cf2482417e932d108a120c0e087af23c20dfa13ec1bf10fe07240e581c71126218443a8679241220ec41c87e3241a1e2c250887904fa138a250c875293a103c43f80cf00c6131495c8645112e565445d83730e5a4db42a8835924b23e8414690e5234506fe26b8579097e100c2834017a93a100c43f8e1d037e0b8c00b889d097e019c03288b701a24ad4250854709c619cc33c8675117621d445583152b1e1b5c2f344e397fa1a8c41d88390fc61fd49068e291176565444b84a5029e0ef422d8943111112860328d2d09da4ebc43a84a1096a19e41659209112e20ec69a8831077a16bc33841bf823e048c090840f00ce01942bc84f5116e224c33b920b094621143d781bf0a8e0d5471184e31c5f564486444e380da1c5c3af885900ca138c05e8483039e4344717837c9c470384071937489c701b438b936b0ebe388c1be83ad836e073a1aac06500c63ce426e8fa4837f482c42287af10721fb433b88590af2019c03184e109c606fc1be837b0366039c0e7875d0eb24dac98e806d02c23de43d39299075a)) (q (ReplayFast.packedGroup 6 0x39c14182ad0efa4c74173892512464c92173d2732a7e3a620e9cd01250e20ec3c29599165e00949f94017802e0b9ca20401783a60b9c2e18005002e0cac50182c306ea0ace10f8230802f001400b82b306c125e62f78005002d0d865c7817916fd0ace3048d0102f232ea0e9c1d317ee510400285ef05650b9e2f7836083a725e42e1836117e6074c17349798b8617bc4bc8b5f05cf0014173801692f317bc0e9cb5f000a005c1658673004231b495f81d31d050b9e94388390f16483441d878509ae0b2c3d382e716de4db43968e9924b20704a9f92dd2631005e5b8860918c9001600b8e31144638bc002869d12f2142a718c00512f238c2620c6610ac2310413e4e3b8692398a71cd3ff046538d6acf94069c6338bc0f749798dca1a4c01089789c5f00140108e298dc615b42ff8d87a7aa0352314c8791b0d17fe1b5862925dd0e2e2b2858e8707168c2d28b9c81970e0c1c54005800a512c00b80050dde17fc498802128c20ac404b8031277a38a406591f1166e1b0424689430b1d38a600b80050bfe069c498802105624ef427a85c107c60ef404b82a509f609464eb80310dde2cdc246825122ae27f40e29375156236cc6758bb69c470d1c74545ff8bfe1a7400b8563000a1bbc31c8631012e0b147118e258a721234a2e4e238dde50ac59b4e218726163a698c01b1a61387658a8aba9c270d2c1834da9962a365e6ac860f17ad17fe00286ef27ee17fa58ac6070c12291a128c25117b517fe00280170d3a158ca1580a70b82365c1de85ff17b509466d9825116ba2edc2518121162a18245a345ffa50e17fc41d4d5182564862002cd51002e0014511c3e70b81001600b9461000a070e15e959f1b5209c2002c69d000a141a065c1c31a49001600b8d510bb6008415880cb254600c400d89fd0b820ef49768251023a15cc9c280c929fa18c4058800484a337c441d928717b5032e12880171aa2176c06585c1057a567c6f4827881971a7406585068bff33446f840cb802e35449518021056200c400d85ff02a6288c19080ca9447354400b8021056212e40a985db254617fc09d811b02ba2f6c9438b5d176e20ec997940b0f2e23f49cf8a252292288a065c0cb1d4937c63f184c9176d37a671980f12a9536ce943883b1d5e2eda6a8c2511aa22afc2f68b089b2f5184010832105ae487c2df82f30b462e74ab64d518d3a005ca3080210a1a4edc92184030c8a00d434e850b0d32054c6a8834d1d4a0c7c11392ed0a8e50dc17f4d95946a072457a4d83839254526abd3c90461354695285471d4d35363038a709a6300842e085bf07e62182668c8fd0c124e7a5dac3dd0b792d5601085af8b820f742d740cb81960dc254bc54f25090946a1580178042005c37782510d2625e62b38d80821b498c0864737a50e21143d7883b0f2e0d4c39b955327611fae5ea860f1aad094600b8251152e4a8c55487eb1605094654b8017289609440538978931b2ed43078d308fd7391c33986ef126218e430982a50d9253ac9ba473f99fe17b466840a78dde24c4a1d8d42802f2d544c686e30d5a35346d98dfd17561ab43718dfd0a8200843f583e11b8618e4053873f08e210b40d0822909aa4c6c00b4d4d96aa263437186ad04a22ae42f785ed1b3e35346fe8609179d35364c6869d1b06140a699c6071aa12d564c68d3304a22d546ca85ed1572365c6d986e31a9a14fc1f093f7181351dc2384b559a6626343718c0916a936c630992ee9aa7181c5634c09931a34cc6048de91b6219d40e486e31aa64dd26d8c6930dc609446d84de9931a34cc6048de9157213c46d94de98d261b8c12885ed1b0636c66bc920b1086211440687af0da530269518d33131a1b8c6d84b5596aa4fdc6044db38d3a141c6c1898c9b6334049fb94269b5f2f3c3048d9e9b071b8c010856d1b0321e431c4d33931a17a4371825127ee34ca6bbd2632a191b4e94286d324f134e63038afe931b2a5c5798a9716062ff44c68a6d049e34d6528860915fd263654a8965a50e21143d7883b0f2e0d4c39b898d276236bc90881cb0bf625925fed2a315512a5e2f48251161217a41288a9714de093c6994a978bd22ff454b43258dde0c92699c60d14a534b625684ec857335dc6c041d38de2184c311862524220ae406a834d03a5346e33686af095e199a5f3c3bd24ad0e261c48d56973b04d45ce43258c7203c422142518442094419282c304610946a658be704a233be55485ef153d09461288be70c2633bc6394be78442094464086250042035443c807704652f8e5f185ef17cd33be9088353152a17bc5464cc98d3a1422647d4ef15b132163028b409903188c2f044e78442139a5fbcbf70bde302a639cb030bde2afa61ec60515c5309e3028b0c904320845b74c258c1a292a60ec3d700692ff62db873697c32f84a9e4b9d825a00d25b7d4cf171d0b7e16f953a941f4db4a2894e8941702941fc4a03867e4e4a4f2c9cf0a9a154c68d48bf8c0a30ea0bcc35d059e19cc6da9209277620ec41c88451c7606dc3cb878b0f5e121c19b83012762039c0bc4441917e110461249cb807a2732220c8bf088231ca45fcc8f069e22fc61e456f8ade12024d1d41706d926661a28066828315a40a04989818e0a849e8494d81ca38924a1c0c903b524ee3048a4491a73b54a12802484ef0d2413b48bb846a) (q (ReplayFast.packedGroup 6 0x4dba4a5c2bd068a252c4aa4b6da77a176c5c0439b84a20af431a93f70d762c8c4aa839b22e12c8e12892a327ee1aec002869d04a22c8615e8dfb2679252e39e8e3892272db490847739bf608ca26fc4df1295094612889d10dc600841638d868e83208c1af45e193a221e216dc6750bc1094600b8b2117360b6c1288bcd17b515f6010874085b7008448983e71a6219846a8886084a32e6c3358b2116e2005c002802105b61bbc49881a7166e0a94246848b09ea4f6487c8773016e3a2c15885c1068e0ef412842db97362c8400b80210afa0b6c4b2d4b30e8115f6951896485b7198c16c82db0afa16f24b2cb9b16422f340028b712936005c01082b1006227f4351883917262ea45b9920d0f162d7460c8b2312ca33e25e6cb9b0bb6005a5cdcb71173617a469a4b9b94a618245824b6d800a25042f484de96432dc459080a717b6005c5b88b210dde2e6c31c8931166e1234a8e84fb014e2f3490f82c3077a076c1d5853109ea2db25e6c01716e22c843778b9b0c7224c405382a509f6008415882c30b820ef427a8250979718146d34b9b96e22c840538baa972f001463385e918d52d6ea8e94c8964b14fc1f08c0896470d649b686150b8e35ac5384b2196462f6c59192a3000a2dc4a4d86a310722e4c5d4878b16e62c846da8359210a18542e381c92b0a2ca2590c6a3108a1ebc0028b21162a329c6104b219642181c5924b23a5462dc400b80050bb62d6c1b085e9164631aa1b0c36118cd2d6e00b85db254600145ad44b5896a53c4a394b71a77a2dc45d54b91868e37dc17b812f0db52dd608e8df0829305246594b71a546532c00b9335000a225c5ad8b23964631525adcb5b10412dbe3f19257176d2db66d98bb7094a128c58a8d7296b7045c44b411982322e22591d2091072483459182a50c6a184c9b6944506c12c8e90488450f5e53a41bd83610c1a24e244bc89716e218145ba48978c121834632411998ee0464673439b85b2225a176cb6d0c1a312a00bc39b05da005c5ad893b15750bb600b839b16b600841768b2316c31d042df866329652c8e00b839b16462d6e0028b55868a255415e873d0cbb197413c45e18cee19e462b42ed802e17b40028b550bc20e6c5ad82ed16e52d6e5d58b558bc255445914b1f8c1e181c5eb488b9ab22e5c62245e1802e17842f68da88bc3222c00b80210dde2d54053439b96c2178434e8b5b0a820e6c1a48b1e96b7178400b839b17222d8455c439b96c238745ad839b16c317b42f785e1002e1a745b7854116c20d245888d9f0bda17bc34e854106922c444ab8d3296e72dcc6cb8607172f2eb466e81d319252dbe2f08b61002e2dbc5c8d55117030af4acf85c127ee09e43718de896df17b42f78afc96c32c8c00b85ed1b522d6eaa885e0964717b42f780171b5d2c7e5888ab8917f14c445f49c582424a9a3d3c6e327ed17862f08017000a1a74acf82bd280e1cf411892a106611cfe1e08d108bc31cfc5ad85e10f4e1cfc34e8b1f157122fe32a8c408f4f22fc39fc73f0bda005c591473f8bc227143d3869d25461cfc58fcb1f0ac52d5649886390c4e21e258fc5bf0caa159c310473f8bda17bc00b8bcf1b3e32e40e9873e96233d742b147a78bda005c0028b728bc317845ad85e116222c7c002869d1572005c2b185c10b7e518416386e3077a16441129299179a1e9c5cb8c871a2e074c66647a78cf21a8c41d87e30f4e2ae40a784a31c3a2d545b08b9b17322da62b494f096c318241328c8d1172334a58fc005187618245b44b118bc222fe58f92231622048445f4b1f800a30e4a058b1e8bc317b400b8b6116de2c8ca308005002e1a742b182c7044a1b8c2f68b730f4e2f3433c86a3108a1ebc41d879717222f8c5eb8b810bc22f2a5f1c60907fe33025c8cd070c122e425e6c5bf0b820b0c90d8bcd1d2d2dce634860916e52dbe2f685ef1b5d2d862f68017138a2c8e538860916c1271600b85ed000a27142479222938b3134a058b22802f4ef400b8ab885db008490f82ed24a60f7c16c8b9c8bc3482442287af10721e2c33c834f11724eecac2837b048a44e40e5924e802f1784a25801685cf058c4aa9429016d005e9de85e105ce005a32ed30f04650bee17d865d138a3efa491d5251f52106c8d942b386624c3c11c40178d3a142c2f785e12996248c15e869d000a005cacf84ad0d2a0dbc4a0866d06622a0475b82b30cf255fc351827510724c3c3c58237041235ac18082cf17c52cbe34e850a92470afc2f0d3bd0bc1188637780211b0117864918005165e118631084610bc12cbe2f785c3000a2a0433c83610d4620ec3cb8b2f02f305e454a4b2f971e340408c8c7e9407354c57f4923924600144bcc2c314060cac74182b30c420dd2491c97905862d7c33c86f10bde1e9c351883b0f2e532c3198613124618241328da5066e32ea491cbd516fe0d749084017a77a005a45fcd170c122e5a3becc3f0c0e313a00bc01719910d866828da517aa32fc0e9c2431171005ea6581d3002e0b9eacf82bd12aa09e49878c52855b482442287af1b6a121c9d094e9036e4d420e9cc73002e0b9c56a8361057a0afc5369287108a1ebc41c878b241a20ec3c2825b09ae074c156872c86c3001454042e7802e0b9c34e82bd057e33bc6da86130c661bbc28642e78bde001445f42ad9b6a121c9d094e9036e) (ReplayFast.packedGroup 6 0x20ec33c8821059e1d249af859515f920863028a948e7b323c08b8adb0dc64fdc2ed8d668da32f9c90f44db8bb62eda1ebc3d70d3a074c03385072896136c2ca85990da24ef4904883b0f2e2f3a368c60914a5136e251929908c3182451e43d783a60f5c033811708c22b6a1ebc69d03a6019c283944b022e2b5c5248a6515b61664306929915aa129c2ed85bf117e2b420e9c0670d3a142453c806703a61b4434e8507002e05441988ec91d8e1a9c9de882083a7523400b869f1076019c1eb944b03a6136c90f85db077a2dbc3038cd68def19bc71144db87ae512c41041d3802e019c34e833115561664410946103a62a848838a5e87af019c0f7421596da04a68cf81290561074e5c58c7904ae0852033c1d31446019a16dc609147d019e0338a8516e6019e0e98a2300ce074c37b8017179a136c39e942705b60d245d983d711160f8466d488b8a821a7c3028bed111633fa39ecaad09b7019c0e986f705b6005c34f8b7109b61cf45c18bf70b3215045e8473d97ee019226dcb71179a019c2a081d30dee0b6c34e834912d22ecc1eb83310e7a005c34f860510722bf42cc8b97285e435c26d91b691171664445473d8e7a0f8430294568e7b005c34f85410e7a16645e8c88b172d2dc603381d30dee0b6c00b869f108a1ebc41d87970f0a2fcc5fb806514e251bc9738b7117a12fde1f08baa97e72f3403381d30dee0b6c00b869f108a1ebc41d878506922ecc1eb8a7124e604744698be995fe182c56543d786920f5a5ebc6091485019e0e98a2317ae019c4894bd795fe019ca374bcd89f6074a033cbd70d3a005c37b81d3179a019c19884fb03be2f8e42e912297af18145e64067970e0d1416d86051466181c563853f07c2019c08e84fb10ba062a5e6cbcd002e1a74198944b03be310c8914bcd955a0b9c62193bb15312ef61a48b10970f18145544b6b8c122ef24cbc6ad0dc637f239ec6051af10ace13882790e7a265a0e9c2b303a6225caa88c4683a70acc0e98b6b12762f3415981d30dee005c5b586070d3a0cc4aa88ac9236e10145614b838c0a2bf25b5ca7114aa51c4911811d23f62a3e3078aca911720ec3c28839251a50ba0e9c2b317ae0e0c0e98c4684c3181c5b541d384c22f5c1c182b303a6222c3038cca91170e0c37b801728c2181c4458c7504ae2e1c66b8243080a464a0e9c60707062a3c0e98a4684c32f5c159826087073a4c44a8382917321842df4261955a1bdc16d80170d3e21143d7955117060d3c45c837b04c229525c1d55517050e0e1c191fa97af0acc44b8bcd85661bdc5e69427002e0b6c34f883b0f2e18145e7ca5127ae2a525bfc60916fd2f36a3882b38dee1a7415e959f04f22d541594bcb96e62a12173c2bd068a19b437785392ad60dbc1738636977736543038cdc87171b941c540d1869203425dac6ef0c6d2e7e0758de28ca319f460f45df8ca2177a2adc02b0ab50ee633083b88c57038431542eb85d601924fec03113f92e762d18bb48c3f01fc30f430d861a308a258c4b1173d2c8e35a95588953041c2544b2184fe49aa21bc03d086d156e00e855a87730ee4387487f912a21fa37bc6d102a21a741988b2328f21bdc0a8869d06922c825cbca7116be181c3028bfb07c212525b8c3ff197525a64b488b096471b4433681510d3a0cc400b8ec90a161a9c37b84610ac51b460a8869d0662005c368813b214a141c9cf944b1583182447e46d182a21a7419880170da213ec0ef912328f22666621860510bb28cc9ef8aa88da31a7428581510da21a7419880170a72217476486ef0696398a4bcc60717d1217642e86d1122718143048a5090bb1b449de94708da31a74a25850a8d2b014c23843d180ae36fa175c0990da102a6054805708e105e633282eb07a105460bc81510d2a086c4aa8635aa2e09620a8c17902a22dc2128c3c507862b020a8c179068a054415e8773261e09e20a8c17904a205e4127801729960dbc0a883e100ca13ec0ef82bd0c6a184c004921313aa44a20a8c179068a25548cf82bd2792054471c4179a77a4a8c0bc82d70d2e0c84110831709ce545c1b846f7a9961bda3dcc66505e51bde1b78017128a46a225ec359235105e64bc85c32996208444b817906c31814a37417982f20d821f4c3472a21085e10b84ec87a32e7c16c8b9d050e1b6a1cdc4bd19c505460a8806521360b641f48c1c867f35b464e8ce927ae2eea195c6bb04e10946195833f0cde0aecab885df04e1062e351937510760a943a8818b04f1005600a87b907a1005e00b802104a20e6c59183450dee0f5e2a0813313320fa41eb86708def0944591834510ba0e6c00286f70d5a1b8c6e1894a8def001400b82510736217459182bd12aa252ca70863528b61bda42ec39b04a2005ca3c94cb000a0af4a25885d07c24a8c31a84950c26077c1b780092422275489291090b722c0a42ec251057a0e6c336959f26de2c8c4aa87730bbe05446ff439b84a20afc42e8bcd07360d2400282bd014a18e431a857d0dc6184ca4d86a3107621143cb87af12262e5c5e785e917952f3e65f93bf1a0921761288bcd07360084a2580a512aa545c9e48259005e21740f74bcd84a20e6c1a482bd277209441cd82bd0692001434e82bf1736094415e86350042545c31180d497374cf439e827096e718145404b71a89607ba052c349014a)))) (q (q (ReplayFast.packedGroup 6 0xec44cf84b5134d1b2633f86cb114a214a187c30f06ba305c63c44b58cb20bdc24584b50f890c1633f83050d9105ae0b5842326fe3f32364c6cb0d92364c67d854d26da31822f7c5ed0bde35924c6c98d0c1618345d149739f76475c20c91d284e3561c13843c3878625cc6b449e580ca368a457c8af18520d4c1ac8c14852708e4149823492e70f041e28d5487870f0c1e28d36848724341218972932b01945ec45fd97b2155e95180648a5f14bca1c870e86bf258c4ca42f785ee155c1af89cf0bf926561b781df1329273e03a842c934f4a2c283499590ba4462410caf903922aba17bc2ef0cc60bdc26985bd104225fe15e8d5712a9208617b84d109a620849be899490430bdc269842d0aaf25fc2ab882101ea069a2abd5750aae4a2c32c82ee8aaf4a8c2ab4415882a44724bfc97f134e25222abc0650aad269e17b84d309a217044d3930f1329269e17b84d30b8213444ca9467047126562388baa92ff55d4410930f12d303d413c49498a0a1434345928a928f365455545578aae2c2a491cb0b0c0e2b321bac43906ea15cc276491398e2314462d8e7918c122eea4f852891431814580488b8cb21994276482180f2013c17b44b7803e198c32c8665096e13b440c85730a6e111ca5047bb9b3236723b7ccad0062113a3a0d13b083244d239ed2d92a7d1b7601883fa8cf319e47bc46d1a7162f7234dc69b0b8e17248dc469ba2c217148b54679a2c219c620c916485fb469c86a82fd22cd1976018801f027117f66df82f68bab02bc063957e8aaf182452b439d93ca273c6e38d2a85f70bec1ce44db9246136a1ffc99507fe46547d4454583ce2c84a56451589ba46e226dcfad237e10648db44bd8cc60eea1ffd38908223e8a1e8c57506eb034c1ba439ba5c636aa1c5c0570f7600c409c435f87a20bda1abc689065a1aaa1a8c8610c8a377219fcdf3270e49044a1882a864b1a4c13e41d3895e074c1d8852c816b02d401143038cee517a122c24506a10bae349869a85cf0af4110865c85b730c44a4877a859f228428a93b901a90ace9de8b80814b029474b4185a50a30cc0c2414786ae051c181426199d60e6a10ac3250941074e25794f70289062e3578531134d04ce5128aa0813304c4095886080cf195c7ba406580ca2a140338099026605e4032826082f31bbc3f48d43034e24c49c782c509160352099d44b0131045e2ed83830a19026604c8065022e567c03380170d3a0cc40ef82b3277a18145f1411782a208545b9406780ce026603282da80cf019434e891316e501961678067067e019400b86790d3e21143d78839241a1bbc5078b0d1bbe159462e406580ce0b3c032833f002e19e434f88450f5e210c4068c4327764e841be834d165232d458692850d221b8c954406582f2045c00b86790d3e20ec033869d068e019404c85bf243e198c1de86d105ea176c5ba4099859e045ca384065895a019404c813305d60d1c5d58e6f07b619c20bcc117002e19e4167869f108a1ebc41d87970f0a29c416582e5155a29541ff8a98822f005c33c82cf0d3e21143d78839241a20ec3cb80672b3e0cfc1c581170cde054410a93bf02f2062c3778be90612283c914410d821a04e20c5d59f057a09e494080170cf21a7c42287af18864e841be834d161a1a4437181630e821b7405185690a8905e608b815107160cfc033959f057a4a0433c82cf05ce310c1af84bd09e2074c0bc82f5023a4e840c58b58897b019c33c82cf067e0e2c08b815105ce310c1af8215002e1a7c42287af20e6510a1afc4ad12aa19bc00b869f108a1ebc356869103f20df41a6917106bd0e2e19f959f057a005c33c82cf0d3e21143d7883b0f2e1a744898025277e222a08bc33f2b3e0b3c34e82b32996045c586433f955a0b3e19f84bd059e054410a806709b61a743048607148e176c28687e9014e14ec0d38ddf0ada155c1c544db87062c5210ac21516a912f616793bd0d3a0cc400b82cf067e12f433c869f10821f2403384db0bfa13c427781df2246275492185c111760fb410485d51775136ea30869d06620b1c11284db0bfb04ec56090a489b7490c27888ba897b0b3c34e93bd10410cfe167833f241220ec3f184bd068e487c2df83bd0cc652ec17a44bd897a482441c920d0d3a019c167891328c2095c00b8331230618242fd85fd26da47148dd808b269a122c9c393fd0a6e543c01a81711f0e296225ec2cf0d3a244c5eb433f859e1a74489833f05d616fc33184db0da10cfe39e920910761e5c34e8067059e244ca308257002e0cc48c1833f0ada17f48dd808b27fa4d34a87938716d200d219fc0170d3a158c1b784f1097a0cfa39ec2cf0ede0bac2df897f0e791dbe34e8067059e244ca308257002e0cc48c18947248621fc9db876f089e17f48dd494798ee090c5c44913a77a1d24410d59f05650b4637182d0859f244c5c39209108a1ebc41d87972b3e4efc41042b3857a2e6a0b1c6ad0dc6058a0e9c2bd0565019e0e98ae3059e074c0338ad9128e22fe1de85c0911732ec3058c94859f074ca38869d00ce0b3a0e9c0670d3a074c2844749a33e2d8239ec66312c91b461a38b112966150c74b43d78aba138a167d44b0a0d0a4e149822483a7019c34e850728960b6c0e986070c0a2b0c2ed8ae083a7074c03383d702a2482441d87e3002e1cf436884a32412) (ReplayFast.packedGroup 6 0x27604e810f80562f6204ec0310706176c0bc850c8063043c0a8803116c6043c0a88031049e027408781510062093c015893d073d0546087816302a255c20b1c02b29720e7a0a0c48b0db104a6a1089a32321043e0878321022e05440a08321022e043c1a282f5057a04a20a8c955058e30aa0a0c10f0642252a09ac607161504be2c48480825b091c20d8f0a821f0cb4087412982c6068c13c410f80560e7a061cd8b13da16aa03bc077155d0276015890680ef2a6c1a78a86805700ac12785568057054401580770aae0c8404e83830bb60b5c6fb80a712910276015921f0aae00ac03b869d06423a5402b82d706ae0e0c8f886bb1bee04e4014809d0ada361a04ec3830bb6142203bc02b243e00ac2ab83211d2a015c03b82d71bee4a8c04e813902123aecaaf409d8056155c1908e9500ae04b404e85be80ef00ac90f855705ae00ac8f886b50cde1a4c4f683211d2a015c6fb80c307ee04e401481090636043c114807710cd043e2f08238818719bc02b812d099a199c04ec88310c100b601e823c805705442ab82d702824a8c5d581ef01860274015802d019a16ac5f08ddc813b3a540968135013a1a6416b810f00660b648f8410f8d320b5c951803505de086435d8d0d062d027629f89270d320b5c33786ad0bfe1b8c2b681291aee370c84c80d510f211b471b937d013a0f6c11780348187155c0f78bab000a050408780c31a4a0b4437b812f05ee13d403c844c81870b5c951866f01863a541c5865d0b020d0c19f410f8aae0b5c0a08df703de2eac2ab81411292030e1dd869916b6085c1cd80c3021d0e6e337839a842f0f944e7410f88d21a6416b866f015a11c474a8581021e04e41a18109042d0eee34c82d7254619bc35686e30ada379c3608c59213234a20f7cbab03de0eec2ab8141124e105405343039b4a36841818d7a882b1fa41f4c69307b3159c1e1c879034d0eee5d58557028207bc4938b25165d0b663378135025a0b620f7cbab254607bc37787e9034e24c41628823014e2cdc9d5848b255d0bde16282f687371acc360810d25210d7e4b587ea8187022c061846886870d0c2d589dc86af1a4c1b5821d062d0b6636086b505b216ac01a8667099a11ba16cc3db076e38da0a0d2a306420192094c5330281045e08b82d90b7e196c9de812916a9045e9518031065a0b6403289290b7e198ca3093bd06de095c1ab8117014e0e7a1abc965296615f404284471219045e018832d254601941cf8031065a045c16cc2d928960e6a16cd2a300620cb40328b0f254600c419680650f760b649518031065a01941af839b068a0af44aa827904760d5c055868e86af01941ab439ba54600c4196899486bf4a8c018832d00ca32f216cd2a300620cb416c435794722a1c8f38ca685fb0fa4462891c85ef54745da41298bb619bc1a281290b8216fca3083eb0cc21954aac85d504e10bce6978d130866349a16cc0651a0509460c189cc828712342bb4075904228e2018c031068a0d1c36086bb06ae01d431c8e85058a50ec2344075828601d417e835708560bcc16c8292828701d41ab80310d760c140a194810525050e01886bb06ae01d418281431b160a4a0a1d243077501d601883470d760d14360835700ea18e423882c526fa02b400e829280eb00c41a392a306de0d141ab82fd243e09444a286bb06be24c4216807505e646a401086db2876050a128d21f05fa0944945865905e509469518031068e0d141ab82f712922ae4128922d26fa0bea128cab9128a0dbc12891a1078617bc2f6873e84a325141b791cd157209444c683c1158d0bde17e80310d820bda17ec031068e0e6c1ec8357082a0bf2223d00923151056269839a87b30e6c02b803106ae0d1c35d83bb0717134c1c543bba8c24f5403c8292873700c495183450b820eec1cd850113290e6e0188347073616041ab86bb27aa55cc14943bb80620d1c1cd85810b820d5c951836f068a1b0435d829326fa4e3c2388225128a46a48d2896303be2174892901f2222449c2e488e486bf25141af439b806217041a292a3073613fc4ca439b80621aec9ea81350b8201e417d8ab886af00c435d835725460d149de8994860b014428f42fd8b0210ac14942f78f721352018c2f7006219bc177865f1d150bc67b0841522350b26069837280630bdc9518031172225ec2a188a8806325fc16482f1006250542fe42f187b2487a164c2c92ae225542ef8b5485934a8c17b82c90ac62652164d28b12921964a6241438cca12f2018d2a306de0bdc1dd8543006202dc761846d2a1202145c88b9d132900c61dd82f70062529c329928a80630bdc95183bb01162e4403283b1133e111c019917112aa122c21785430a1a176c4f285070062047417888b1096d00c630987fd00620dbc48981430c5a0a849c2815505fa18141cd414392262d9410482ef05922ee418287f70286151c44547fd8c0a363a182c92906de0c14a93917e87770eec49e928b0cb255c45d544b5807a25321f4ccb719fa0d3c63143bba54612d417b87fd1722221cab886650cc60fa41dd850d085655d23fec0650ff9221e9518065073d12d625a82f701162e44019917112a90c3e1878886896b0bdc6fb84b510320bdc0458b9107624a8c452842d00ee499c9c285372915229617b808b17220ec44cf8948896b196417b808b1722)) (q (ReplayFast.packedGroup 6 0x21e4abe465d805629c2242c52311b511260c0804101fe01fc0308485050611449e5874b269605b404a850f08a6112232cc6610cc6046a320c4d32ab5132e26583fa8c7b02046e5417382e618f420d84171ecd18f689884231ec517f63ad92f90eba4c7408289c102da135c297c50f0ae11496a418064889f19fc180950124fd10d63f1878505d10fae21a83eb199e0afc2278b9887d7113c5cc83eb0f4e348a227c6091a410fae64483eb10fa0b341a9844f267e1b2c42888570f2e1ebc16d950727622cd411d82a504ba0d545cc444f87d6347c30a8d2088970d4c2f4854b269e1834909884d0e12039c0db8d74886b00ac5f843eb9a424ef43028d1c85b71ebc3c4879f05b5045e9a68117089d093e07e843482e71d047b54117a69a16fc2e0812b0b4a4b3422594151d0a032408b824f0a5d045e2df92cd269a112c74294150b4a170408b85250c7a17f440c83eb24aa158c0b943eb825603242e083eb186e14be7199559073d0c6632a86632af60c6208bc5bf269a1984a5281170a5d18f604586ef0c7218c424588788bfb4d3422594a509164b422fdc6e9166d17be0d781ab021639c22f6d4851c590f8e1f185628bc30dbc05b45df818e0db22eac47508aa20fa2e9c4110e8d16a698692f709ba120c47084208b03276456f457d8846105c7d945338f0206ba28fc01b0db904be3758687025d0ede1db844886cf016c0308fa4814b176c05242d18d260d9c1684503aaa2029226fd1fb0149133629b88ba85bf195c16f44c98a72163a25ed1610906459a25bc2630da10f9e00292128487090c5094275a76a09d204cc3e7013216f2254c8731d6511be33486ad0dc24872234c6eb2845111e30a8a7082d705ac8fc444384c645e21eec3dd07e21912220c34911fd1056067926302ad07ce0f984b087cb1504098864124310ee61e283b887b3184c2e942df8cc2199416f43b9880a1a0492b90f10fce151c3e483b90db10eee25186810c8d09c60fc82708143028422143b98c26209a039d40100e5036e06d8dba828307440a0439b9b16433c001438b8c0a2a121c1c593140d0da62a382eb869a0baa1b1c35702560cfc563435782560cfc69c4351907621143c287970f5e0b6a1a3d59f069508be1179558868b08842d542e982420ba42dd84c686871e343c285b725cd0246048843320b90cfe305860515950cb63058a6283a714cc0e942238b52088a190c48b07710c6e3798e2085eb0174254429d81923892122c297131108f6215889c842f03a45ca41ef8cfa24d20b1d3c31c9504ae9de80a4821f0af43b940a5821e0294035c3490aae0af471a8773268a01ac14e9174814b029451185c10aae04ac34980a507d60ef408780170b7e5184330866305ea19ac4fe85372a8e058a095c217014a0fac1de810f002e16fca3086630caa0bd433589fd0a6e1e840b140a5847a1ab408786e3025637f4052412b821e091409585bd11060262095c245047a085c08785bf07e6155c34e824f0bfe095400b8883117204ac285856d1a1221e40ca800703dd09162e08245002e0ef417ac82d0d49091611e85570d26085c087869d0ad64ff446a8502847b043c34e8562842f043c10b85570a7a1ab43728e3b0d26220c1ec4217821e14f4951869d0ac6559c0d386ef06920a943188b37091a0eac27a81c513ae4dd45c9410f85ea043c2ab86e3002e1a9442287af1086203434992a3048a085c304823c848b155c08782f50dc6005c35288450f5e210c40686932546183c11ec2b31726091411e42f5821e0bd4951802b0cd60c6caa4422f80a608ba122c6d31751085e42287af108620346a78cdf0da62ce2087c217021e0bd451192a30aae0be401580170b82275c34f88410f921e9441d87970f0a0ef41b48d5f192e2ffc6a08d5b19c2345419982cd0b3247f420282450bae37ac3e5431b85660d2a10bc2b300564a8c00b810f13ae0bd45118b930b7e1a7c41c87ed10821f2441d8797042e14cc48c815d06362dea10bce1d065a0c8410b432d963e181c3078bc12a162f1a190c609174a4adc5d642179ab2351ca858d3e821f043c1598bda821f0acc2ab92a3002e16fc17a8a2309de2e4c08782170b81043e93a810e842f0fcc34c886102a60cb4087c321021e2ea42a68216865b43fc2a3810e8643043c5d486070c1e15345e3431b86a631bc75592130bf629c218bc4a72b150bd615982f4860b13240a78cf3145d0bde00c887885eb00ac00b8bb716ba091c11e860928210266330809924310bbe1f983df06a10b6605b8dfc84470b74111406ba79216fca3087a300d50b5e373863885a353e4a4c424f8a82288c5884247824218f474d869e847b2c4c58d4239861e110420284de845f09c41bc80c704b1085e5d386091a8d07be58a8a5482f314c4294416390c212ea08bc6b91231043e352884317523874406928528c628a2086c535109d029e5778433159900c635681f9053500ae01883630056477c9de8030813b0154aac403180622d8c01894b9022d00c604e8347006247c408b4031813a0b44018409d813a043c0538179022e1a6419080310cde3a548f886b50d82058c0864179822e0c8412780310bb605e44a440a7813a045c127802b17b2027408b810f0062093c2ed80a70a05043e04e811700620e0c127810e82c7015c34a409d8f4e02720a8c3050465) (q (ReplayFast.packedGroup 6 0x39c414a817b021243ec6ed90c90182459c0d181cd06ee081426b85070d3a1d9414884c522ba53fc00442059afe2eba0d1c75d0bfa4ccc3b2826b175d0306074857b0b521d6430040638182018a0ccc02d08a611741bc902e818304e48af90230e2e1d7c88780e9007e39fc0bd8c0d205e06840c981a321f606c40e7857b22ce030476185068273443c03181390672432209cc3d322c210ac7bc80e9081e00fc31584d709ba141c8b38765055e15c428781b302f600fc3a5875f2206242487d837702164a3caad831d00124572031c03f042d01168b283d3081e00fc016804522be015c2158f7922c206641028139245e459c07d90c909ba018c2104199a2d200848b28f7901ca45840bd8199031a40bc87d803916ee1c4438980bb26960254780845322c60ec45c88641062603ec86481b90b5205b485a9166808b0f4c207803f22c200ac23b813b02f60664817804508ba0c321e9c03f129109be5638acd0bd22b2201fd165097e39f473f84d309a2457c1e983d508a600fc7bc916122d211240f0869b08e208c4137862e88930e943de87b5018b26ac89f403f88b600fc81187130f6a03148b043d3a2ca11248b284d322be116c25f802d2ae63de401f90230e261ed465083d288b710448b043d587aa134c8af916509e2116c56143d5a2ca135c1ea844909fe2b3400b91688893134c22d915e87ab4584269915f09a24594208802d1cfe2acc285845d205e014c1bc884b01610f36a448adc879315c4573916686cb0d949be43b59ef201fc73e8e7f047e0e4c8ae915b050230ba185d1610702102c8b1830b0d350ebe14b848b1b990eae7bc803900ae135c73f83b3076a0ec44f0916322c219e47139250867300ac189c1090c810c3606f88e701290ae62398878802b45a401684530162096c11890bd002a44fc8ac83c7079207a419c4015a17a44fc8ac804b0b7207a400a4295821604dc09e817b032612fc817845d0e490a468b0916b0d362d9c772426d805a0c3400d807922c201848b2847701d2103c08a802f046e457c87d909301fe05f40d881c522ce15ec0bf902f04da45740ad83110462459c016801b00f245a40158029046e457c8498295170a44fc2dc82911bfe0f542ed92be8523006c03c94f124320a4414286b90a7a1aac2834291a4ce150c2ed83ab1bda0ae2136c07f0c7e37e48ad9159052209b4129430d846e457c9e99167061a45948b0815701d2103c26b8baf26661f7441b430da12608dc0e2930f005606948b4913f27a6457c2dc81570092135c8b084bd074a104c6de83cd19c908de2158864842f00ac09d417f88ba53346d640f3836a06cc8ae830d2191030611b9160808711d48b1402d805a459406b916100c211dc1d7902f018203cc887804322be1174022821722ba45a42e987dd0fb64ccc63d934b175e07840bf84d70d36143c189421781e6443c07a915b00fa1b4c8b280d7050206d43834043818203cc88780f522b60ebc817916522c200b406b80c900a210ac021845308ae458c1d8848507ee43ec26981b12126112410b916a8087030407a915b075e40bc8b2916108ee1b4c06b913f11ce010a060c3af205e45948b084771ef211e4060447b89ae2eba23cc453005a0ebc817916508ae458c22e89af22bd10ee87d90fd22c505fe06b851d012a2ec40bf43af8da603b40778f79221e4fb48b2802d22c203b47bc80ef221e08dc078915b08ee1b4c06b80c90e221c6438d87cd0efe1f7c24e857922d220bc8ae85750d8a1b5c8b5869b08f508de26b84e90c564322060c6d322ca035c77a8b76805b00b48b080c7019245948b3857b221e138c81780c122c60ebc06380c922ca15ec88784e3205e03dc8ad86db018e03248b2857b221e138c81780f31ef21b4c47a40c1a2ca15ec88780f722b6031c06484e3205e03cc7bc84790da60ea422b86db01821c8438e93330f620e042a4843a805b459c8b08237005a40ba1d7d1650192114c22e8d5d22bd00b6016916508f21b4c37b8f7901ea456c36e87dd0fb64ccc63d934b0de6458c1d4845707020ebc21d84dd21f6143c96490c88de7459410b8043227d085e229845d1b360ec48af402da2d600b48ad80f51ef203dc88786d322ca20d43ee86d30de500b603e806122ca1b4c1418b9f042e1f74887936b01e600b211bc0f101da08da016cf79005a44fa37bd16508f21b4c36e87dd0de74dac5bb46e7a5ca43ea36ec6d322ca035c24e46db84ce44fa0bfd09302fe458a36cc1831ba255da369d16522c21b4620b916882ff05ec0bf90fb02163b6a360c4e921911a7e56981c914551a367068e0b0d8512ee0d6823b27290fc6002884c87bb1a3433490cd0b420fc41ee94610975157634495608aa30f3455a411b928615744468dcd0235092e2a8824a8d2b0d4c05586950f521e143cb877b26ca51ea34ad3b1054a0092332c7e51341197e0708d6e8a2b470c28a90d88b7b412c486446b8a9e241460741ed89fe2b643748695077a197c34f928b0caa1a242de8aff078e2b2cabe9415166e122c332842d03da11ac6e78aac8d3f0cbc3328aac8d2b1a5432f8b0c8ccb197c58686650d2b13fc56c850115ee13e457186e910d5199632f8b0d09fe2b642808af709f22b8c37494150a9e184c6078855101a4a1451b81ed877a10b431c81ed0b8223ec57f83c71595197ea0a88b50c4e) (ReplayFast.packedGroup 6 0x1194045802d1cfa39fc06a827b011a065436185870862135c27490c903660032046c05b0a464b9202dc01322ca000c8af841108ee003c88780e908a600fc849916700b606dc2bd81cf092e05f43ee90fb266604e45d7406380264594001915f082211dc007910f01d2114c01f9093091211148b3805b036e15ec0e7849702f605f43ec90fb0b524cc48644013801e443c001915f22ca03a4009848900c5004e8b2800f221e000c8af803f2126023400984d709d245848648477082236f405dd2472aed004e8b0808d001e00fc0098f791bfe499c05d8585050a148c5fa40bb80263de49338dff011a003c01f8431050a14dc3e24013a2ca11dc001915f074a0184009808d0a8e003c88780e9007e424c024842f2046387c38892f701762ebc34081270af210c487d807f01fe06c40be812502da10fc37a91ff094e0b342ce9268824f459423b8061011a003c887808b007e424c01680d504f6049c87d85230f89049e03f81b102fa197a046c00f221e4594074800322be018e8b381b70af6016c0e7817b1bfe3de420f8063106d016e8b08759011a004c001915f0eba4dac8118f792666459c007910f007e2ebc09c85a9002b09b486440138006116c8af400fa2ca4584001915f00263de4811871b0fbe4dac072805b002a003c817802d024e43240ab8ecf02b6006c87d807f030206f40dd916722ba12240e8836b242d060623b800322be022c016933704f60354245916b0c7a0a0c8ac85d322b6057e22990bc824f11dc00a80c50006457c0098f7920461c44986936b01ca016c016842122ce162421881d121f609ec03f81b9266d031601f81a32125004e007902f0006457c016804d00f2103c8b09169074a11dc0098449031a102434d80c5261a08c4045802d075e207c864842122cd03161d287b30189004e016800f205e013403c91610006457c1d28061081e00fc0099092817b00b4026803f2126457c0248baf0892114c057839102f643ec2e080ff15c20f1c09340158006457c0468711204600547bc408d89ae000c8af92f7175e458200ac4d7001e40bc001915f007e424c026930f081e45848b48061074a2ebc224801388a60e4487d807f01fe0052007c00322be003c26b801322c2459408480df08ba2ebc23b841102f64ccc3ee82ab2465004e007808d1ef203647bc84d70006457c01f909322c241b46ec871125ee4c346de80bd097a54fc360400f807e424c00790fb03020422008c41322d1003e76790c902be459c01f909301fa000c8af916522c2104423b842109ba1d0c9e78dbc800700fc8498003205e00448b091650212037c0c18181221e43ec3a28f790cf237643888ecf219216a40af916680070ec401f9093005a004c2318055015e05ec11b8f790076003c207916501ca01b438992d300060ff425f8127034703f407f90c91d9e43ea001d4610006068c02a802d08c602bc24494f128e9068e2318d5c801f459401684632442015405783b107ee26c42d684bf007e424c11b8f79007605ec8b0825b08320394036871325a61d8c093800f040e44fa0ccc7dd102a17da0c6c03f212603f407f90c921f63b3c23d9160821345848b2803f2126010423b810922be1174208830c821308dc8b2803f212601047bc867908be0422009c02d08c64884acf8e3300263afc1cd84f3099e2c42009d16100aa118c0168e330762135c01f9093081e10ac2788f7922ca45a41fe803b01ca11dca30806d008a000c38887dd01f64bdc0cc830b219213a4a7840118762135c045802d00fa0634207842b22c23de41b3916522d203945bb8477008a1c443ee92f7080e102c008869b0332122c86484e922ce004c6e6418da2ca068c0c68f788347135c1d8916102fe037c01f9093008201b438d87df08ee1c4497b84070022066486484e922ce018403e808b005a068c24580d5002721bc13d801322b9068e8b0847709ae00fc849804101be01b438892f70816068634d9168833325bc92284771382108487d91671dee12120c6c02d0ffd05fe11b86788273135c26e8ecf219104de0728dd480e7408ca0085d480af00ac09b403f805a00fc02b80731ef215e48b0817f22ca19e423b80e50272457c269818d08a6125c02287dc831b04e48af80e500ae00fc2bc802d1c6655b481783b116ee458c38d8457198505fe01f84fb00ae085a09cc057007e15e40cc9023280220fa039d57309f6085a02bce7f1cfa00fc02b902f005a014c0398057205e00fc0d08e7d1cfe0c22039c6a70161010e22984630086125a02bc03f02f615e409c915f02fe3de402b910f22ca19e406c8b7700e61c5c8b3875f0759015e0bf8f79007204e48af805702f600fc0c690fb0346432421c957922ca0eac33c810908a63b720d1cf790af245940d19168840b06e498680bb101e1e4c77e827b06b60be41b6915c834706e401c80d9084604245bb845308ae1c4438d916301761f7c881850f260211cc24e417f827208dc8af41398272037c8b2413982f600fc2bc802d027255cc8b29161081e11dc0bf413982f63de4606916482132ddc06c8dd6818309ec06a407381d200e45bb87130e2e4d2c3af80951e021f4c229843a80c703a4039400b805a002c140916b098a4572022ca191ef100fe8b283d3081e00fc0168045221e03a409c915f00c63de4027916122d200ac1d280210276))))) (q (q (q (ReplayFast.packedGroup 6 0x69c07b93bd0dde162c2df85c12aca19842d2805b0dfe0af40ed87450eda0b040c88293276a05e41f48627049a008409585bc80b7069c2e0809701ee4ef415e805b03b6158c1f180a5073d016e2df82bd0eda19543778627111218843f491830256090a026c0f12a8501262f68252808b25cc2be91cf08363eda021c1c925be1a941a68cc5108500fe3718636806b29c437193f708c100c643c8770805b150c1a480ab097609da00dc2a50c264d6200ac35307cd004e1ac9358801f07542b0827d05463dd2006ccb116ed002e3eb861c800700348b0800322c600fc84991650da60e049e7871b00163de401d8a0c8017003c0bd8109205e002c88786d30026063c0cf819d2672000c8b1800d22c20e043de92d322ca00b41248745017a45a2009c00f0016443c0bd8109205e067c8b28e7d1cfe004c07280eb1ef2456c1c98e048027000c8b1800d22c20e049e7871b001e002c887817b021240bc0ce819f031e00fc849802d2a5e3de499c8e050026114c05882bb0461004e0019163001a45841c093330fba459423e8498801f00348b0800b221e000c8b1803f2126459400792331ef219e401d801181ca0e32007d165001a002c88791610006458c0168e7d1cfe15e40078011205e037c22b86d1244d00466ff836508ce381a007d1650006458c8b0847d1ef219e4005910f0006458c01f909300760394039806d22be1c6c3ef849708a6115c4e3902e801b003c26b800b221e003401f802d02ae00a408a81132546046a007c4d70016443c006800322c600fc849817b001e3de401d8157018a3b3c08a815b21f600442c4916722ca19e40de851101ca0e12008c00b221e00b40f182d1099a0f22007c4d70016443c0068003005a39f473f815b1d9e055c16f90fb003601e49518e050a02052c005910f0006458c2c4916722d214440028aee801b4584005910f005a432400684dd22ce1624404400d801e003401f9093219203f4001916322c20ea423e80610016443c04180110702004c39d8c7b26962ec421e850f002a459c28890fb006205ec0c7902f0082025406e809b0df2456c12d81e5048252148ac40318016443c2078a1b02ed00568b0800322c60ea423e90c9001a004420680130e7631ec5d8850f26964be42e1800f005a00c44499159006a005437f915d0dce002c887803f21260cd4775902f009a0afca1f40358016443c016889322b200fc84980fd02f6010c87d8dc5006a45740eb8fd4808705ec005910f007e424c043818f103e40bc8ad804101ba025201ac02d1126456401f909301fa3714381915c806345840019163075211f400680130e7631ec21e85f922d50056005910f005a4bd2009c00322c64584864800d00220ea423e840d007e424c07e802d08422704a29916721f6457404384c50341004601f909301fa000c8b183a908fa002c887802d1cfa1ef43e08c7b248a10f40a684211382514c17c916721f6457404384c520a2148476f8e41071e1b54018400f9ef200348b08671007e424c01d800322c6458423e916501ca3be2006d0c922ca114c00191630016443c22b8455205e457c02a89c7072205ec0cf90fb001a03943a28f78801b06e401f90930006458c8b0847d00c2002c88780830e8a3de433c803b00da0ed41028710801700b400581b722ca0034074857b205e004c8af801108a638cc0bd81cf001e1d72008c015001f003c006902f22c2004498786788023000c8b183a926d64ccc8b280e9007e424c0df80112a5e3de200ac00b22ca15ec074800322c61f7491a4013801e0034817800b22ca15ec001916300e6004a007d161081e0054007915e802b000c8b183a9001645942bd80e908fe115403984971ef21f740089333037d003e207800d205e002c8b2857b01d206dc016842b008a1d743ee800f039d004e9878f788023135c0058547007e04e426e8014801f05ec0218e328017002c8b0800f0022457a007c17f001700fc849916700b63de401d80e100da1c6c3ef871126d601248b09165001a40bc02a800f219206cc005400fa2ce0124006902f00aa02148b2800f00260fac8b0800322c611f41d4803f2126016c7bc803b01c201b438892f708121a0438d87df26d60184041802d1cfa39fc00581b101e606d487d915d02223b8c262831122d627b42e5803503ca1bd408081030fe212aa005c0850006458c23e8061010600b4407827b001603548ad848d22d618f48ac815f0931003601f800d2125016e11b80498006458c8b083a9001e457c02487db22ca03a44764049807e424c024800322c645943da845519420f3a009d1610006458c01f80632125003e8b0800322c600fc849840f0026016c007806389ae13a41c080bb2191016e01f90930026457c024840f0006458c8b083a908fa15e4280916501d2115424b87dd26661edc8b481e1079e170c2d68df304dd004e207800322c645841d4847d00c200fc849802d085645947bc916901d200ec0368021008a1c4497b84090d3613148ae81b516f2224c8ac400fa2be000c8b1916508aa03a48b091690ba61f743ed933318f6078439c869b0a1e524a001c03f2126003c8878003205e00360c1810880074584007910f001a43ec0d8807f00c6004c8b284530006457c045802d0182104423b806129b9003602d806300264594001915f082211dc007910f01d2) (ReplayFast.packedGroup 6 0x158429886af03ae201424581410dbe192411f4063802e2c1a026c04d09fe018c5118b0080c713fc02691dc80b7114c1ab404d802e288c951805b09e22b8402686a510724834554806316061cd454a406389f6013402d855709e22b8403189971a69018e55486a510862034519885d250a3a7c96f854705d62c0a02dc55709f613c427f86a510761e1419f853f07c2538402d802b006a07cc9468063016a047478e806f8c0a2a62031c42f24824e1c0318ae70d2637b2031c6a510761fd428994d480b70cfc1f0849506c101563028a54809b13ec02a8af315ee176c026405589f64e72026c607158901260158035806a00de53a8037009a2404536801300920154480805b14d9013601b804d27de016e0098062809b29cc480812b14d900de02d8a63009a00da02dc9012aa229b201bc453006e29ac00993ee806f114c5308a7509260cb453680370ac613cc5338a5d03de0d4c1ae805b14bd00de5308453065a29b4249803714e613cc53393bd08d6111c537403794c219cc4058a1f006e360ca318a5f0a9a0e1c534406394e201bc031860714c501be48085c114d9018e4808a6d14ca00d453a8a6b077a018c534854d029e1f849069449277a29ba031c6e9120229b435785351cc6567c230405ba07e296a02aca6b14e22404536805514ca00d453a804d14e6158c33986a3143e20ec42287e30c121ebc51e959f0b820ef418286af0a6a29747318ca70de2297a02ac03514ea013453884ad1d520fb429f84f3023a4334539856314de19cc00b86a3143e185441d884318921d44304880d0a9a28f45348185070e297a026c90114da176c6a68a628093299453586c514ce3e2c251850500921ba40268a6d09861ba420784a30cfa21c443683bf07960f1ca0a941f0c261f8c607846b186a4a54429885529b61fbc406899d0afe11dc07484990fba4c7437e81610b2e01ba026ca67283e1f8c45f9256809329cc0248a6f002e111c624404994e624045368a670172433201bc60f1479004e01b801327ce4ef401b853100261bbc2c7855f166d00de01b85be807315442478405145900de02685c100e613dc01c84fd24aa00dc2348158806f026c2e0807309fa0134335865b0cc600e432a839900aa1bbc92a85a32ada168427b85a50d3a016c03180130af2029401b8001009202b47968f1b09ba02cc2e485c51e46029c79840b39afa35c42198d3c815b16b446740498af23c9c8419067211a02f405940378af21bbc009804d00c6016c03984f70b4a16842e080390caa168c27e956d0cd6196c3318399006e015404d80a524aa1a742d68048814f0a84a11822480930f3405980a7009210145828aeb08662b22024cf131ec63cfc7b78183036636dc12d826300923e4a053c0ad014e106c05d80bd04a240a205ec9cb02f605dc09640bba00a060c2ac936b21c61d741d640b3956e2aec2198ab2814f02b405380bb0166233c86140bb919e44ca059c08308fe13740e0910b27ca084413d87110e324c343e7824f0be20be49bd82252225029e81280a7204102b66a480e101b24094053c4dd200102961e68de120d6029489e906121d6029c8aa40a59b1a029426e9059226a454c053c1831395029680390c5218e060c9ed409b80e600e432a802b0b8213f4026866b0cb6198c1cc8055006e49542d1956d28ea1a7402d8063002616b42bc8e1b014e026c85891f7226e47a482e90e71b1a0292053c4f702ad026e70d80a7015a05ec04d841b225e42ac0c19052815b02b420d8dd90df617da056d12f139a437a053ce1b1eca3f4c7948fc91e2a3d040db80a589ba1b6204dc13b0aa200043938f2880e701340398922812b2d5c5a88433167502460538b0a80e70134095405b8072018c02680130dde16fc2e085a300a213241fb403980c61bbc00984f50a02455c0d384fb1262103c02685ad0056518404b944b0276012405980730002024403e85bf045a089c19885a1259a029402d82b107d203ec04a80d9007237643938711215e42c484890e1212d02567968f21096e3c92048d0a32142429483f8835002e0662039c02b19a1018e49881a7091a0a5c039809112621bbc9ea850100c502460268bf50dde18c431c92a3091a0af404d80910aca21e42b18b372856021404a409b8dde18c42468639009a13f417b8e9681231bbc31c82c50c62018c048409580ca016a048c1430c610136009804d27ce20ac3f486ef04290136009882b0dde0134046d415271e1234039d3bd0c590136026806d8bb6158a026d3bd0dde01b4026944b2a1e02b2036c0130dde20ac9de853b08da122459b405b804224344788a13136a02444f540138cd61bbc2df85890b16196c31c831b01ee076c02d85bf0cb61bbc2c58ec309ee140401585890c7219ac18d806d2b3e056c15294150c2617043a283bd277a164433084fd03360644097836f0cb205e40ba85af010e01cc342808d05960254009826129a2191c3cc8118812b0b2c34280bb161a025404d40bb84c2191c674409b8c0e325a04ac34f0c1201145d0408d8d0a29c453a801312f101ce0398a710c0e2f7a043c36f07d60c3c02240738efa01cc6108607182501ce16683bb150501b6234805a80c7208c3f4812b04e5016e377805b034e0e54318858b2aca03dc0ed81910b820af416085bf0b120c84236812b073d016e3778631012e)) (q (ReplayFast.packedGroup 6 0x1fc0418e810a9a1fec3fc879f10aa049c4a9897d22da306c2528917062a24da093c07f01063a043fd879f01023aac43d412580fe020c040898513be2a4c569926f1d5502de37480b6823701fc04093630236260c4f78eab12c1046e9b187f300fe020c0408e810a320cf44bb4115a5921a2c4f884ec816f065c1a48669016e1b0a089c113069202dc77f410fa7324ac205bc08300fa02043578027016e37940878dee816f009c5f786af01564bf408a87a304b202dc06987c4822b009c96280830102385c74e883317a63a82089c8690c1a004c453410fa7324aca082ce7b113103fe03f807d1c9e00d203bc0770026281204ed16d013903b6748916c819745b44b040c3857e02be434809f8c1222ca04ec02b125502463048a1080ef1814508407588021f5202bc0ff0069014e03a85412b3e014c0d6809f015612b490c81a90066074ca3a805700ee27a41cb82d880ef150402984ad09e201d4acf805707ca486403b83a10139015e02b805380a600cc057809106dd02be057809181220272057c4d32b3e13c42a08075095a0f9404a84f300a600cc0378065125202a68d08fa10172107c8d24095a6aa01e407681aa8123014c01984ad09de134c357865306ea02dc24a876e80eb0af403a81932b3501de3a2807901da06ba03ac2bf00af00cc03a803300ca150427984ef00a6567c494807700ae02ac299827880ef150427984f11779015e019805306de13cc03784ad243205ec278825b07f2015c0288a15208901d62798065095a486425883df0d1d014e279803300a60afc0324053932e0afcacf80530dc64c1c972405389de00cc34884ad12ba01d402982870ede024203ac69100561ab433680950cc64414277803300de025403a81df018601dc019959f0cda44642ef80a9015d030e4a88b2716662cac1a791191c220c9a04ac66d095a4f844ae84ef00661a4401586ad09e2567ca658095015314fc427409580ea077c037876f223e0bcc04a82b3018617cc0898950812301bc0ef8065012201d488f409d8de237f2019c4f12b3a00ca02bca0b243100ce01984ad00ae0a1c0924057806604c4256809d09aa1acc02b8ab8813b04c4acf8d8b013a046a02bc131021e1a643368ddd0186043c6ee803302621a64acf84ad0cda486417d8115003e04ba019c0530262043c34c84ad0cda02a46ee803300ae07d41a2405780ae1a64087831f01523774ac680332b3e04c4256866d1a5a134436180cb0d9e04140fc8126820b0b9c2d54033821e02a46ee80572b3e1a6433680331a5a134436181052b1a0c7c06586cf0f46049e9da832a820b19b405484d12b3e1b0c9e482bd065502a602b959f022a134c17c84d70e2a1ca4325804b00ba02a401983a32ab24e6c013849b25d6041439d86f903ce07a438f93c90e4502a61d086af0152490415a80b681531a646964057ab3e049c02b86b302360074054822e80af049c0a986992b3e12b4336812d0272015a096c12d045d04e629f80a88263558cacf90ef0262054c17785c08263043cab18ddd0b4a04c43d18e348263567c08795631bba288c2e083f3022a0c643b9412f8b5604b600e8270821f13c4087412782620496acf811b857a04543b9410f85ba567caac930f021d046617d80b880a7014cacf936e822b4c3c4b4807882274c3c178408f811e04462b68030811f023c44a86e30222508c28641119c521f44047c08f110504263028d7c820300ac60140ff8ef62a4a07dc4af004626c429640f39c5648da075c6870dc215ba074c69f1541037e1998a928167016454c80670c122902037c02b066101660378a9501662a7454d8a9900b2004c54940dd898e047406840d9800a1a82064c0050d4902ce3d38a410c122a62036c06f00262a5202cc0590c0a3ac43048797002e00ac01a806d261621143d780b3152a28cc94d8ca725762aa44cd83870476058a059c6050056005c3048059015a01b601a8a5114824a6c08e80b311f90166304860500b21a74362895700da294202cc6070c0a04ac563401b8172032406c86eb09ee292c02c8a530bd6101477791b71d862d8c197801b14b21a1c27e83b91491006e5218a3f14961a041ac801a80b3032427b8a4b0172532c27e8a5914aa292433e8595078a01641658b63147d036629d895881931bac9fb40b9957602e4033893a817302e43048607148a255c55940b9805600d45138abd01b22afc0648a9f0de202e206cc6e327ee24ea05cc6071566502c3048ab5148a0d0405c8dc28193289c00b930b06a22a32062cd1924e503061d984ca817b0d2416740bb8d0a051a05cc6b127ed02ce9de84de815b51840e140a7800a4c2a00dce85003618e2052d4610bba45c471a40998132158a039c24715a5019e37493f6801f15848ce93e700ce0c942b086e50d26406c2988073001e122c29585270322193c3bc407380e6076c07b81a680cf01cc2b086e500ce026e343848080cf01cc032802b160e019c052809b06da0a7c1988733000502960528066813700ac03980650ac21abc4e4827d0cae19244ba8ee31dbe177c85d836d01a60cc40ed809b0d4e14544128bc2814b01cc5484067834e03dc2b086e50a623dd436f8657052e149c24580668137063c1eb4067a0361584446886f00ce25d2039d01b0ac21b9403993e710b20764ab480d480e74f9c37280c901a6) (q (ReplayFast.packedGroup 6 0x27e44da8433092647d2088c1110285052e27881439446050a078c0f1244217020a1c1432546004c0a585c109a653cca0a86270061052e356814b1d86133c2e0414ba54600ac1a54147a5461b8c01586ad1b8621fc1a541438026142a013c0270895050601382ac8273009c21b4135804e4f92098c02705e904be01392f0825b009c70c4127804e3bc2092c0270e61046e0138450822b009c9414113804e1c02087c0270ed50416013932481ff142c019850c81fb0b242ba40f38946153c48840ed8c0a2d3a06cc5670fd20f0a061caf10186032e576860515d1030e05c80c315da176c58a40c39c6a0b1c9a240b7978a18246c440af8c0e3242053c25f04ce4502051c4eb02b5027e00b807e813b005c2fa4093804e06cc07e95771de21cec98e934b0eba024c15381cc812319fc76b40839616004c4504081814603ca03fcb0b1142004c09a8acd2aa201f62ed850c80f70b34ac586470f0616ec1994077823a00b202cc69d00b1009e013860500f620ec03b407b80561e5c03e4027804e01ec1bb8065010601fc0408091142e029c41d8797015d020e01380170106207441e86a48107009c03d837700ca024404e88ad010618ec32180d910761e5c9de807b01022824a8389668107009c03d837700ca024404e88ad010602043018613013e282405b883b014d02de03d807f01021e5c7558966813f009c03d83770a490276013807b0106020433a929f01b2282441d86090c0e004c3a8890f136e27ec4ab818711e5024603d802b00ee20ec422879710361ebca6588ad013a0d3403e80910c260dec152803e813b532c45680771076206c3cb802b004e01ec1bb806500fa36c4048c08301021664301407d94e245b44b64077804e005c3524027813e009c434402f8f2a4ec2013c077004e020c017802b012202dc279807d11ba237c46188d7013a480203ec091005600bc061803500fa277c4c181870e9e4d8c065407d8186220403e809100ee227c03f8083030e07243a787550fe61eb44638516816f00ac01a802f016e041444740b7805e009c03f808311ba2344721809d8ff61e7c8b688c8812301dc27e807700fe020c048874f0fe64d8c04e8e430a32129c27b89b8813b00ac01780cb123d0246015802710c603fc447407d917a024444f809d00ee00bc03e80ed002602da076c07f0106279c721851b137a13bc4e940b780fe020c30289e31c8613f44dd407d80ee009c03f807d0ff61d5c3cf8013016e18140c484fd00564afa05bc0c300fe02044c580af9d5625b2048c02f004e01fc04180af11e6237474087fb0f3e0242057c02f018601ec0c3811b0e9d00be059802710c600bc03b80af016e03b427e89fa81db003c44f40b7815e01fc03e80b70056003c01a8e4d15a502de017807f00fa270c076879d0eaa393c05b40ed805e45b405b40af805e01ec03b807f0102061c3a7936322da0cec1a680af016f00ac49740af830e1d5c4088761274d01ee0618880805f096c03b80c300fe020404e802f12da262c755879d0eaa061c4fa801303161404500801b14e100be03b80c300fe0204057807b0dd202dc4a9891706760cdc496802e816f01fc0408eab122a181c0b4895a80f702bc8b6807b0c0a259a03dc077015e45b40618953013a01ec041808100262a4c0c387530eaa181c40987ad12b64a7ca2a88ad07ba24ca057c09d010602043cd879d10261d54302929f115a02dc0578034816f030c9de8987030e062c4f940af80ee030c03f807d1c9e4ef44c389bb030e13f44f9409d804e020c04088eb01221e6c4098605253e238c9de88ac8123009c061807f0102232475588ca80ef009c47780c3131e01dc4fb81870e9e4d8c04e8970804f009c4b880c3004e263c015892b0122242c8b680ed0f2e04743d488d31366181c50840918122009e0618113004e02ba017c93706a624ca013c08300fa02040138441005e02dc81b861f021e436c616410f8882009c05b861f259200bc087868b09da12e4958410f804e01f404180b7088200bc573905a816f110405b80d3292a122c1b8810f024902de0178441004e19a403e8081024e379450e8125016e1a1c2378ef3076d02de03e8081255a40cc040807d143a4b248019039022a352c26e80b6824b009c0178349284209d403e8027010240f40179421207228742209033022a0492093c02f08824d0ca108e73021f043c01794210882009c03f808300fa405c80c9011024a1b1c279899312ee27bc4e1834f1c86253c3fd879f201e45b4191892e824b1b1c05b89fb0a9227ba017c441004e04945fa923f0cd2020c03e80811bde40dc30f92b11de614840178667024e15cc370829a824f01f40418081206e034c246880120be414c45685c520b904962378573091240c205bc98113b60d4c4af4027869219a409286e10ef20494370802b016e009c05581271bfa04bc096860b135904b603f8083025a390a097c60b135104b6096860b123504b63fd879f22da182c4ad4127824a1b8401580b7004e01fc041812712ce278c492916d0f3a37f43fc8e431375049e09280b701565184370868700fe020c040949705364402092c34911fe02dc01386e91bfa02ac03f8083024a25dc4f789b71386390c3fd860b0f3e28248b68749125d04961a488ff016e009c3748dfd0156049408d87e1024e26b430389e6824f) (ReplayFast.packedGroup 6 0x27c0648af1017e0d4403780190192021441d40bf80de03b45a5409f800a022403692a3165a091c5504089804e00ac044802b00da4a8c5f5807315e2009c2ab80c910722114305920d0f5e2fe429d8be52a6a504c8f9406d8006027c2ab92a3019201243068845004e14e45528a2f149a01b416d8af12b3e213a058c8450f5e20ec3cb9535276223dca83409f804e004c574408980263012042c435193101be0098027804e018e01880ca80b700c4574402981ce0412013d2a3004e33dc951802b17d62cb4a058aa119ea181c3028cd919e220a42814027a54600ac01380351692361403280c900b600a4578405ba546051c608402986a22a4a013c027005232bc30480ad16f900a60138caf0c0a32aa013c02b004e2c7460381c92546019400b854b15e21b8c0a5402780fe016c1b180270b5a00a42ed93bd002e01cc05c814d15e2124442282db06a6152c39b92110f5e23645a6837b038e072c30a82830c220492013c55700c623645a5806f0c1a01cc5788605004d01be2ab80c9107248345a5860d162e00cc15e8b430e6a2bc406184e7007e2d34309838280c7032442287af108620341a8928524f20da45784029802e4ecc8fd4019a816358a008c2bd0695003607381b70209000ea8280030022546a001c00d00060084763400d8006022435f8021010a103c3348227045a3a3c6e98ea31bea43bc121800d05f2155a001c003005208b4334840f002201fc0318e591ba6006407093ed0af21c6c3ef805b093e3bea031c66900fe00141618ca8805319a404f8ec68007193432480291d8e21e400185c31d72178ca1e8229091639946e08ec1096a3af2001c0f7005219a4763801710f211cc2078b0700c6000c1148e651b820b0c0f18ec10af204dc53b40638b923ae2014c3950f02089c32686490bc619a40148b07044e15e4116840f00c602c405f806f1b7217246e440bf9cba1724735406f81ca29dc38d87df00dd02c674485c91dcd01be15c849c80c7103c73a8dd3007a21e42398efb01ca084a014c2270cd20e5403782f9038a103c152866b0cda01cc00280c91d1e21143d78efb00c60a2c146837f2422315200cc6690cda141a008c2c30cd619a400882bd1329004600886bd0d7e1adc336866f0442320443c801900520084a0794e7027e1a32031cec71cea08b49ee8dd325f600f43888a0c802302c40088669045a3b1c75c80030b92018a058c66900fe02c400b8e7481630b0c00882351952001474782f9057a079c6e9866d00e619ac7048efb0c260394058840f1c061c4438d92fb0fbe083c70a80bf24261264229835e81633bb405c4011844e0b0c334866d002201fc039836f00123ad2008c227045219a46e08e65007a3b1c16284d7000a2c1c75c85c508363b2c0f58ec100223af2052c6050cb9023626c812c804f19cc0648839241a20ec3c28005066647cc9a78015004e07fc1254081a65e02c426080dc80fb16dc2da91e280e700ac04680c910761e143f1807300fa020405282e914e1029630280728103023c0398605146d01f6039808f190a01e40408aa115a6005c03e811080e7005c047802b014a045c59e80731801045e052808f1466502c024407380f2020403e807328162a84088c6e30085023e047808c81630014734408f8162023c078c3611a6902c6015808100f20d24a48869d1c52141a052c079028d028643a91570916163481840818102023405085ff00fa159c007834921de179a050c0a10fd2220a050c5ff00fa159c00980810e1603545d5809b801e0282040c0810026359c0098081163202340098005005602041238b5e810302043f48362810302342ff807d0ace003c06a808106c501f603e8693011b01e4032407d8d0e01fa03cc2c305ad011634e807d025500c6015808d00f227440098b632556029408880450ad200c400c8029027a53cc01a889110ee226c83280c4811b029403c81170bb6050a03cc0450dd20232022d57d05860b1415b80790d1613e42df866109da2d8c04d837302be002402280b881374c440aa80291b9901e6abe8b63056e0b0ca3080a50d3a004c2d693bd044a02c403c840f0bb603c42df85c1085650540ab92cd1c02026c2fd82c929fa056c0a791ed23a63f3c8b98d8d0272454a04dc09b274d053e2fb88150fba053c7b188351f95053e2fb88030e361c9c6a48e03205101e6abe80790586004c2829551029d057e374822d127d055e0b591ef1f9a1c9c82b4079aafa0b140098505248601e408b8163017102c604d80b0822f029400981110a09026e5b1957d05861ba404d8b6327b255f2058c0b10bb6057a058c0a52afa05842e0822d274e2d8c9de82c505861a7400985ad0a0a490c1f680b1022e2a2c11c815682c72b9c0b54157808a0e740ab41618dd224fa0afc0a5162a07b20abd04f1f721c9c8ec414fa76e1ba4545811727ea4ed49fc40cd819a15d20a6c0c929d9037e06f803482971a4c00280428213265c08841018202053469e41018202052c4ab8b45021235840a7940b0dd22c1a0a7d3f70295042608495511af1052e0a58bbe829b181c6be414b8c1235f20a3c6e327ee023c0324143962a2a3c52a408f8dc6508c009808f0a0e0446371802b2546051c0a1856d27fa044498388d5068d044695180130286023c032814709e615b49fe814b022200844d289eb1426)))) (q (q (ReplayFast.packedGroup 6 0xfc022808100c6032441d87852546003c01980a10ef60474052840300ee01bc03a8b8f002a2f5203bc04500b2155c00286b5047a113203ac013008a00fc2ab80c909de003c031804300b20fbc1ed80730c8a020441c85910b56014c03a8077002d02963778219044607f432d89311a1e000a050c0630aae4a8c015800f17da0054605407380e6011201fc063001e00fa03ac01300c6016402183ef010201142ab83db0c8a014c00b8221019220e495184ef26e201d2029c6af095e346c04285a702e203b2022c063001e2bfc3048063001e004c022805314a1026ea7880168103020437786310026010c3298307001e018c01685570d261a5c34c865700b20f6c05c85410c2602642a382ff0605026637780bf0fd220ac00182c10322034c387846c810300b42ab8699165d01de0848d7a80b3004c2ab804300ee07c408e805300c6003c00280591e3a00fa02cc06300b101de0228043005a02e4916930f05f501ce3f4804280c7010c009869d112a0262022c02d165d010e02180130d5e00b434e804500a602fc28540459756010c00992750141010e01692a30d3a010c0a385628087005c009802d0aae0324951802b001e2eac9448053132e0e2402186071a0201dc65d40438aae032405c800f008634ea016c04d002700b40568012805b4a8c0078aa9114601cc5818a9506a600b400780492546018a016c0050ce6004c12d83e707e2394c3848487036e00b2009c0f1008a004c078407790761e140404075801e33b439b8ca280b300ac5af40439072483441d87f500ea154c8ff85f928fd00fe5bf8cba80671fa404d40158dde0052011c023002d00b60738104801f0d8c1b08957005a181400780a505c6155c064883b0f0a0d845948b470ef600cc9cf402d8c0a00fc29a86af014a155c064883b108a0d84016803300e610d402c8d6c805b1814571800f8c0a003c0528557019220ec3c28361005a1dec021402d823a02d40078557019220ec3f1810f017249c401f80a50f2e1e14002836104b61814021807706662d0447481ff005a0e1c598404392ae2ca2007c557019220ec3f1810f017249c401f85350d5e02944228361001e1814021805999360b6c06a8aa08087155c052800f019200fc302884506c2016416d83871559003e01f8557000a16b408986050222331c6418693001e1b8c0218148822718142ab80c910761e14052877b023a02d626b803f0d3a2c34039800f0169044629a86af01aa0d8201fc0a50aae032441d87851072005c01f8333022216c408441118222155c1b08033187904462ab80c91076005c3f1810f017252fc63e403f86c2155c00280c9108204440198017021e02e43e484530c0a329433b8075057a56746638cc1007e164c20283d88223155c064883b0fc6043c05c8017297e181464d410f86c2043c0528557019220ec3cb878500ee0162087c36128964a8c02680a505c604ec2ab800503be18149cf8c432111005606488450f5e4ec4a288014821b051400b41098cee0c5a082c283020901d641c87ed241a20ec3fa947f0aa601d4147929c80eb129c328929300ea47fa07dc3c1017103561a080fa81371a4c1d385ff0ace026c06a40fb8de2020a076c4fb095e14f476c80ec805f00bc61840ed8a6e03ec0d240dd89b602e206cc0d9225a105c89540d9883a104489a40d180621a1c37580d90c720344116876481a3140427e83f5023101de03b877a81431a7404cc1090131000e00180a0819f000c08640cb80061052061c003019d02fe00186a6816f000c18440b180064202057c0032439027e001858c811f000c745408980064f82042c0030b05020e00186c280df000c333401f803a007c2d5406b8a6a005a032d0550225018e039806500d6096c03188450f5e20e43c5920d1502228c4a08aa90e5a35aca74827f028101ae039806310761e1442287af150225045288269155101960398b0280c74a1c490402787fe02e200cc2cb06b21e1a00bc063004e006400b8af1011e04240328997016d019600b802700322bc40478997021218340374017a546009c032806b0c1201ac00c8083002e255c0574017810a00640418027019220ec3c280890ef60474068812b002d0226015808300d600644ab9446810b1814035408396fa4a8c5c68027000a152c06488450f5e4ec40738903107248348f981b7002a0a0c0358617020901ae0358027019221143d78839241a21043e4883b0f2e1e1400282f90ce64a8c00c817b19ea32bc5e3854b276200548f981b7054e0aa4243802b010629c412e833281030ccc16680b080d701ac6c4801901021504951944d005633d400c8349195e1a545384081810a02240158027019220ec3f1878500322f940408c98811302140358e0f1955021601380c9108a1ebc41c920d10821f2441d8797000a0be4339801902f602142a593b1002a47cc07381b7054a0a0c243808304760d52042d2a319e9020e1a995070676190c16a82d302da1d343a587d7021e046c30e80610bad01ae013806b003101be5e38605178900b698588450f5e20e4906883b0f2e30c49a7854b23e64ec400a81bd0512039c24387be802f009c00c80171b124c2c94d883b023a1e5c0168d4480b7099419b40279a1600644ab8bc880330064013808300b61834013944b149901b61e280b8803301b403985570112) (q (ReplayFast.packedGroup 6 0x4e00d8012810f4a8c0434139a5460bf209bd28b002504ce9518132825b4a8c4cc412b9096004a094d2a3132104962ee801282374a8c4a04009a546002208bd2a31271044e95188ae82234a8c51d410fa5462752085d2a329f903f63b2801281d34a8c1a540e389f2004a070c68b00250366344801281af4a8c68040d1a5462a8a065d2a3154102d6951836e81374a8c0ef4095a5462a9a049d2a3155902169518ab080e34a8c5554051a546290a027c6a9002500162db80d8800342cc856804f213a000400280b48003013c84e80170456000484a908f04fe172404289fe8003005c1159095211e079c027909d04fe42cc987800124d626fc856404f8026005c027822d0a0202d2027c017045a013c00980170652056c834801d00264a8c00b8227212a423c0f380510e224bec0b790a706520dba028c051002e08b479593e9211d01469518017045a3cac0708781210d00f607b8808800b3cac859803d211e16dc00290b2807b038c401871b19aa00f4847404f802613e405a404380622cf2011c0311455008600986eb0b1e473c8eb806300de47243a28fb6802f004c95180230a02013c7028013009e008c28084f90eca02540158035237e008402191bd002e057405984ff085601448d791b301360ac40388ecf09ba434a038d2a315c22a8c57285b903ed005e0098043237a008c28084f90eca0254015810d00a2026c02994b7002e1aec32b86aa8087004c01185010eca010c27c85748087004c5b192a300261d941648042809f004c5b180132546008c28084f90eca013c0098023085a46cc28084f90eca025427f8fa9005646f4028809b0c82056485090d30076070426e873d00e1014600992a3005600d401187650a0213e40ef813b224242842c080e913aa153c518404f81fa010e00491a4804f1ba4009402380264a8c01180270dd6034427b80432366013ca11808b0ffe54a411c91a4809f46cc08791ae8087004c27b8088804f2524011d2a30026013c85080ad09fa030c8d980510046009c04a930f008641248908183012612cc90c40838322020a049d2a30b02016451a40518026030c8d984fd015a013c85087650116025498780510ffe1d1445b904901ae52d489091970082060c8de810d0906035476780590126434a061d3610025025606580c2809f46cc00992a300561d948df808b00c6013cab991af09a619043ba813b0216150c04a86bb284600242ef91a4821f018c8df40f1a5463812076cec3002500c6076801f020a03c49518ad31542216c54b8807241a303c3098013006217741764105820a04262808012820b004c018804915aa183400d40ed81da004c0188ad4820313dc00940ed802603b456984f7159d03fe194801281db03b4078c01d15b503b601592a31542007c3028a71189e4e5c97440eb8cf619f4080408582ca0212050c0a10899033e04580cf236d03662da917a81ab2bd4584854f0201032e065950315f5032e2a980ca819f01cc8d940cb8a9a2b7a064c031002500be423802f0a8e154c0ae810c818714bc8de40c1894619f4382408b811601bc03b8fa88117022c7d640b9859619fc3b340b59e5642cc03790ac815b13cc00940a7a14a427c03b90a0814b0294898913b00de3d9a052c0a500ea01dc7b540a59ec601cc89a40a18e5601dc397409d9f7201bc8e8409989fa004a04bca81001e2a0a045c075237d022628486eb0a1215743554071881e01c2002c40f00090216207809c8103109c05c407f884a02e203cc411017101de20b80b880eb106405c4073884602e2037c41b0171019e20e80b880c7104c05c4059880a02e200bc529002d014e29b8016808b1abc00b404381a2381201fc6ad0bc1004604b8011034d00b6016803f206a0974820403f814e110a00ec01d003f2d8c009401d802a004c01f8079003a04a431380ea803b01e400986870dc600742728480803b004c34386e3003a13e405c86ab0ee208b417d401d802613e402186870062532c01586ad0162147c1fd801d05c2007c0444043802613cc009803f002a52f403c82c706d900fe009803f006200cc5d5403f819e14d400986870ad641f4314403380ce004a016d1412052097c8a2401581a2004a002c0050bed004e002807e801f17ac05c400580260d8caa880150aae0014951800f006621740ef9123005a0054951803303be003c42e8013009a155c00280b901b244ea016c015254600cc007885d0026013401689b1007e004c00a8363009a0fbc95181df017205cc8ba88b70456091424588f902a100fe009801506c6155c01581f307de022c32292a303be0014026869d0b861a5c11094cb222a22ac72d910d204e0214285854502a6445c9da9404805b0054951803303be003c42e8013002a0d8c02680b90a7e00b4236937d02e500ce00a8363002614fc01686ef1a52004c00a8363005607cc9518931053a00b49f58e12805b004c2ab869d009a512c07f40158086255c0408043002601641ed83ef0aae01cc322801504ae1da412a92cb03f6034c8ed831f1bba030a00ac063008a004c27780152546010c02c83db01a62f842ab821d07de01cc3228081005a014c065831f054624c2016c02d0026010c02c83ef00c6030402284ef002a4a8c1ed80d317c2155c2a08033060e24c42bb8098802b004c2ab804300b20fbc1ed80730c8a) (ReplayFast.packedGroup 6 0x1a0c165801d005e021403480c128961e0ca0d8050805f00a42518593005a128c00e8027193e4fdc52c402d801a5344a72402981c6007457280d1001a0a6410080588047008400e80c9003e00d401180e300121a0c1658ad516062ff4451811b15c20034a3e936d0d920104251885110a6215c10594d10f0a1e3c3f787af0b36173c93980bb06fa1384091811f01ce15540974023801200d401082cb003a032400f8b0317fa046c006947d26da1b24152885110ae08243c287af046649cc1be930f023a4afc0e281a502ba02440594021803e03245e54017808a005a00dc1e700c900560118009803a007c05680b5002a15e400d8009021615d402680210052153c07880868043006c00a857901361504056810b0aea002405a8027004200a42a4804501060432014c02923a247643a28063239500860568ae48037013400d80150af202b4a5a80cd004e128200dc015016a006c0528009004215ec014c09d23b100868e791d700de3eda00dc027000e18e200ac015013204e200ac0150092026400d94f5152602d40268afb0cfa025401780210cfa129c0a1891123b2475436680770bca214a010c2a515f62a4c086815d28f61e7c42b94370d95006e04a8a9329ea151c17184bf15f619f401786cd10a2215c3c287af05b6037c02b837d008e039c96a86ed14fd00560198015019202b45b58605002b02b4571400f80622d02006c613024a032400f88970056111c01e80150ba2171c02f802d0042164c16586190c3619ec1ac800d1d3200a400d81c10f521eac3c288310f8e4b9c26c8203001e038c2dd807f0102039409a4015805a008416586190c3600dc92c8343002900f630a8092806f00b4309812500a100b630680218c2a008406480d6804303241ac82cb0c26008492c878f0f5603e2010c6190c3619ec2e680210f321e3c0168e98804319ec30d86190042173401b861500b632ea01bc2cb05ca006444294c31b221e0c0db82a90e0a041c26c8126805b0d6416587990f3e1e5c932881710ae1ea493981030e5a0df4046837a80370df400d837a8043184c01040299092006c9ad402181920494528400f8c26003a00dc1b300510036386878f10ae1eac366837d001a0dea00ac59305960d6433d80b90602113c0db87910f1e1f243d585d706f60184014400f8192009c36280d10056049401b8ae11496080431982a51b21001e116800e80030004003807700e63c9a003c0071e5d000e001809b034e000c07b885e800f01d485740038066003c01e801501fe02d4001858b0b12042404c80c9027e046431a930f045a001c089802100f2019c8e94007802a02d400d800700ee00848c7914d2336097408b4007816a001c08b91cc803702d40168117238d000e007803d02120264064804f000607741fa80af01562c8a001c00f007a032408480ff009e000c00d80708007003c06c803d0132032408483f5005617642c5858901fe01ec00181ad246e034c10f86b50162178c330870e80f7064401e8099019204241fa851f256602da001c00f007a0264064810901fe0fd43f4802b0bb2162c2c4804f00f61ad4001893080f7023c0d6801b9362006a01ec00f009e00f431c407181de027c2144053801e03fc1c54041841a0a0c364403b8b260d64165867f29861cb422786ed122221240ff82010406214410681b301ce1e1493981312461003e00f800f014604da007c0c9001d00e6013886a802f014c095400f8082005c00780c3011203ac0158035007229f45408a8314f6164c251807a807300ac01a80eb059600e401d807100d3164c01380d1012a032c2518831283d00ee013802b006a00ec30680590a9e4fdc5274059804e4fdc5254039805600d401c8ae0801f00ac01a80ad0112005c0078ae1150200e65fe8af30a9e00ea007c02b006a013405680890d8a030c00b8039012e003c03880d5007500e609b865300d2013405680890186005c01c8af515be01648db4039809a02b4362808b015a470401c854f0a8204ac612408b87a246dc09e91a880d3005c04d80890d8a029c0548069011502a604486c5002e026c053804d019e022a053c145009a00ac3e19355001202a2045c04d004e04dc31c8657058a48641de87ff0116051a044c01d011204dc0708ae48113029c04480591606003c8db40a7805600d402680fd01c6022456d8b0315122b9425185930d0601ee03d80b2811300740618b088083038409b403b85960d649ad8777089d00e607e9123238204440874017811202640158017014e00540638101021215e402080db006e00e47d291a300764af442f911d139a048408240db814e005c04c8101021200ac01c90d0808302640158017014e031c08081090072005c04c8109002a15e4868930f00d2468c82392bd0082217c0a3911d030606cc51580fb01b5029e0158099002e04ec08480a6818f00ac04c80170276042400a80a7119a28841ac81330069005e06e80c70292042400a87ff002e4af48d180772351031e084810101124c3c29e8099002a00ac0a487ff0e8a031c07a85ef0692045c09e84590ab6094a044c099020204240444149802e005405a81090012468403391a881bb042406e4147a35a1ffc7d24145a57a20220a1c5490aa62bea0a0c031167d04fe06c821a8227044c036811a827b4a8c11c403fa546251a00dd2a3007d))) (q (ReplayFast.packedGroup 4 0x6dc243828301ce01740058114800b00d4006820114a6001c0028015001e0d640368001016a3b340068017017e199457a4007806a080400a800f06b2000405a8011000e059c0124011801a294a007c00d161100260048c8a800f009c057400580120fd2001c00915ad0006004800300020fd401a813b000e00c4090806d000a42a2003c0011181000e5018001800600045194003803e00240008043006a048400a801d0006001cacc80c50f0a011403587a901da567c9ef90732881001e01a80150242007462f8c670392225c254959f008a00b2001c0090002010c5408035024203140228011016d00060018001013600240068141006a123c09d803f000a4222000c003001200340d38007091e04ec0004003806a000c29d81a7000e0284076801304b603a2001c009000618140074003800600d4010860500fa28da010c605006a00840908009027604b48444021801200d45a98129272e04ec844401597fa1814049400d8012008c0148021003a00d401780cb0c1a2b6c00a801314920034a3e801715a6153401d402f804600a4010806d0c1a164c34180c900aa00d416589c50c8e129402280172b3e2304016c06b01d900a600480230b26008400e8035005200bc0658adb002a003414c802d0402129c00b8a48805f002401480e30b26) (q (ReplayFast.packedGroup 2 0x9fc2cf801a800b000400e80e3000a309c02982cb06b219fc30680590a9e00e407985b32985001600080c902124e8a001c0c90029000601580c9000e34d400080050005001e001800106c2001609286230c4a02f2001c00d0006007400f800d15fa014c0078035002a003400294c31b220a6400c8605110a) (ReplayFast.packedGroup 1 0x32400480010192007c00180e3021200ac01a800d003a00145798ae102362a0458188a3094619f42a780391da20b2c57f844f26b62444a61804b023e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35863 : (runProg 6 (evenMask 217) (s35863,get4 s35863 0) p35863).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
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
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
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
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h64 h76 h79 h82 h84 h93 h99 h104 h108 h116 h117 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s35863 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3754,Z6902,(R u1 Z4 1)⟩,⟨Z882,(R Z4679 u117 117),Z882,Z882⟩,⟨Z1767,Z5376,Z1767,Z1767⟩,⟨Z2738,Z6128,Z2738,Z2738⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z3999 u12 12) u76 76),Z7073,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z4807 u12 12) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),(R Z5516 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3032 57),Z6416,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4212,Z7337,(R u1 Z395 1)⟩,⟨(R Z1363 u28 28),(R (R Z4892 u12 12) u76 76),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2285 108),(R Z5639 u117 117),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3325,(R Z6704 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z657,Z4435,(R (R Z7645 u28 28) u99 99),Z657⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5230 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2479 u44 44) u64 64),Z5817,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3551,Z6812,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3817,(R Z6939 u99 99),(R u65 Z24 65)⟩,⟨(R u84 Z952 84),(R (R Z4736 u12 12) u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1834,(R (R Z5427 u93 93) u117 117),Z1834,Z1834⟩,⟨(R u120 Z2856 120),Z6212,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z288,(R (R Z4024 u12 12) u76 76),(R (R Z7132 u28 28) u104 104),Z288⟩,⟨(R u71 Z1174 71),(R (R Z4828 u12 12) u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,(R Z5552 u93 93),Z2083,Z2083⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6484,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z459,Z4284,(R (R Z7448 u28 28) u104 104),Z459⟩,⟨(R u84 Z1422 84),Z4955,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2334,(R Z5676 u117 117),Z2334,Z2334⟩,⟨Z3375,(R Z6734 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z695,(R Z4498 u117 117),(R Z7733 u28 28),Z695⟩,⟨Z1658,Z5257,Z1658,Z1658⟩,⟨(R u121 Z2535 121),Z5856,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3610,(R Z6839 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,(R Z6985 u99 99),(R u1 Z40 1)⟩,⟨Z1030,(R (R (R Z4770 u12 12) u76 76) u93 93),Z1030,Z1030⟩,⟨Z1897,Z5455,Z1897,Z1897⟩,⟨(R u57 Z2945 57),Z6284,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4056,(R Z7192 u28 28),(R u7 Z317 7)⟩,⟨(R u120 Z1224 120),(R (R Z4849 u12 12) u76 76),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2145,(R (R Z5577 u93 93) u117 117),Z2145,Z2145⟩,⟨(R u126 Z3209 126),(R (R Z6550 u28 28) u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z492 u76 76),Z4338,(R (R Z7505 u82 82) u99 99),(R Z492 u76 76)⟩,⟨(R u126 Z1541 126),(R Z5017 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2393 126),Z5724,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3428,Z6758,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z723 7),Z4584,(R (R Z7766 u28 28) u116 116),(R u7 Z723 7)⟩,⟨Z1723,(R Z5281 u117 117),Z1723,Z1723⟩,⟨(R (R (R Z2612 u82 82) u116 116) u118 118),(R Z5990 u28 28),(R (R (R Z2612 u82 82) u116 116) u118 118),(R (R (R Z2612 u82 82) u116 116) u118 118)⟩,⟨Z3647,Z6857,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3974 u12 12) u76 76),(R Z7034 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u54 Z1080 54),(R (R Z4787 u12 12) u76 76),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1955,Z5492,Z1955,Z1955⟩,⟨(R u121 Z2961 121),(R Z6356 u82 82),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4096,(R (R Z7273 u99 99) u104 104),(R u7 Z339 7)⟩,⟨(R Z1282 u93 93),(R (R Z4870 u12 12) u76 76),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2210 u44 44),Z5607,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3291 126),Z6620,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z606,(R Z4391 u93 93),(R (R Z7590 u28 28) u99 99),Z606⟩,⟨Z1574,Z5203,Z1574,Z1574⟩,⟨Z2430,Z5756,Z2430,Z2430⟩,⟨Z3488,(R Z6783 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R Z808 u79 79),Z4624,(R Z7809 u104 104),(R Z808 u79 79)⟩,⟨Z1749,(R Z5323 u117 117),Z1749,Z1749⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z6048 u82 82),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3707,Z6885,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,Z6919,(R u1 Z12 1)⟩,⟨Z917,Z4691,Z917,Z917⟩,⟨Z1788,(R Z5404 u117 117),Z1788,Z1788⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6152 u104 104),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4006 u12 12) u76 76),(R Z7080 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z4812 u12 12) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),(R Z5523 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3046 121),(R Z6430 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4240 u117 117),(R Z7402 u82 82),(R u65 Z415 65)⟩,⟨Z1373,(R (R Z4897 u12 12) u76 76),Z1373,Z1373⟩,⟨(R u108 (R Z2292 u76 76) 108),Z5646,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3333,Z6715,Z3333,Z3333⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4452,Z7654,(R (R Z677 u30 30) u46 46)⟩,⟨Z1638,Z5237,Z1638,Z1638⟩,⟨(R u108 Z2487 108),(R Z5824 u117 117),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3570,Z6817,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3824,(R (R Z6952 u82 82) u99 99),(R u65 Z28 65)⟩,⟨(R u84 Z1002 84),(R (R Z4740 u12 12) u76 76),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1844 u44 44),Z5433,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u120 Z2860 120),Z6232,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z292,(R (R Z4028 u12 12) u76 76),(R Z7150 u116 116),Z292⟩,⟨Z1196,(R (R Z4832 u12 12) u76 76),Z1196,Z1196⟩,⟨(R u57 Z2097 57),(R Z5559 u93 93),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u108 Z3116 108),(R Z6496 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z472,(R Z4300 u117 117),(R Z7459 u116 116),Z472⟩,⟨(R u84 Z1429 84),(R (R Z4975 u93 93) u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2344,Z5686,Z2344,Z2344⟩,⟨Z3384,Z6742,Z3384,Z3384⟩⟩,⟨⟨Z701,Z4515,(R (R Z7739 u28 28) u116 116),Z701⟩,⟨(R u1 Z1672 1),Z5261,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),Z5868,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3615,(R (R Z6843 u28 28) u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R (R Z6996 u28 28) u104 104),(R u1 Z44 1)⟩,⟨Z1044,(R (R Z4774 u12 12) u76 76),Z1044,Z1044⟩,⟨Z1919,Z5463,Z1919,Z1919⟩,⟨(R u121 Z2949 121),Z6300,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4067 u93 93),(R Z7217 u28 28),(R u71 Z322 71)⟩,⟨Z1235,(R (R Z4854 u12 12) u76 76),Z1235,Z1235⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5586 u93 93),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6564 u28 28) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4356 u117 117),(R (R (R Z7529 u28 28) u82 82) u116 116),(R Z514 u12 12)⟩,⟨(R u126 Z1546 126),Z5029,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2402,Z5730,Z2402,Z2402⟩,⟨Z3445,Z6764,Z3445,Z3445⟩⟩,⟨⟨Z774,Z4595,(R Z7771 u104 104),Z774⟩,⟨Z1730,Z5290,Z1730,Z1730⟩,⟨Z2623,(R Z6002 u99 99),Z2623,Z2623⟩,⟨Z3656,(R Z6863 u99 99),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3983 u12 12) u76 76),(R Z7048 u104 104),Z141⟩,⟨(R u54 Z1089 54),(R (R Z4791 u12 12) u76 76),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5499 u117 117),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6368 u82 82),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4105 u117 117),(R (R Z7285 u104 104) u116 116),(R u7 Z343 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z4877 u12 12) u76 76),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2222 108),Z5616,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z6636 u99 99) u104 104),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z618,(R Z4402 u93 93),(R (R Z7595 u28 28) u116 116),Z618⟩,⟨Z1588,Z5210,Z1588,Z1588⟩,⟨Z2439,Z5777,Z2439,Z2439⟩,⟨Z3501,Z6790,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z817 1),(R Z4636 u117 117),(R (R Z7821 u99 99) u116 116),(R u1 Z817 1)⟩,⟨Z1753,Z5341,Z1753,Z1753⟩,⟨Z2668,(R Z6064 u28 28),Z2668,Z2668⟩,⟨Z3713,Z6889,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3764,Z6923,(R u1 Z16 1)⟩,⟨(R Z940 u20 20),(R Z4715 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1819,(R Z5419 u93 93),Z1819,Z1819⟩,⟨(R (R u54 Z2795 54) u56 56),Z6176,(R (R u54 Z2795 54) u56 56),(R (R u54 Z2795 54) u56 56)⟩⟩,⟨⟨Z267,(R (R Z4012 u12 12) u76 76),(R (R Z7093 u82 82) u116 116),Z267⟩,⟨(R u71 Z1158 71),(R (R (R Z4818 u12 12) u76 76) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2035,(R Z5534 u93 93),Z2035,Z2035⟩,⟨(R u121 Z3056 121),Z6448,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4254,Z7414,(R u65 Z424 65)⟩,⟨Z1386,Z4925,Z1386,Z1386⟩,⟨Z2310,Z5658,Z2310,Z2310⟩,⟨Z3351,Z6722,Z3351,Z3351⟩⟩,⟨⟨Z681,Z4464,(R (R Z7668 u99 99) u104 104),Z681⟩,⟨Z1644,Z5242,Z1644,Z1644⟩,⟨Z2507,(R Z5834 u117 117),Z2507,Z2507⟩,⟨Z3577,Z6821,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,Z6971,(R u65 Z32 65)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u116 116),(R (R Z4744 u12 12) u76 76),(R (R u84 (R Z1018 u82 82) 84) u116 116),(R (R u84 (R Z1018 u82 82) 84) u116 116)⟩,⟨Z1876,Z5437,Z1876,Z1876⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),Z6248,(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨Z296,(R (R (R Z4034 u12 12) u76 76) u117 117),(R Z7161 u116 116),Z296⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z4837 u12 12) u76 76),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u121 Z2117 121),(R Z5565 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3195 126),(R Z6516 u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z484,(R Z4314 u93 93),(R (R Z7469 u99 99) u104 104),Z484⟩,⟨(R Z1443 u76 76),(R Z4987 u117 117),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u126 Z2377 126),Z5711,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3390,Z6747,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z707 7),(R Z4540 u117 117),(R (R Z7746 u28 28) u116 116),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),Z5266,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u54 Z2567 54),Z5964,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3620,Z6848,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R Z7007 u116 116),(R u65 Z65 65)⟩,⟨(R Z1070 u93 93),(R (R Z4778 u12 12) u76 76),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1923 u117 117),Z5471,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2953 121),(R Z6324 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4083,(R (R Z7250 u28 28) u99 99),(R u71 Z329 71)⟩,⟨(R u57 Z1250 57),(R (R Z4860 u12 12) u76 76),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2175 108),Z5592,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3254,Z6580,Z3254,Z3254⟩⟩,⟨⟨Z519,Z4368,(R (R Z7549 u82 82) u99 99),Z519⟩,⟨Z1555,Z5034,Z1555,Z1555⟩,⟨Z2409,Z5738,Z2409,Z2409⟩,⟨Z3452,Z6770,Z3452,Z3452⟩⟩,⟨⟨(R Z783 u12 12),Z4602,(R Z7779 u99 99),(R Z783 u12 12)⟩,⟨Z1736,(R Z5299 u117 117),Z1736,Z1736⟩,⟨Z2632,Z6020,Z2632,Z2632⟩,⟨Z3665,(R Z6868 u99 99),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z3987 u12 12) u76 76),Z7056,(R (R Z165 u12 12) u20 20)⟩,⟨(R (R Z1124 u82 82) u118 118),(R (R (R Z4795 u12 12) u76 76) u117 117),(R (R Z1124 u82 82) u118 118),(R (R Z1124 u82 82) u118 118)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5508,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z3018,(R (R Z6384 u82 82) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z363 71),Z4116,(R Z7297 u28 28),(R u71 Z363 71)⟩,⟨Z1337,(R (R Z4882 u12 12) u76 76),Z1337,Z1337⟩,⟨(R u108 Z2270 108),Z5626,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6652 u99 99),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z632,(R Z4415 u93 93),(R Z7615 u99 99),Z632⟩,⟨(R (R Z1603 u79 79) u93 93),Z5216,(R (R Z1603 u79 79) u93 93),(R (R Z1603 u79 79) u93 93)⟩,⟨(R Z2450 u79 79),Z5791,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3517,(R Z6800 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z827 1),Z4648,(R Z7831 u99 99),(R u1 Z827 1)⟩,⟨Z1757,Z5354,Z1757,Z1757⟩,⟨(R (R Z2688 u20 20) u56 56),(R Z6084 u104 104),(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩,⟨Z3722,Z6893,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,Z6931,(R u65 Z20 65)⟩,⟨(R u84 Z945 84),(R Z4720 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1825,(R Z5423 u93 93),Z1825,Z1825⟩,⟨Z2842,Z6192,Z2842,Z2842⟩⟩,⟨⟨Z271,(R (R Z4019 u12 12) u76 76),Z7107,Z271⟩,⟨(R u71 Z1167 71),(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2053 u56 56),(R Z5543 u93 93),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3060 121),Z6464,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4266,(R Z7444 u28 28),(R u65 Z431 65)⟩,⟨Z1390,Z4931,Z1390,Z1390⟩,⟨(R (R Z2320 u46 46) u61 61),Z5672,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3357,(R Z6729 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z689,Z4472,(R Z7696 u28 28),Z689⟩,⟨Z1652,Z5249,Z1652,Z1652⟩,⟨(R u57 Z2518 57),Z5841,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3593,Z6826,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,Z6979,(R u1 Z36 1)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R Z4749 u12 12) u76 76),(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R u84 (R Z1022 u82 82) 84) u116 116)⟩,⟨Z1888,Z5444,Z1888,Z1888⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),Z6264,(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4044 u12 12) u76 76),(R Z7178 u28 28),(R u7 Z308 7)⟩,⟨(R u120 Z1217 120),(R (R Z4843 u12 12) u76 76),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2125 121),(R Z5572 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3202 126),(R (R Z6542 u28 28) u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z488 u76 76),Z4320,(R Z7480 u104 104),(R Z488 u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5008 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),Z5717,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3422,(R Z6754 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z716 7),Z4555,(R (R Z7753 u28 28) u99 99),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),Z5275,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2576,Z5978,Z2576,Z2576⟩,⟨Z3641,Z6853,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3895 u12 12) u76 76),(R (R Z7020 u99 99) u116 116),Z88⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z4783 u12 12) u76 76),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1931,Z5480,Z1931,Z1931⟩,⟨(R u121 Z2957 121),(R Z6342 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4089,(R Z7256 u28 28),(R u7 Z335 7)⟩,⟨(R u121 Z1270 121),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2202,Z5600,Z2202,Z2202⟩,⟨Z3258,Z6600,Z3258,Z3258⟩⟩,⟨⟨(R Z543 u76 76),(R Z4376 u93 93),(R Z7568 u28 28),(R Z543 u76 76)⟩,⟨Z1560,(R Z5053 u117 117),Z1560,Z1560⟩,⟨Z2423,(R Z5743 u117 117),Z2423,Z2423⟩,⟨Z3469,(R Z6774 u104 104),Z3469,Z3469⟩⟩,⟨⟨Z804,Z4618,(R Z7794 u116 116),Z804⟩,⟨Z1741,(R Z5308 u117 117),Z1741,Z1741⟩,⟨Z2652,Z6030,Z2652,Z2652⟩,⟨Z3689,(R (R Z6876 u104 104) u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z3994 u12 12) u76 76) u93 93),Z7062,(R Z189 u76 76)⟩,⟨(R (R Z1128 u82 82) u118 118),(R (R Z4800 u12 12) u76 76),(R (R Z1128 u82 82) u118 118),(R (R Z1128 u82 82) u118 118)⟩,⟨(R u7 Z1986 7),(R Z5512 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3022 57),Z6404,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z386 u104 104),Z4196,(R Z7308 u82 82),(R Z386 u104 104)⟩,⟨Z1341,(R (R Z4887 u12 12) u76 76),Z1341,Z1341⟩,⟨(R u108 Z2276 108),Z5631,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3319,(R Z6680 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4420 u93 93),(R Z7636 u99 99),(R (R Z651 u79 79) u93 93)⟩,⟨Z1614,(R Z5222 u93 93),Z1614,Z1614⟩,⟨Z2454,Z5802,Z2454,Z2454⟩,⟨Z3545,(R Z6808 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z854 65),Z4668,(R (R Z7846 u104 104) u116 116),(R u65 Z854 65)⟩,⟨Z1761,Z5365,Z1761,Z1761⟩,⟨(R u54 Z2722 54),Z6104,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z3739,Z6898,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,Z6905,(R u1 Z5 1)⟩,⟨Z884,Z4686,Z884,Z884⟩,⟨Z1768,Z5385,Z1768,Z1768⟩,⟨(R Z2745 u61 61),(R Z6132 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4000 u12 12) u76 76),(R Z7075 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z4808 u12 12) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1995 7),(R (R Z5517 u93 93) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),Z6420,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4221,Z7367,(R u1 Z396 1)⟩,⟨(R Z1364 u28 28),(R (R Z4893 u12 12) u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2289 108),Z5641,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3326,Z6708,Z3326,Z3326⟩⟩,⟨⟨Z663,Z4439,(R (R Z7650 u28 28) u116 116),Z663⟩,⟨Z1633,(R (R Z5231 u93 93) u117 117),Z1633,Z1633⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z5819 u117 117),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3563,(R Z6813 u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3818,Z6940,(R u65 Z25 65)⟩,⟨Z958,(R (R (R Z4737 u12 12) u76 76) u93 93),Z958,Z958⟩,⟨Z1837,(R Z5429 u93 93),Z1837,Z1837⟩,⟨(R u120 Z2857 120),(R Z6216 u104 104),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z289,(R (R Z4025 u12 12) u76 76),(R Z7134 u28 28),Z289⟩,⟨(R u71 Z1175 71),(R (R Z4829 u12 12) u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),(R Z5553 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6486 u116 116),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z460,Z4289,(R (R Z7451 u28 28) u116 116),Z460⟩,⟨Z1424,Z4961,Z1424,Z1424⟩,⟨Z2336,Z5679,Z2336,Z2336⟩,⟨Z3378,Z6735,Z3378,Z3378⟩⟩,⟨⟨Z696,Z4506,(R (R Z7734 u28 28) u99 99),Z696⟩,⟨Z1659,Z5258,Z1659,Z1659⟩,⟨(R u121 Z2541 121),(R Z5858 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3611,(R Z6840 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,(R Z6990 u116 116),(R u1 Z41 1)⟩,⟨Z1032,(R (R Z4771 u12 12) u76 76),Z1032,Z1032⟩,⟨Z1898,Z5456,Z1898,Z1898⟩,⟨(R u57 Z2946 57),(R Z6288 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4059,(R Z7195 u99 99),(R u71 Z318 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R Z4850 u12 12) u76 76),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5580 u93 93),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R (R Z6552 u28 28) u104 104),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z493,Z4350,(R (R Z7510 u82 82) u116 116),Z493⟩,⟨(R u126 Z1542 126),Z5021,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2394 126),Z5725,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3430,(R Z6759 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z725 7),Z4587,(R Z7767 u28 28),(R u7 Z725 7)⟩,⟨Z1724,Z5283,Z1724,Z1724⟩,⟨Z2613,(R Z5992 u28 28),Z2613,Z2613⟩,⟨Z3649,(R Z6858 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3975 u12 12) u76 76),Z7037,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,(R (R Z4788 u12 12) u76 76),Z1082,Z1082⟩,⟨Z1957,Z5493,Z1957,Z1957⟩,⟨(R u121 Z2962 121),(R Z6360 u82 82),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4099,(R Z7275 u99 99),(R u7 Z340 7)⟩,⟨Z1288,(R (R (R Z4872 u12 12) u76 76) u117 117),Z1288,Z1288⟩,⟨(R Z2212 u44 44),Z5608,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6628,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z609,(R Z4392 u93 93),(R Z7591 u28 28),Z609⟩,⟨Z1577,(R Z5204 u117 117),Z1577,Z1577⟩,⟨Z2432,Z5762,Z2432,Z2432⟩,⟨Z3489,(R Z6786 u99 99),Z3489,Z3489⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z4627,(R (R Z7810 u104 104) u116 116),(R (R Z809 u76 76) u79 79)⟩,⟨Z1750,(R Z5328 u93 93),Z1750,Z1750⟩,⟨(R (R Z2663 u99 99) u116 116),Z6052,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3708,Z6886,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3760,Z6920,(R u1 Z13 1)⟩,⟨Z932,(R Z4696 u117 117),Z932,Z932⟩,⟨Z1790,Z5407,Z1790,Z1790⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6162 u116 116),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4008 u12 12) u76 76),(R Z7083 u82 82),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z4813 u12 12) u76 76) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),(R Z5524 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3047 121),(R Z6432 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4247,(R (R Z7404 u82 82) u99 99),(R u65 Z418 65)⟩,⟨Z1375,(R (R (R Z4899 u12 12) u76 76) u117 117),Z1375,Z1375⟩,⟨(R u108 (R Z2293 u76 76) 108),(R Z5648 u117 117),(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z3337,Z6716,Z3337,Z3337⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4455 u117 117),(R Z7658 u116 116),(R (R Z678 u30 30) u46 46)⟩,⟨Z1639,Z5238,Z1639,Z1639⟩,⟨(R u108 Z2493 108),(R Z5828 u117 117),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3572,Z6818,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3825,(R (R Z6957 u82 82) u116 116),(R u65 Z29 65)⟩,⟨(R u84 Z1004 84),(R (R Z4741 u12 12) u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u108 Z1859 108),Z5434,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2868,Z6236,Z2868,Z2868⟩⟩,⟨⟨Z293,(R (R Z4030 u12 12) u76 76),(R Z7152 u99 99),Z293⟩,⟨(R Z1203 u20 20),(R (R Z4833 u12 12) u76 76),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2099 57),(R Z5560 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3119 u116 116),Z6500,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z473,Z4307,(R Z7461 u99 99),Z473⟩,⟨(R u84 Z1431 84),(R Z4977 u93 93),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2345,Z5692,Z2345,Z2345⟩,⟨Z3385,(R Z6743 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z702,Z4518,(R Z7740 u28 28),Z702⟩,⟨(R u1 Z1674 1),Z5262,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2556 u117 117),(R Z5871 u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3616,(R Z6845 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R (R Z6999 u28 28) u116 116),(R u1 Z45 1)⟩,⟨Z1046,(R (R Z4775 u12 12) u76 76),Z1046,Z1046⟩,⟨(R Z1920 u117 117),Z5467,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2950 121),Z6304,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4071,Z7224,(R u71 Z325 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2164 108),Z5587,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6566 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),Z4364,(R (R Z7537 u82 82) u116 116),(R Z515 u12 12)⟩,⟨(R Z1547 u93 93),Z5030,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2403,Z5731,Z2403,Z2403⟩,⟨Z3446,Z6766,Z3446,Z3446⟩⟩,⟨⟨Z778,Z4596,Z7773,Z778⟩,⟨Z1732,Z5293,Z1732,Z1732⟩,⟨Z2625,(R Z6004 u99 99),Z2625,Z2625⟩,⟨Z3658,(R (R Z6864 u99 99) u104 104),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z3984 u12 12) u76 76),(R Z7051 u116 116),(R (R Z162 u12 12) u20 20)⟩,⟨(R u54 Z1095 54),(R (R Z4792 u12 12) u76 76),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5502,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6374 u82 82) u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4107 u117 117),(R Z7290 u116 116),(R u7 Z344 7)⟩,⟨Z1317,(R (R Z4878 u12 12) u76 76),Z1317,Z1317⟩,⟨(R u108 Z2225 108),Z5617,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u126 Z3302 126),(R Z6644 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z620,(R Z4404 u93 93),(R Z7596 u28 28),Z620⟩,⟨Z1597,Z5211,Z1597,Z1597⟩,⟨Z2441,(R Z5784 u117 117),Z2441,Z2441⟩,⟨Z3503,(R Z6791 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z821 1),Z4644,(R (R Z7824 u99 99) u104 104),(R u1 Z821 1)⟩,⟨Z1754,Z5344,Z1754,Z1754⟩,⟨Z2669,Z6068,Z2669,Z2669⟩,⟨Z3715,Z6890,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3789,(R Z6925 u99 99),(R u1 Z17 1)⟩,⟨(R Z941 u20 20),(R Z4716 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1821,(R Z5420 u93 93),Z1821,Z1821⟩,⟨Z2825,(R Z6180 u82 82),Z2825,Z2825⟩⟩,⟨⟨Z268,(R (R Z4014 u12 12) u76 76),(R Z7097 u28 28),Z268⟩,⟨(R u71 Z1161 71),(R (R (R Z4819 u12 12) u76 76) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2041,(R Z5537 u93 93),Z2041,Z2041⟩,⟨(R u121 Z3057 121),Z6452,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4258 u93 93),(R Z7416 u99 99),(R u65 Z427 65)⟩,⟨Z1387,Z4926,Z1387,Z1387⟩,⟨(R (R Z2316 u46 46) u61 61),Z5661,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3352,(R Z6724 u99 99),Z3352,Z3352⟩⟩,⟨⟨Z683,Z4467,(R (R Z7671 u99 99) u116 116),Z683⟩,⟨Z1646,(R Z5243 u117 117),Z1646,Z1646⟩,⟨(R u57 Z2509 57),Z5837,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3579,(R Z6822 u99 99),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,Z6973,(R u65 Z33 65)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R Z4745 u12 12) u76 76),(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R u84 (R Z1019 u82 82) 84) u116 116)⟩,⟨Z1879,Z5438,Z1879,Z1879⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6252,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨Z297,(R (R (R Z4035 u12 12) u76 76) u117 117),(R (R Z7165 u104 104) u116 116),Z297⟩,⟨(R u120 Z1212 120),(R (R Z4838 u12 12) u76 76),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2119 121),(R Z5566 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3198 126),Z6524,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z485,(R Z4315 u93 93),(R Z7471 u99 99),Z485⟩,⟨Z1458,Z4989,Z1458,Z1458⟩,⟨(R u126 Z2380 126),Z5712,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3412,Z6748,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z710 7),Z4547,(R (R (R Z7749 u28 28) u99 99) u104 104),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),Z5267,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2570,Z5968,Z2570,Z2570⟩,⟨Z3632,(R Z6849 u99 99),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R Z7016 u99 99),(R u65 Z66 65)⟩,⟨(R Z1072 u117 117),(R (R Z4779 u12 12) u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1924,Z5472,Z1924,Z1924⟩,⟨(R u121 Z2954 121),Z6328,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4084,(R (R Z7252 u28 28) u104 104),(R u71 Z332 71)⟩,⟨(R u57 Z1253 57),(R (R Z4861 u12 12) u76 76),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 Z2177 108),(R Z5594 u117 117),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3255,(R Z6584 u104 104),Z3255,Z3255⟩⟩,⟨⟨Z535,(R Z4371 u93 93),(R (R (R Z7550 u82 82) u99 99) u116 116),Z535⟩,⟨Z1557,(R Z5038 u117 117),Z1557,Z1557⟩,⟨Z2413,(R Z5739 u117 117),Z2413,Z2413⟩,⟨Z3455,Z6771,Z3455,Z3455⟩⟩,⟨⟨Z798,(R Z4607 u117 117),(R (R Z7780 u99 99) u116 116),Z798⟩,⟨Z1738,Z5301,Z1738,Z1738⟩,⟨Z2634,(R Z6022 u116 116),Z2634,Z2634⟩,⟨Z3666,Z6871,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z3988 u12 12) u76 76),(R Z7058 u28 28),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R Z1125 u82 82) u118 118),(R (R Z4797 u12 12) u76 76),(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨Z1977,(R Z5509 u93 93),Z1977,Z1977⟩,⟨(R u57 Z3019 57),(R Z6392 u82 82),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4119,Z7298,(R u71 Z365 71)⟩,⟨(R Z1338 u82 82),(R (R Z4883 u12 12) u76 76),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u108 Z2271 108),Z5627,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u126 Z3306 126),(R Z6656 u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z4416 u93 93),(R (R Z7616 u99 99) u116 116),(R (R Z646 u79 79) u93 93)⟩,⟨(R Z1604 u79 79),Z5217,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R Z2451 u79 79),(R Z5792 u117 117),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3519,(R Z6803 u82 82),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z849 65),Z4651,(R Z7834 u104 104),(R u65 Z849 65)⟩,⟨Z1758,Z5357,Z1758,Z1758⟩,⟨(R (R Z2689 u20 20) u56 56),Z6092,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3733,(R Z6894 u99 99),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3803,Z6934,(R u65 Z21 65)⟩,⟨(R u84 Z947 84),Z4732,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1828,(R Z5424 u93 93),Z1828,Z1828⟩,⟨Z2843,(R Z6196 u28 28),Z2843,Z2843⟩⟩,⟨⟨Z272,(R (R Z4020 u12 12) u76 76),Z7119,Z272⟩,⟨(R u71 Z1169 71),(R (R (R Z4824 u12 12) u76 76) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2054 u56 56),(R (R Z5547 u93 93) u117 117),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3069,(R Z6468 u99 99),Z3069,Z3069⟩⟩,⟨⟨Z436,Z4271,(R Z7445 u28 28),Z436⟩,⟨Z1391,(R Z4933 u117 117),Z1391,Z1391⟩,⟨(R Z2321 u61 61),Z5673,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3359,Z6731,Z3359,Z3359⟩⟩,⟨⟨Z690,Z4478,(R Z7707 u104 104),Z690⟩,⟨Z1654,Z5250,Z1654,Z1654⟩,⟨(R u57 Z2521 57),Z5842,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3594,(R Z6827 u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R Z6980 u116 116),(R u1 Z37 1)⟩,⟨Z1023,(R (R Z4750 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1893,(R Z5450 u117 117),Z1893,Z1893⟩,⟨(R u57 Z2939 57),(R Z6268 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4046 u12 12) u76 76),Z7179,(R u7 Z314 7)⟩,⟨(R u84 Z1219 84),(R (R (R Z4845 u12 12) u76 76) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2126 121),(R (R Z5573 u93 93) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3203 126),(R (R Z6544 u28 28) u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z489 u76 76),Z4322,(R (R Z7481 u104 104) u116 116),(R Z489 u76 76)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5010,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2388 126),Z5719,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3424,Z6755,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z719 7),Z4567,(R (R Z7757 u28 28) u116 116),(R u7 Z719 7)⟩,⟨(R Z1706 u99 99),Z5276,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u54 Z2579 54),Z5980,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3642,(R Z6854 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3915,Z7024,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R (R Z4784 u12 12) u76 76),Z1076,Z1076⟩,⟨(R u54 Z1936 54),Z5486,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u121 Z2958 121),(R Z6344 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4090,Z7262,(R u7 Z336 7)⟩,⟨(R u121 Z1271 121),(R (R Z4867 u12 12) u76 76),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2204,Z5602,Z2204,Z2204⟩,⟨Z3259,(R Z6602 u99 99),Z3259,Z3259⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z4379 u93 93),(R Z7578 u28 28),(R (R Z544 u76 76) u79 79)⟩,⟨Z1564,Z5196,Z1564,Z1564⟩,⟨Z2426,Z5746,Z2426,Z2426⟩,⟨Z3470,Z6776,Z3470,Z3470⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z4619,(R (R Z7798 u99 99) u104 104),(R (R Z805 u76 76) u79 79)⟩,⟨Z1743,(R Z5309 u117 117),Z1743,Z1743⟩,⟨Z2657,Z6032,Z2657,Z2657⟩,⟨Z3690,(R Z6881 u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z3995 u12 12) u76 76) u93 93),Z7069,Z194⟩,⟨Z1129,(R (R Z4803 u12 12) u76 76),Z1129,Z1129⟩,⟨(R u7 Z1987 7),(R Z5513 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3029 57),Z6408,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z387,(R Z4200 u93 93),(R Z7322 u28 28),Z387⟩,⟨Z1355,(R (R Z4888 u12 12) u76 76),Z1355,Z1355⟩,⟨(R u108 Z2279 108),Z5636,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3320,(R (R Z6682 u104 104) u116 116),Z3320,Z3320⟩⟩,⟨⟨Z652,Z4422,Z7637,Z652⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5224 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2463,Z5806,Z2463,Z2463⟩,⟨Z3546,Z6809,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z856 65),Z4671,(R Z7852 u116 116),(R u65 Z856 65)⟩,⟨Z1762,Z5367,Z1762,Z1762⟩,⟨(R u54 Z2723 54),Z6112,(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z3741,(R Z6899 u116 116),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3757,(R Z6910 u99 99),(R u1 Z6 1)⟩,⟨(R Z885 u20 20),Z4687,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1773,Z5391,Z1773,Z1773⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6136,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4002 u12 12) u76 76),Z7076,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z4809 u12 12) u76 76) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),(R Z5519 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3034 57),(R Z6424 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4224,(R (R Z7378 u99 99) u104 104),(R u1 Z398 1)⟩,⟨Z1367,(R (R (R Z4894 u12 12) u76 76) u117 117),Z1367,Z1367⟩,⟨(R u108 (R Z2290 u76 76) 108),Z5642,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3327,Z6713,Z3327,Z3327⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4443,(R Z7651 u28 28),(R (R Z675 u30 30) u46 46)⟩,⟨Z1635,(R Z5234 u93 93),Z1635,Z1635⟩,⟨(R u108 Z2481 108),Z5821,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3564,Z6815,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3821,Z6943,(R u65 Z26 65)⟩,⟨Z969,(R (R Z4738 u12 12) u76 76),Z969,Z969⟩,⟨(R Z1839 u44 44),Z5431,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u120 Z2858 120),Z6224,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z290,(R (R Z4026 u12 12) u76 76),(R (R Z7135 u28 28) u116 116),Z290⟩,⟨Z1182,(R (R Z4830 u12 12) u76 76),Z1182,Z1182⟩,⟨(R u57 Z2089 57),(R (R Z5555 u93 93) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6488 u116 116),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),Z4291,Z7453,(R Z461 u12 12)⟩,⟨(R u84 Z1425 84),(R Z4962 u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2339,Z5680,Z2339,Z2339⟩,⟨Z3380,Z6736,Z3380,Z3380⟩⟩,⟨⟨Z699,Z4508,(R (R Z7736 u28 28) u104 104),Z699⟩,⟨(R u1 Z1663 1),Z5259,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),(R Z5859 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,(R (R Z6841 u28 28) u99 99),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R Z6992 u28 28),(R u1 Z42 1)⟩,⟨Z1038,(R (R Z4772 u12 12) u76 76),Z1038,Z1038⟩,⟨Z1899,Z5459,Z1899,Z1899⟩,⟨(R u57 Z2947 57),Z6292,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4060,(R Z7200 u116 116),(R u71 Z319 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R Z4852 u12 12) u76 76),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5582 u93 93) u117 117),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3211,(R Z6560 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z509,Z4352,(R (R Z7515 u82 82) u99 99),Z509⟩,⟨(R u126 Z1544 126),Z5024,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2396,Z5726,Z2396,Z2396⟩,⟨Z3441,Z6761,Z3441,Z3441⟩⟩,⟨⟨Z758,Z4590,(R (R Z7768 u28 28) u116 116),Z758⟩,⟨Z1726,Z5286,Z1726,Z1726⟩,⟨Z2619,Z5996,Z2619,Z2619⟩,⟨Z3651,Z6860,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3976 u12 12) u76 76),Z7038,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u54 Z1083 54),(R (R Z4789 u12 12) u76 76),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1959,(R Z5495 u117 117),Z1959,Z1959⟩,⟨(R u121 Z2963 121),(R (R Z6362 u28 28) u82 82),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4100,(R (R Z7276 u99 99) u116 116),(R u7 Z341 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z4875 u12 12) u76 76),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2216 108),Z5609,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u126 Z3293 126),(R Z6632 u99 99),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z612,(R Z4396 u93 93),(R (R Z7592 u28 28) u104 104),Z612⟩,⟨Z1578,(R Z5208 u93 93),Z1578,Z1578⟩,⟨Z2433,Z5774,Z2433,Z2433⟩,⟨Z3498,Z6787,Z3498,Z3498⟩⟩,⟨⟨Z811,Z4630,(R (R Z7818 u99 99) u104 104),Z811⟩,⟨Z1751,(R Z5332 u93 93),Z1751,Z1751⟩,⟨(R (R Z2664 u99 99) u116 116),Z6056,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3710,(R Z6887 u82 82),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3762,Z6921,(R u1 Z14 1)⟩,⟨Z935,Z4704,Z935,Z935⟩,⟨Z1791,(R Z5414 u117 117),Z1791,Z1791⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6164 u116 116),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z247,(R (R Z4010 u12 12) u76 76),(R (R Z7088 u82 82) u99 99),Z247⟩,⟨(R u7 Z1148 7),(R (R (R Z4814 u12 12) u76 76) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),(R (R Z5528 u93 93) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3048 121),Z6440,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4248,(R (R Z7409 u82 82) u116 116),(R u65 Z421 65)⟩,⟨Z1379,(R (R (R Z4900 u12 12) u76 76) u117 117),Z1379,Z1379⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z5649 u117 117),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3339,Z6718,Z3339,Z3339⟩⟩,⟨⟨Z679,(R Z4456 u117 117),Z7659,Z679⟩,⟨Z1640,Z5239,Z1640,Z1640⟩,⟨(R u108 Z2499 108),Z5831,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3574,(R Z6819 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,Z6959,(R u65 Z30 65)⟩,⟨(R u84 Z1013 84),(R (R Z4742 u12 12) u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z5435,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R Z2877 u117 117),(R Z6240 u82 82),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z294,(R (R Z4031 u12 12) u76 76),(R (R Z7153 u99 99) u104 104),Z294⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R (R Z4834 u12 12) u76 76) u117 117),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2112 121),(R Z5561 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6508 u99 99),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z476,Z4310,(R Z7466 u116 116),Z476⟩,⟨(R u84 Z1435 84),Z4983,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2346,(R Z5694 u117 117),Z2346,Z2346⟩,⟨Z3386,Z6745,Z3386,Z3386⟩⟩,⟨⟨Z703,Z4523,(R (R Z7741 u28 28) u99 99),Z703⟩,⟨(R u1 Z1675 1),Z5263,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2560,Z5956,Z2560,Z2560⟩,⟨Z3618,(R (R Z6846 u28 28) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3880,(R Z7000 u28 28),(R u65 Z62 65)⟩,⟨Z1047,(R (R Z4776 u12 12) u76 76),Z1047,Z1047⟩,⟨(R Z1921 u117 117),Z5468,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2951 121),(R Z6312 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4072,Z7227,(R u71 Z326 71)⟩,⟨(R u57 Z1242 57),(R (R Z4857 u12 12) u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2171,Z5588,Z2171,Z2171⟩,⟨(R (R Z3234 u61 61) u64 64),Z6572,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),Z4366,(R (R Z7541 u82 82) u104 104),(R Z517 u12 12)⟩,⟨Z1553,Z5031,Z1553,Z1553⟩,⟨Z2404,Z5732,Z2404,Z2404⟩,⟨Z3447,Z6767,Z3447,Z3447⟩⟩,⟨⟨(R Z779 u12 12),Z4598,(R Z7774 u116 116),(R Z779 u12 12)⟩,⟨Z1734,(R Z5294 u117 117),Z1734,Z1734⟩,⟨Z2626,Z6008,Z2626,Z2626⟩,⟨Z3661,(R Z6866 u99 99),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z3985 u12 12) u76 76),(R Z7054 u82 82),(R Z163 u12 12)⟩,⟨Z1105,(R (R Z4793 u12 12) u76 76),Z1105,Z1105⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5504 u117 117),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6376 u82 82) u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4108 u117 117),Z7294,(R u71 Z361 71)⟩,⟨Z1326,(R (R (R Z4879 u12 12) u76 76) u117 117),Z1326,Z1326⟩,⟨(R Z2241 u99 99),Z5619,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u126 Z3303 126),(R (R Z6646 u99 99) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z621,(R (R Z4407 u93 93) u117 117),(R Z7605 u99 99),Z621⟩,⟨(R (R Z1600 u79 79) u93 93),Z5212,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2444,(R Z5785 u117 117),Z2444,Z2444⟩,⟨Z3505,(R Z6793 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z823 1),Z4646,(R (R (R Z7825 u99 99) u104 104) u116 116),(R u1 Z823 1)⟩,⟨Z1755,Z5346,Z1755,Z1755⟩,⟨Z2674,(R Z6076 u99 99),Z2674,Z2674⟩,⟨Z3716,(R Z6891 u28 28),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3795,Z6926,(R u1 Z18 1)⟩,⟨(R Z942 u20 20),(R Z4718 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1822,(R Z5421 u93 93),Z1822,Z1822⟩,⟨Z2836,Z6184,Z2836,Z2836⟩⟩,⟨⟨Z269,(R (R Z4016 u12 12) u76 76),(R Z7102 u104 104),Z269⟩,⟨(R u71 Z1163 71),(R (R (R Z4820 u12 12) u76 76) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2048,(R (R Z5538 u93 93) u117 117),Z2048,Z2048⟩,⟨(R u121 Z3058 121),(R Z6456 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4259 u93 93),(R Z7421 u116 116),(R u65 Z428 65)⟩,⟨Z1388,Z4928,Z1388,Z1388⟩,⟨(R (R Z2318 u46 46) u61 61),Z5662,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3353,Z6725,Z3353,Z3353⟩⟩,⟨⟨Z686,Z4468,(R (R Z7690 u28 28) u99 99),Z686⟩,⟨Z1649,Z5246,Z1649,Z1649⟩,⟨(R u57 Z2512 57),Z5838,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3589,Z6823,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3840,(R Z6975 u99 99),(R u65 Z34 65)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R Z4746 u12 12) u76 76),(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨Z1883,(R Z5439 u117 117),Z1883,Z1883⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R Z6256 u28 28),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4036 u12 12) u76 76) u117 117),(R Z7170 u116 116),(R u7 Z304 7)⟩,⟨(R u84 Z1213 84),(R (R Z4839 u12 12) u76 76),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2121 121),(R (R Z5568 u93 93) u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3199 126),(R Z6534 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z486,(R Z4316 u93 93),(R (R Z7472 u99 99) u116 116),Z486⟩,⟨Z1461,Z4993,Z1461,Z1461⟩,⟨(R u126 Z2382 126),(R Z5713 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3413,Z6751,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z713 7),Z4548,(R (R Z7751 u28 28) u99 99),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),Z5271,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u54 Z2572 54),Z5972,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3633,Z6850,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R (R Z7017 u99 99) u104 104),(R u65 Z68 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z4780 u12 12) u76 76) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1925,Z5473,Z1925,Z1925⟩,⟨(R u121 Z2955 121),(R Z6332 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4086,(R Z7254 u28 28),(R (R u71 Z333 71) u79 79)⟩,⟨(R u57 Z1254 57),(R (R Z4862 u12 12) u76 76),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2187,Z5597,Z2187,Z2187⟩,⟨Z3256,Z6592,Z3256,Z3256⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4372 u93 93),(R (R Z7564 u82 82) u116 116),(R (R Z540 u76 76) u79 79)⟩,⟨Z1558,(R Z5043 u117 117),Z1558,Z1558⟩,⟨Z2418,Z5741,Z2418,Z2418⟩,⟨Z3456,(R Z6772 u99 99),Z3456,Z3456⟩⟩,⟨⟨Z799,Z4614,(R Z7788 u104 104),Z799⟩,⟨Z1739,Z5302,Z1739,Z1739⟩,⟨Z2635,(R Z6024 u116 116),Z2635,Z2635⟩,⟨Z3668,(R Z6872 u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z3990 u12 12) u76 76),Z7059,(R u84 Z183 84)⟩,⟨(R Z1126 u118 118),(R (R Z4798 u12 12) u76 76),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1981 7),(R Z5510 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3020 57),(R (R Z6394 u82 82) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4120,(R Z7300 u99 99),(R u71 Z366 71)⟩,⟨(R Z1339 u82 82),(R (R Z4884 u12 12) u76 76),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u108 Z2273 108),(R Z5628 u117 117),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3317,Z6664,Z3317,Z3317⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z4418 u93 93),(R (R Z7625 u104 104) u116 116),(R (R Z649 u79 79) u93 93)⟩,⟨(R (R Z1605 u79 79) u93 93),(R Z5218 u117 117),(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨(R Z2452 u79 79),Z5795,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3524,(R (R Z6804 u82 82) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z851 65),(R Z4659 u117 117),(R (R Z7835 u104 104) u116 116),(R u65 Z851 65)⟩,⟨Z1759,(R Z5359 u117 117),Z1759,Z1759⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z6094 u116 116),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,⟨Z3735,Z6895,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3805,(R Z6936 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z948 84),(R (R Z4734 u12 12) u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1830,(R Z5425 u93 93),Z1830,Z1830⟩,⟨(R Z2848 u56 56),Z6200,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z286,(R (R Z4022 u12 12) u76 76),(R Z7123 u104 104),Z286⟩,⟨(R u71 Z1171 71),(R (R (R Z4825 u12 12) u76 76) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2055 u56 56),(R Z5550 u93 93),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3071,Z6472,Z3071,Z3071⟩⟩,⟨⟨Z440,Z4272,(R (R Z7446 u28 28) u99 99),Z440⟩,⟨Z1392,Z4944,Z1392,Z1392⟩,⟨Z2323,Z5674,Z2323,Z2323⟩,⟨Z3372,Z6732,Z3372,Z3372⟩⟩,⟨⟨Z692,Z4490,(R (R Z7713 u99 99) u104 104),Z692⟩,⟨Z1655,Z5252,Z1655,Z1655⟩,⟨(R u57 Z2522 57),(R Z5848 u117 117),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3595,Z6830,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,Z6981,(R u1 Z38 1)⟩,⟨Z1025,(R (R Z4768 u12 12) u76 76),Z1025,Z1025⟩,⟨Z1894,Z5453,Z1894,Z1894⟩,⟨(R u57 Z2940 57),Z6272,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4047 u12 12) u76 76),Z7185,(R u7 Z315 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R Z4847 u12 12) u76 76),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u121 Z2128 121),(R Z5575 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3205 126),(R Z6546 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z490 u76 76),Z4330,(R Z7486 u116 116),(R Z490 u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5015,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2390 126),Z5720,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3425,Z6756,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z720 7),(R Z4575 u117 117),(R (R Z7760 u28 28) u104 104),(R u7 Z720 7)⟩,⟨Z1712,Z5279,Z1712,Z1712⟩,⟨(R (R Z2607 u116 116) u118 118),Z5984,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3644,Z6855,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3939,(R Z7025 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R (R (R Z4785 u12 12) u76 76) u93 93),Z1077,Z1077⟩,⟨Z1937,Z5487,Z1937,Z1937⟩,⟨(R u121 Z2959 121),(R Z6350 u82 82),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4091,(R Z7265 u99 99),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),(R (R Z4868 u12 12) u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,Z5603,Z2207,Z2207⟩,⟨Z3260,(R Z6604 u99 99),Z3260,Z3260⟩⟩,⟨⟨Z599,(R Z4386 u93 93),(R Z7588 u28 28),Z599⟩,⟨Z1566,Z5197,Z1566,Z1566⟩,⟨Z2427,(R Z5748 u117 117),Z2427,Z2427⟩,⟨Z3471,(R Z6777 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z4620,(R Z7800 u99 99),(R (R Z806 u76 76) u79 79)⟩,⟨Z1744,Z5312,Z1744,Z1744⟩,⟨(R (R Z2660 u99 99) u116 116),Z6036,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3691,Z6882,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z3996 u12 12) u76 76) u93 93),Z7070,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z4804 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),(R Z5514 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3030 57),(R Z6410 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4204,Z7329,(R u1 Z389 1)⟩,⟨Z1358,(R (R Z4889 u12 12) u76 76),Z1358,Z1358⟩,⟨(R u108 Z2280 108),Z5637,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3321,(R (R Z6684 u104 104) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z653,Z4431,(R Z7641 u116 116),Z653⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5227 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z5807 u117 117),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3547,Z6810,Z3547,Z3547⟩⟩,⟨⟨(R Z859 u82 82),Z4672,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1763,(R Z5369 u117 117),Z1763,Z1763⟩,⟨(R u54 Z2729 54),Z6120,(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z3752,Z6900,Z3752,Z3752⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3758,(R Z6915 u116 116),(R u1 Z7 1)⟩,⟨(R Z887 u20 20),Z4688,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1787,Z5395,Z1787,Z1787⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6144 u99 99),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4004 u12 12) u76 76),(R Z7077 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z4811 u12 12) u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),(R Z5522 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3045 121),Z6428,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4236,(R (R Z7381 u99 99) u116 116),(R u1 Z402 1)⟩,⟨Z1372,(R (R Z4896 u12 12) u76 76),Z1372,Z1372⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z5643 u117 117),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3328,Z6714,Z3328,Z3328⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4447,(R Z7653 u99 99),(R (R Z676 u30 30) u46 46)⟩,⟨Z1637,Z5236,Z1637,Z1637⟩,⟨(R u108 Z2486 108),Z5822,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3566,(R Z6816 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3823,(R Z6944 u116 116),(R u65 Z27 65)⟩,⟨(R u84 Z1001 84),(R (R Z4739 u12 12) u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1842 u44 44),Z5432,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u120 Z2859 120),(R Z6228 u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z291,(R (R Z4027 u12 12) u76 76),(R Z7140 u104 104),Z291⟩,⟨Z1184,(R (R Z4831 u12 12) u76 76),Z1184,Z1184⟩,⟨(R u57 Z2095 57),(R Z5558 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u108 Z3107 108),Z6492,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z462 u12 12),Z4294,(R Z7454 u99 99),(R Z462 u12 12)⟩,⟨Z1427,Z4964,Z1427,Z1427⟩,⟨Z2342,Z5685,Z2342,Z2342⟩,⟨Z3382,(R Z6741 u99 99),Z3382,Z3382⟩⟩,⟨⟨Z700,Z4510,(R Z7738 u28 28),Z700⟩,⟨(R u1 Z1666 1),Z5260,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),(R Z5865 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3614,(R Z6842 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R (R Z6994 u28 28) u99 99),(R u1 Z43 1)⟩,⟨Z1041,(R (R Z4773 u12 12) u76 76),Z1041,Z1041⟩,⟨Z1902,(R Z5460 u117 117),Z1902,Z1902⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6296 u82 82),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z4062,(R (R Z7213 u82 82) u116 116),(R u71 Z321 71)⟩,⟨(R u120 Z1228 120),(R (R Z4853 u12 12) u76 76),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5583 u93 93) u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3231,(R (R Z6562 u28 28) u116 116),Z3231,Z3231⟩⟩,⟨⟨Z512,(R Z4354 u117 117),(R (R Z7520 u82 82) u116 116),Z512⟩,⟨(R u126 Z1545 126),(R Z5025 u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2401,(R Z5728 u117 117),Z2401,Z2401⟩,⟨Z3443,(R Z6762 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z768,Z4592,(R Z7769 u99 99),Z768⟩,⟨Z1729,(R Z5288 u117 117),Z1729,Z1729⟩,⟨Z2620,Z6000,Z2620,Z2620⟩,⟨Z3654,(R Z6861 u116 116),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3982 u12 12) u76 76),(R Z7046 u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,(R (R Z4790 u12 12) u76 76),Z1088,Z1088⟩,⟨Z1968,Z5498,Z1968,Z1968⟩,⟨(R u121 Z2964 121),(R (R Z6364 u28 28) u82 82),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4104,(R Z7281 u116 116),(R u7 Z342 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z4876 u12 12) u76 76),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2221 108),(R Z5613 u117 117),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u126 Z3294 126),(R (R Z6634 u99 99) u104 104),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z615,(R Z4399 u93 93),(R Z7594 u28 28),Z615⟩,⟨Z1586,Z5209,Z1586,Z1586⟩,⟨Z2435,(R Z5775 u117 117),Z2435,Z2435⟩,⟨Z3500,(R Z6788 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z814 1),(R Z4635 u117 117),(R Z7820 u99 99),(R u1 Z814 1)⟩,⟨Z1752,(R Z5334 u93 93),Z1752,Z1752⟩,⟨(R Z2665 u99 99),Z6060,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3712,Z6888,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R Z6922 u28 28),(R u1 Z15 1)⟩,⟨(R Z938 u20 20),(R Z4714 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1818,(R Z5418 u93 93),Z1818,Z1818⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6172,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z265,(R (R Z4011 u12 12) u76 76),(R (R Z7090 u82 82) u104 104),Z265⟩,⟨(R u7 Z1149 7),(R (R (R Z4815 u12 12) u76 76) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5531 u93 93),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u121 Z3055 121),(R Z6442 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4251,(R Z7413 u28 28),(R u65 Z422 65)⟩,⟨Z1384,(R (R Z4903 u12 12) u76 76),Z1384,Z1384⟩,⟨Z2295,Z5652,Z2295,Z2295⟩,⟨Z3341,Z6719,Z3341,Z3341⟩⟩,⟨⟨Z680,Z4463,(R Z7662 u104 104),Z680⟩,⟨Z1642,Z5241,Z1642,Z1642⟩,⟨(R Z2504 u104 104),(R Z5833 u117 117),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3575,Z6820,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,(R Z6961 u28 28),(R u65 Z31 65)⟩,⟨(R u84 (R Z1017 u82 82) 84),(R (R Z4743 u12 12) u76 76),(R u84 (R Z1017 u82 82) 84),(R u84 (R Z1017 u82 82) 84)⟩,⟨Z1871,Z5436,Z1871,Z1871⟩,⟨(R u120 Z2913 120),Z6244,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z295,(R (R Z4032 u12 12) u76 76),(R (R Z7156 u99 99) u116 116),Z295⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z4836 u12 12) u76 76),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2115 121),(R (R Z5562 u93 93) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6512,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z483,Z4311,(R Z7468 u99 99),Z483⟩,⟨(R u84 Z1438 84),Z4985,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2347,(R Z5703 u117 117),Z2347,Z2347⟩,⟨Z3388,(R Z6746 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z704,Z4524,(R (R Z7743 u28 28) u104 104),Z704⟩,⟨(R u1 Z1678 1),(R Z5264 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u54 Z2566 54),Z5960,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3619,(R Z6847 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,Z7006,(R u65 Z63 65)⟩,⟨Z1049,(R (R Z4777 u12 12) u76 76),Z1049,Z1049⟩,⟨(R Z1922 u117 117),(R Z5469 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2952 121),Z6316,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4080,(R Z7248 u28 28),(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),(R (R Z4859 u12 12) u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2173 108),Z5589,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3247,(R Z6576 u99 99),Z3247,Z3247⟩⟩,⟨⟨(R Z518 u12 12),Z4367,(R (R (R Z7547 u82 82) u99 99) u104 104),(R Z518 u12 12)⟩,⟨Z1554,(R Z5032 u117 117),Z1554,Z1554⟩,⟨Z2407,(R Z5734 u117 117),Z2407,Z2407⟩,⟨Z3451,(R Z6769 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R Z780 u12 12),Z4600,(R (R Z7777 u99 99) u104 104),(R Z780 u12 12)⟩,⟨Z1735,Z5298,Z1735,Z1735⟩,⟨Z2629,(R Z6012 u104 104),Z2629,Z2629⟩,⟨Z3663,(R (R Z6867 u99 99) u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z3986 u12 12) u76 76),Z7055,(R Z164 u20 20)⟩,⟨Z1116,(R (R Z4794 u12 12) u76 76),Z1116,Z1116⟩,⟨(R Z1975 u118 118),(R Z5505 u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6380 u82 82),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4115,Z7295,(R u71 Z362 71)⟩,⟨(R Z1336 u82 82),(R (R Z4881 u12 12) u76 76),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u108 Z2269 108),Z5624,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z6648 u99 99) u116 116),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z625,(R (R Z4408 u93 93) u117 117),(R (R Z7613 u99 99) u104 104),Z625⟩,⟨(R (R Z1602 u79 79) u93 93),Z5214,(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨(R Z2449 u79 79),Z5789,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3506,(R (R Z6799 u82 82) u99 99),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z825 1),Z4647,(R (R Z7830 u99 99) u116 116),(R u1 Z825 1)⟩,⟨Z1756,(R Z5348 u117 117),Z1756,Z1756⟩,⟨Z2680,Z6080,Z2680,Z2680⟩,⟨Z3719,Z6892,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,Z6929,(R u65 Z19 65)⟩,⟨Z943,(R Z4719 u117 117),Z943,Z943⟩,⟨Z1824,(R Z5422 u93 93),Z1824,Z1824⟩,⟨Z2839,Z6188,Z2839,Z2839⟩⟩,⟨⟨Z270,(R (R Z4018 u12 12) u76 76),(R Z7105 u116 116),Z270⟩,⟨(R u71 Z1165 71),(R (R (R Z4821 u12 12) u76 76) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2052,(R Z5541 u93 93),Z2052,Z2052⟩,⟨(R u121 Z3059 121),Z6460,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4263,(R Z7442 u116 116),(R u65 Z430 65)⟩,⟨Z1389,Z4929,Z1389,Z1389⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5668 u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3355,Z6728,Z3355,Z3355⟩⟩,⟨⟨Z687,Z4470,(R (R Z7692 u28 28) u104 104),Z687⟩,⟨Z1651,Z5248,Z1651,Z1651⟩,⟨(R u57 Z2516 57),(R Z5839 u117 117),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3591,(R Z6824 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z35,Z3854,Z6976,Z35⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z4747 u12 12) u76 76) u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1885,Z5441,Z1885,Z1885⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),Z6260,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4042 u12 12) u76 76),Z7175,(R u7 Z306 7)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z4841 u12 12) u76 76),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u121 Z2123 121),(R Z5571 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3200 126),(R Z6536 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z487 u76 76),Z4319,(R Z7477 u116 116),(R Z487 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z4998 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),Z5715,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3417,Z6752,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z714 7),Z4551,(R (R (R Z7752 u28 28) u99 99) u116 116),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),(R Z5273 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u54 Z2573 54),(R Z5976 u82 82),(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3635,(R Z6851 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R Z7019 u99 99),(R u65 Z70 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z4782 u12 12) u76 76),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1928,Z5476,Z1928,Z1928⟩,⟨(R u121 Z2956 121),Z6340,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z334,Z4087,(R (R Z7255 u28 28) u116 116),Z334⟩,⟨(R u121 Z1265 121),(R (R Z4863 u12 12) u76 76),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2189,Z5599,Z2189,Z2189⟩,⟨Z3257,(R Z6596 u116 116),Z3257,Z3257⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4374 u93 93),Z7567,(R (R Z541 u76 76) u79 79)⟩,⟨Z1559,(R Z5052 u117 117),Z1559,Z1559⟩,⟨Z2420,Z5742,Z2420,Z2420⟩,⟨Z3458,Z6773,Z3458,Z3458⟩⟩,⟨⟨Z800,Z4616,(R (R Z7789 u104 104) u116 116),Z800⟩,⟨Z1740,(R Z5303 u117 117),Z1740,Z1740⟩,⟨Z2637,Z6028,Z2637,Z2637⟩,⟨Z3670,(R Z6875 u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z3992 u12 12) u76 76),(R Z7061 u99 99),(R u84 Z186 84)⟩,⟨(R (R Z1127 u82 82) u118 118),(R (R (R Z4799 u12 12) u76 76) u93 93),(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨(R u7 Z1984 7),(R Z5511 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3021 57),(R Z6400 u82 82),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4192,Z7301,(R u71 Z368 71)⟩,⟨(R Z1340 u82 82),(R (R (R Z4885 u12 12) u76 76) u117 117),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u108 Z2274 108),Z5630,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3318,Z6672,Z3318,Z3318⟩⟩,⟨⟨(R Z650 u93 93),(R Z4419 u93 93),Z7634,(R Z650 u93 93)⟩,⟨Z1606,Z5221,Z1606,Z1606⟩,⟨(R Z2453 u79 79),Z5796,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3525,Z6806,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z853 65),Z4667,(R Z7840 u116 116),(R u65 Z853 65)⟩,⟨Z1760,Z5362,Z1760,Z1760⟩,⟨(R (R Z2692 u20 20) u56 56),Z6100,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3737,(R Z6896 u104 104),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3806,Z6937,(R u65 Z23 65)⟩,⟨(R u84 Z950 84),(R (R Z4735 u12 12) u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1831,(R Z5426 u93 93),Z1831,Z1831⟩,⟨(R Z2850 u56 56),(R Z6208 u99 99),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z287,(R (R Z4023 u12 12) u76 76),(R (R Z7130 u28 28) u99 99),Z287⟩,⟨(R u71 Z1172 71),(R (R Z4826 u12 12) u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2056 u56 56),(R Z5551 u93 93),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6476 u104 104),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z450,Z4283,(R Z7447 u28 28),Z450⟩,⟨Z1393,Z4954,Z1393,Z1393⟩,⟨Z2330,Z5675,Z2330,Z2330⟩,⟨Z3373,Z6733,Z3373,Z3373⟩⟩,⟨⟨Z693,Z4494,(R (R Z7716 u99 99) u116 116),Z693⟩,⟨Z1656,(R Z5254 u117 117),Z1656,Z1656⟩,⟨(R u57 Z2524 57),(R Z5853 u117 117),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3596,(R Z6832 u99 99),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,Z6983,(R u1 Z39 1)⟩,⟨Z1027,(R (R Z4769 u12 12) u76 76),Z1027,Z1027⟩,⟨Z1895,Z5454,Z1895,Z1895⟩,⟨(R u57 Z2941 57),(R Z6276 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4048 u12 12) u76 76),Z7189,(R u7 Z316 7)⟩,⟨(R u120 Z1223 120),(R (R Z4848 u12 12) u76 76),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2136,(R Z5576 u93 93),Z2136,Z2136⟩,⟨(R u126 Z3206 126),(R Z6548 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z491,Z4334,(R (R Z7491 u28 28) u82 82),Z491⟩,⟨(R u126 Z1539 126),Z5016,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2391 126),(R Z5721 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3427,(R Z6757 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z722 7),(R Z4576 u117 117),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u7 Z722 7)⟩,⟨Z1720,Z5280,Z1720,Z1720⟩,⟨(R (R (R Z2608 u82 82) u116 116) u118 118),Z5988,(R (R (R Z2608 u82 82) u116 116) u118 118),(R (R (R Z2608 u82 82) u116 116) u118 118)⟩,⟨Z3645,(R Z6856 u99 99),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3966,Z7026,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R (R Z4786 u12 12) u76 76),Z1079,Z1079⟩,⟨(R u54 Z1940 54),Z5488,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z2960 121),(R Z6352 u82 82),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4095,(R Z7272 u99 99),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),(R (R Z4869 u12 12) u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2209,(R Z5604 u117 117),Z2209,Z2209⟩,⟨Z3261,(R Z6612 u104 104),Z3261,Z3261⟩⟩,⟨⟨Z602,(R Z4387 u93 93),(R Z7589 u28 28),Z602⟩,⟨Z1568,Z5202,Z1568,Z1568⟩,⟨Z2429,(R Z5749 u117 117),Z2429,Z2429⟩,⟨Z3472,Z6780,Z3472,Z3472⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z4623,(R (R Z7801 u99 99) u116 116),(R (R Z807 u76 76) u79 79)⟩,⟨Z1746,Z5316,Z1746,Z1746⟩,⟨(R Z2661 u116 116),Z6040,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3696,Z6884,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z3998 u12 12) u76 76),(R Z7072 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z4806 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),(R Z5515 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3031 57),(R Z6412 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4206,Z7332,(R u1 Z392 1)⟩,⟨Z1361,(R (R (R Z4890 u12 12) u76 76) u117 117),Z1361,Z1361⟩,⟨(R u108 Z2282 108),Z5638,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3322,(R Z6688 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z654,Z4432,(R Z7643 u28 28),Z654⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5229 u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5810,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3550,(R Z6811 u99 99),Z3550,Z3550⟩⟩,⟨⟨Z873,Z4676,Z873,Z873⟩,⟨Z1764,Z5372,Z1764,Z1764⟩,⟨Z2735,Z6124,Z2735,Z2735⟩,⟨Z3753,Z6901,Z3753,Z3753⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35863 ok35863)
