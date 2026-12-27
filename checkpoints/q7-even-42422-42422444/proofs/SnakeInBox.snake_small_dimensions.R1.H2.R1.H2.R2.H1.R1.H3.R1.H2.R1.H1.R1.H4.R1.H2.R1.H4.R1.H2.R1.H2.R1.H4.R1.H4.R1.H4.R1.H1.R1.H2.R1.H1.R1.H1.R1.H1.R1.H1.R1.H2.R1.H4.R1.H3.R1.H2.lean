import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s32619 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033171979) (lf 57349) (lf 57349)) (node (lf 95119098552453) (lf 774711501595705384) (lf 95119098552453) (lf 95119098552453)) (node (lf 5973352457) (lf 1116998268758032448) (lf 5973352457) (lf 5973352457)) (node (lf 1630363545429098570) (lf 7453232285785140805654) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1155211) (lf 131952670539816) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 8264952087519248678956) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461298487312) (lf 1117024657037197412) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974903) (lf 8191291207615796346916) (lf 974903) (lf 974903))) (node (node (lf 14027071633) (lf 136353133035596) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 8855256909476329340980) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 1044926382142177288) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260711) (lf 8781650096957661364312) (lf 3260711) (lf 3260711))) (node (node (lf 10478020865789331144716) (lf 8855247889082935050268) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575901) (lf 8265096208204882935862) (lf 4362575901) (lf 4362575901)) (node (lf 1008928926708973726) (lf 7969687071156861091852) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3490145))) (node (node (node (lf 1335429) (lf 954855489308098600) (lf 1335429) (lf 1335429)) (node (lf 11745435815) (lf 8633895973994342301736) (lf 11745435815) (lf 11745435815)) (node (lf 8634058124478226456714) (lf 1117004865827799116) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7449960527) (lf 1044953870872805398) (lf 7449960527) (lf 7449960527))) (node (node (lf 7526974222789667537028) (lf 102266661453876) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 96768634421388) (lf 7822257251347178405932) (lf 96768634421388) (lf 96768634421388)) (node (lf 6107603027) (lf 5682263782215928414216) (lf 6107603027) (lf 6107603027)) (node (lf 25502318652) (lf 1044942876830105638) (lf 25502318652) (lf 25502318652))) (node (node (lf 1220629) (lf 128657491050586) (lf 1220629) (lf 1220629)) (node (lf 33538661834789) (lf 8265006135112823734324) (lf 33538661834789) (lf 33538661834789)) (node (lf 123709622509781) (lf 7305793433487435923464) (lf 123709622509781) (lf 123709622509781)) (lf 3522869)) (node (node (lf 6375596055) (lf 837755299309240348) (lf 6375596055) (lf 6375596055)) (node (lf 102266796621982) (lf 9150639002936354357302) (lf 102266796621982) (lf 102266796621982)) (node (lf 123710025113761) (lf 7674638245168773726220) (lf 123710025113761) (lf 123710025113761)) (lf 3375473))) (node (node (node (lf 4630585349) (lf 116557293060180) (lf 4630585349) (lf 4630585349)) (node (lf 92919941079177) (lf 918826689671823400) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758980237) (lf 1053958868151599188) (lf 13758980237) (lf 13758980237)) (node (lf 132507192074449) (lf 7969930273233320935450) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1302673) (lf 119858981978166) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 7822338316140471222316) (lf 16040452263) (lf 16040452263)) (node (lf 12544308436063486623764) (lf 1044917586049024008) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3293449) (lf 7969930282029413957674) (lf 3293449) (lf 3293449))) (node (node (lf 10256777031044682629126) (lf 6862945485923151052828) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16577388711) (lf 8634031088580233429044) (lf 16577388711) (lf 16577388711)) (node (lf 14698504347) (lf 8191291192222633558024) (lf 14698504347) (lf 14698504347)) (lf 3260743)) (node (node (lf 123708011454623) (lf 9150503880653881835548) (lf 123708011454623) (lf 123708011454623)) (node (lf 13624729795) (lf 8855446063959214129210) (lf 13624729795) (lf 13624729795)) (node (lf 1603345245797105700) (lf 6051252713483388846100) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3506553))) (node (node (node (lf 1122439) (lf 10469802012) (lf 1122439) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 1008898682219397160) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448519) (lf 1008926170010091610) (lf 14027448519) (lf 14027448519)) (node (lf 2023651) (lf 7231871364596804927524) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 112163071557696) (lf 3288473613) (lf 3288473613)) (node (lf 106114751766697) (lf 8855419034664868462636) (lf 106114751766697) (lf 106114751766697)) (node (lf 103367511432038939215151174) (lf 6493992579054663139336) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293463) (lf 1044949475913236548) (lf 3293463) (lf 3293463))) (node (node (lf 102814874558611) (lf 8043555121041219354652) (lf 102814874558611) (lf 102814874558611)) (node (lf 1405189058732671016) (lf 9150593965840568942644) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 1008926177527169180) (lf 7305577262904345001996) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 3424597)) (node (node (lf 11476983971) (lf 1008892085149630492) (lf 11476983971) (lf 11476983971)) (node (lf 116561924366468) (lf 954868680830386240) (lf 116561924366468) (lf 116561924366468)) (node (lf 16577847463) (lf 8191237155624174780436) (lf 16577847463) (lf 16577847463)) (lf 10470088732)))) (node (node (node (node (lf 548869) (lf 15704612970) (lf 548869) (lf 548869)) (node (lf 810742502202319010) (lf 7084360464600666636328) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 58829979623499) (lf 954875277900152908) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411962027) (lf 7305793441184017317910) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1155085) (lf 102266124582956) (lf 1155085) (lf 1155085)) (node (lf 33538393350181) (lf 9150395803058917769260) (lf 33538393350181) (lf 33538393350181)) (node (lf 132506252353741) (lf 5682227753418909384712) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023639) (lf 7674611237864660615206) (lf 2023639) (lf 2023639))) (node (node (lf 1543675923) (lf 14227898452) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 7822257255745224917044) (lf 12282405043) (lf 12282405043)) (node (lf 9076798001593970114710) (lf 7674611221371986198536) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195179)) (node (node (lf 10537361557) (lf 7527091322972686172188) (lf 10537361557) (lf 10537361557)) (node (lf 12953542839) (lf 9150539923744552026166) (lf 12953542839) (lf 12953542839)) (node (lf 1843297) (lf 6272613637970259607564) (lf 1843297) (lf 1843297)) (lf 3424613))) (node (node (node (lf 1597575) (lf 837764098019508268) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 8043618178033072422952) (lf 1384489) (lf 1384489)) (node (lf 44535388921925) (lf 8043744303011894837332) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192090831) (lf 7231844337501482516506) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 253969) (lf 117659824472116) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 8633913990591875072044) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 7231790284410349322248) (lf 14295916739) (lf 14295916739)) (node (lf 25636552798) (lf 7969930279830390702118) (lf 25636552798) (lf 25636552798))) (node (node (lf 117110136283283) (lf 128657893703776) (lf 117110136283283) (lf 117110136283283)) (node (lf 93091568025196665124454420) (lf 9150449850652492824628) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123159866687700) (lf 8191237149027105013768) (lf 123159866687700) (lf 123159866687700)) (lf 3309881)) (node (node (lf 10671579287) (lf 7527136358968959959068) (lf 10671579287) (lf 10671579287)) (node (lf 4362477601) (lf 864793389747929146) (lf 4362477601) (lf 4362477601)) (node (lf 123709622460577) (lf 1044942875085275148) (lf 123709622460577) (lf 123709622460577)) (lf 3482023))) (node (node (node (lf 11074084997) (lf 1117024658312331376) (lf 11074084997) (lf 11074084997)) (node (lf 97318121808009) (lf 8043735271623384268840) (lf 97318121808009) (lf 97318121808009)) (node (lf 1695823) (lf 9150639019429028773972) (lf 1695823) (lf 1695823)) (node (lf 132507124957392) (lf 7231871362397781671968) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1433739) (lf 131953610063926) (lf 1433739) (lf 1433739)) (node (lf 62125695672361) (lf 8633995055385167888428) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311307530389) (lf 7969687068957837836296) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293453) (lf 7969876242132420296752) (lf 3293453) (lf 3293453))) (node (node (lf 118209782145171) (lf 8043537106642709839900) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691421737) (lf 8265105214304626065460) (lf 3691421737) (lf 3691421737)) (node (lf 120410684874907) (lf 1044953869933281288) (lf 120410684874907) (lf 120410684874907)) (lf 3424585)) (node (node (lf 1008894837821505680) (lf 954848889621086236) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15235375299) (lf 9150639005135377612858) (lf 15235375299) (lf 15235375299)) (node (lf 15638225095) (lf 7969714097152671875092) (lf 15638225095) (lf 15638225095)) (lf 3391869))) (node (node (node (lf 2751602697) (lf 94569274638376) (lf 2751602697) (lf 2751602697)) (node (lf 102815948431523) (lf 1053934678895788072) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972619) (lf 1080983764853358682) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 7674611236765148987428) (lf 1859763) (lf 1859763))) (node (node (lf 5435957257) (lf 123158187999296) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607917) (lf 8855446056262632734764) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311441748119) (lf 7674584199774221926408) (lf 119311441748119) (lf 119311441748119)) (node (lf 3277083) (lf 1044949476047454278) (lf 3277083) (lf 3277083))) (node (node (lf 8043492070650799079562) (lf 8855211860285916020764) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1414163272303001626) (lf 8855491096656953032756) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 53332690034719) (lf 8191020978444014092300) (lf 53332690034719) (lf 53332690034719)) (lf 3490135)) (node (node (lf 15235113123) (lf 1053928081826021404) (lf 15235113123) (lf 15235113123)) (node (lf 14430036163) (lf 8265105220901695832128) (lf 14430036163) (lf 14430036163)) (node (lf 1108016365787955366) (lf 8191291198819703324692) (lf 1108016365787955366) (lf 1108016365787955366)) (lf 11543830572)))) (node (node (node (node (lf 548875) (lf 16644137080) (lf 548875) (lf 548875)) (node (lf 810742502202318980) (lf 8043591156435308150824) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 99740291233317385788735498) (lf 8265123241897275113548) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130857656139946) (lf 1044942875756363798) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 81000834017446539126980612) (lf 117659287601196) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068316684945203691532) (lf 7822239236948668891180) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1080987069898670284) (lf 6272523563778688778248) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8121147481) (lf 7969786164642314584102) (lf 8121147481) (lf 8121147481))) (node (node (lf 12013707411) (lf 119861129461846) (lf 12013707411) (lf 12013707411)) (node (lf 12550856883) (lf 837768493448773684) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882133) (lf 7231916385199915925512) (lf 66526426882133) (lf 66526426882133)) (lf 3178801)) (node (node (lf 10537312397) (lf 8633895967397272535068) (lf 10537312397) (lf 10537312397)) (node (lf 12953510047) (lf 8634058111277509328950) (lf 12953510047) (lf 12953510047)) (node (lf 53332287299617) (lf 7969732107153134878732) (lf 53332287299617) (lf 53332287299617)) (lf 3359083))) (node (node (node (lf 1335443) (lf 98965375451188) (lf 1335443) (lf 1335443)) (node (lf 3288670247) (lf 9150422822457658785832) (lf 3288670247) (lf 3288670247)) (node (lf 1495239061920104516) (lf 9150548947436481200212) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16040943823) (lf 8191093043734633545754) (lf 16040943823) (lf 16040943823))) (node (node (lf 385035) (lf 128654940913716) (lf 385035) (lf 385035)) (node (lf 11879702699) (lf 7822284272944942678060) (lf 11879702699) (lf 11879702699)) (node (lf 14430134419) (lf 5682272789415183171592) (lf 14430134419) (lf 14430134419)) (node (lf 3318163) (lf 1044953871946547238) (lf 3318163) (lf 3318163))) (node (node (lf 810733704834072708) (lf 16107044964) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 99517749035156) (lf 918833286741590068) (lf 99517749035156) (lf 99517749035156)) (node (lf 136354476007636) (lf 7969885227341442498568) (lf 136354476007636) (lf 136354476007636)) (lf 3506491)) (node (node (lf 14966579351) (lf 8265006121918684200988) (lf 14966579351) (lf 14966579351)) (node (lf 1597507) (lf 8855355991966666555450) (lf 1597507) (lf 1597507)) (node (lf 6778806307) (lf 8191327223218675843084) (lf 6778806307) (lf 6778806307)) (lf 3424627))) (node (node (node (lf 11074183301) (lf 100066027552796) (lf 11074183301) (lf 11074183301)) (node (lf 792726454291169416) (lf 8855392010868080934952) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449747535) (lf 9150566962934502342742) (lf 7449747535) (lf 7449747535)) (node (lf 132506722107568) (lf 7969876233336327274528) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 1695879) (lf 116560715481146) (lf 1695879) (lf 1695879)) (node (lf 91882494582086001678942224) (lf 954857685714108460) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311307415701) (lf 7231844327605877866504) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260687) (lf 8191291214212866113584) (lf 3260687) (lf 3260687))) (node (node (lf 963870385950048390) (lf 8855193845887406506012) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8120623145) (lf 8265123228703135580212) (lf 8120623145) (lf 8120623145)) (node (lf 1794253) (lf 5534689831825006821388) (lf 1794253) (lf 1794253)) (lf 3195211)) (node (node (lf 1335331) (lf 8265105201110486532124) (lf 1335331) (lf 1335331)) (node (lf 6778626117) (lf 8265060184905422045248) (lf 6778626117) (lf 6778626117)) (node (lf 16040927399) (lf 7305649324896429572116) (lf 16040927399) (lf 16040927399)) (lf 3506557))) (node (node (node (lf 756683911430455428) (lf 105564391079976) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 6862972516324592599178) (lf 9150666016837537234984) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040845519) (lf 1053965465221365856) (lf 16040845519) (lf 16040845519)) (node (lf 958565) (lf 7674638258362913259556) (lf 958565) (lf 958565))) (node (node (lf 9731940489) (lf 136352327729216) (lf 9731940489) (lf 9731940489)) (node (lf 132503030800529) (lf 1116987273641754668) (lf 132503030800529) (lf 132503030800529)) (node (lf 119311441649815) (lf 6272640657369000624136) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211553) (lf 7969930299621600002122) (lf 3211553) (lf 3211553))) (node (node (lf 1286173) (lf 7084360458003596869660) (lf 1286173) (lf 1286173)) (node (lf 12550758555) (lf 7896044233139708969014) (lf 12550758555) (lf 12550758555)) (node (lf 6376087639) (lf 7231799293808627335180) (lf 6376087639) (lf 6376087639)) (lf 3473755)) (node (node (lf 55528357437477) (lf 9150638988642703196188) (lf 55528357437477) (lf 55528357437477)) (node (lf 5973270597) (lf 981890278594658368) (lf 5973270597) (lf 5973270597)) (node (lf 1108016365385072806) (lf 6125012669280108625942) (lf 1108016365385072806) (lf 1108016365385072806)) (lf 12886007872)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810740295393411083) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10846892702916925472774) (lf 8855247895680004816936) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 129206509461699) (lf 8634085144969901506636) (lf 129206509461699) (lf 129206509461699)) (node (lf 1957999) (lf 7969930271034297679894) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049477) (lf 128654404042796) (lf 95118293049477) (lf 95118293049477)) (node (lf 792728653582860428) (lf 819749696892747820) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080987069898670224) (lf 7453115184498247565320) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16712122600) (lf 7453367402570055188518) (lf 16712122600) (lf 16712122600))) (node (node (lf 14161207443) (lf 131955757547606) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 7527136372163099492404) (lf 12550824083) (lf 12550824083)) (node (lf 6510288981) (lf 7969786148149640167432) (lf 6510288981) (lf 6510288981)) (lf 3326257)) (node (node (lf 2214846487) (lf 7527109337371195686940) (lf 2214846487) (lf 2214846487)) (node (lf 105565600006318) (lf 9150593966940080570422) (lf 105565600006318) (lf 105565600006318)) (node (lf 1585320401054597152) (lf 7231889365801174908940) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3506539))) (node (node (node (lf 1089541) (lf 1008918476045942860) (lf 1089541) (lf 1089541)) (node (lf 26940786647049) (lf 864783494143279144) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724082885) (lf 1008922871475208276) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856716849) (lf 7969876230037792391194) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 647215) (lf 105565330604086) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 864785693166534700) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 7305586267904576503816) (lf 1744981) (lf 1744981)) (node (lf 3383707) (lf 1044931881982099498) (lf 3383707) (lf 3383707))) (node (node (lf 7822230220957683957892) (lf 136355548954736) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3691307031) (lf 7896161325630509187124) (lf 3691307031) (lf 3691307031)) (node (lf 1558297154224275482) (lf 7674755336560062316552) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3547567)) (node (node (lf 10625612834976808796176) (lf 9150449837458353291292) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13356277955) (lf 9150539925943575281722) (lf 13356277955) (lf 13356277955)) (node (lf 15772442819) (lf 6125012668180596998164) (lf 15772442819) (lf 15772442819)) (lf 3408249))) (node (node (node (lf 73735) (lf 116558702215196) (lf 73735) (lf 73735)) (node (lf 1044931881915957384) (lf 8634040089182418419752) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6375989319) (lf 1117010363385938006) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 8191291205416773091360) (lf 811091) (lf 811091))) (node (node (lf 7600842271574581133446) (lf 12483067962) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132503030849709) (lf 8043744281021662281772) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106488855) (lf 8191075019440519381000) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162391) (lf 7969885260326791331908) (lf 3162391) (lf 3162391))) (node (node (lf 50031738724379) (lf 6862963500321660567580) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120705065) (lf 9150566944242804670516) (lf 8120705065) (lf 8120705065)) (node (lf 1843357) (lf 6124985642184786214924) (lf 1843357) (lf 1843357)) (lf 3490125)) (node (node (lf 11208532131) (lf 981870487385358364) (lf 11208532131) (lf 11208532131)) (node (lf 116561924366530) (lf 9150503900445091135552) (lf 116561924366530) (lf 116561924366530)) (node (lf 16040878279) (lf 8781415872393642328084) (lf 16040878279) (lf 16040878279)) (lf 3408255))) (node (node (node (lf 106507) (lf 119858042454056) (lf 106507) (lf 106507)) (node (lf 8633913991695749628042) (lf 7527082324569524437036) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6510223437) (lf 9150639026026098540640) (lf 6510223437) (lf 6510223437)) (node (lf 991351) (lf 7305793448880598712356) (lf 991351) (lf 991351))) (node (node (lf 10805715081) (lf 123158993305676) (lf 10805715081) (lf 10805715081)) (node (lf 8855234388183685070992) (lf 7822239241346715402292) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804653068487) (lf 7453232278088559411208) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326241) (lf 8191327260602071187536) (lf 3326241) (lf 3326241))) (node (node (lf 33537051025429) (lf 8043591149838238384156) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094124077) (lf 864791190724673590) (lf 4094124077) (lf 4094124077)) (node (lf 123710025162911) (lf 6125012663782550487052) (lf 123710025162911) (lf 123710025162911)) (lf 3342687)) (node (node (lf 95119098552483) (lf 7822194198753371848744) (lf 95119098552483) (lf 95119098552483)) (node (lf 5973270537) (lf 8634085138372831739968) (lf 5973270537) (lf 5973270537)) (node (lf 136905372803241) (lf 7231862349700968775702) (lf 136905372803241) (lf 136905372803241)) (lf 14362402902))))) (node (node (node (node (node (lf 90117) (lf 15033524320) (lf 90117) (lf 90117)) (node (lf 99517145063557) (lf 8633850937998068514856) (lf 99517145063557) (lf 99517145063557)) (node (lf 1477229061658427460) (lf 9150639008433912496192) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 1630363545429098538) (lf 7674593214670058078230) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1269899) (lf 136350717116456) (lf 1269899) (lf 1269899)) (node (lf 33538124898341) (lf 810742497637990444) (lf 33538124898341) (lf 33538124898341)) (node (lf 123709085573325) (lf 972852294155173896) (lf 123709085573325) (lf 123709085573325)) (node (lf 2040055) (lf 1044953871812329508) (lf 2040055) (lf 2040055))) (node (node (lf 14027202705) (lf 117661971955796) (lf 14027202705) (lf 14027202705)) (node (lf 3691421747) (lf 9150404814656219037748) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571222) (lf 8781397851398063046664) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3309863) (lf 1071984269159415896) (lf 3309863) (lf 3309863))) (node (node (lf 10478020867438799912972) (lf 9150395794262824747036) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4094074925) (lf 954863183272247350) (lf 4094074925) (lf 4094074925)) (node (lf 1008928926708908190) (lf 8191048000041778364428) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3514795))) (node (node (node (lf 1597573) (lf 92368305684520) (lf 1597573) (lf 1597573)) (node (lf 12282306727) (lf 9150404808059149271080) (lf 12282306727) (lf 12282306727)) (node (lf 8634058123378647646346) (lf 8855491109851092566092) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449960495) (lf 8781650060673777647638) (lf 7449960495) (lf 7449960495))) (node (node (lf 7527046280383705464964) (lf 105565196386356) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 7896044227642150830124) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 5903624711100845686792) (lf 6107619411) (lf 6107619411)) (node (lf 7986864223) (lf 7674737338654227218470) (lf 7986864223) (lf 7986864223))) (node (node (lf 46732801187861) (lf 131956025983066) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074917) (lf 864790091213045812) (lf 4094074917) (lf 4094074917)) (node (lf 136903762043093) (lf 7453367386077380771848) (lf 136903762043093) (lf 136903762043093)) (lf 3178809)) (node (node (lf 10805829783) (lf 8633913981795782049820) (lf 10805829783) (lf 10805829783)) (node (lf 1581121) (lf 7822284280641524072506) (lf 1581121) (lf 1581121)) (node (lf 15101272273) (lf 7969786150348663422988) (lf 15101272273) (lf 15101272273)) (lf 3408241))) (node (node (node (lf 4630618117) (lf 981902375571374166) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402149) (lf 8633995053186144632872) (lf 128104447402149) (lf 128104447402149)) (node (lf 14027432077) (lf 1080980466318475348) (lf 14027432077) (lf 14027432077)) (node (lf 132507192074417) (lf 8191327230915257237530) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1433745) (lf 123157516910646) (lf 1433745) (lf 1433745)) (node (lf 1958063) (lf 7896125292435443646508) (lf 1958063) (lf 1958063)) (node (lf 12544308434414017740820) (lf 5903651732698609958920) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3178765) (lf 1044953872214982698) (lf 3178765) (lf 3178765))) (node (node (lf 10256777044238822162438) (lf 7084306414808068325404) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16577388695) (lf 8855392017465150701620) (lf 16577388695) (lf 16577388695)) (node (lf 122610245066955) (lf 1044949471886704648) (lf 122610245066955) (lf 122610245066955)) (lf 3293511)) (node (node (lf 106113677893777) (lf 7896161312436369653788) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161600707) (lf 1053944574500438074) (lf 14161600707) (lf 14161600707)) (node (lf 13134604253569890156580) (lf 6125039689778361270292) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3187075))) (node (node (node (lf 1237127) (lf 128653330300956) (lf 1237127) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 8634085125178692206632) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966989007) (lf 8634085152666482901082) (lf 14966989007) (lf 14966989007)) (node (lf 2023635) (lf 7674593222366639472676) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 116561118134336) (lf 5435957261) (lf 5435957261)) (node (lf 97318390276241) (lf 9150566939844758159404) (lf 97318390276241) (lf 97318390276241)) (node (lf 103367511432038939215151126) (lf 7231862342004387381256) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326231) (lf 8191327254005001420868) (lf 3326231) (lf 3326231))) (node (node (lf 120409073885339) (lf 8264916049926136627228) (lf 120409073885339) (lf 120409073885339)) (node (lf 1405189058732654632) (lf 1053941275965554740) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 1826911) (lf 7453151215494289850380) (lf 1826911) (lf 1826911)) (lf 3473749)) (node (node (lf 12013854883) (lf 8634085118581622439964) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 8634031095177303195712) (lf 1630279) (lf 1630279)) (node (lf 16040648871) (lf 7674737328758622568468) (lf 16040648871) (lf 16040648871)) (lf 10470121500)))) (node (node (node (node (lf 548871) (lf 16107233392) (lf 548871) (lf 548871)) (node (lf 774711505958748292) (lf 7527082322370501181480) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 99739700883462732043010058) (lf 8634031101774372962380) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411765419) (lf 7453367393773962166294) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 42334217805837) (lf 105564659515436) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 6863008545114027376684) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085556881) (lf 5903588682303826657288) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023607) (lf 1044928583178731558) (lf 2023607) (lf 2023607))) (node (node (lf 1812127763) (lf 128657088397396) (lf 1812127763) (lf 1812127763)) (node (lf 12550840499) (lf 7896044232040197341236) (lf 12550840499) (lf 12550840499)) (node (lf 1777753) (lf 7969759126551875895304) (lf 1777753) (lf 1777753)) (lf 3309867)) (node (node (lf 88521223348365) (lf 7822239228152575868956) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953542831) (lf 963870382527004726) (lf 12953542831) (lf 12953542831)) (node (lf 53332690018385) (lf 7231844329804901122060) (lf 53332690018385) (lf 53332690018385)) (lf 3457381))) (node (node (node (lf 1204363) (lf 837768496066019380) (lf 1204363) (lf 1204363)) (node (lf 26940786663461) (lf 8264979106917989695528) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921869) (lf 8265105231896812109908) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192090799) (lf 7674566195271317061658) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 385041) (lf 119858847760436) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 8855274919476792344620) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 7305577260705321746440) (lf 14295916691) (lf 14295916691)) (node (lf 25636487262) (lf 8191291208715307974694) (lf 25636487262) (lf 25636487262))) (node (node (lf 99516339626117) (lf 131956428636256) (lf 99516339626117) (lf 99516339626117)) (node (lf 99517816152213) (lf 7822338320538517733428) (lf 99517816152213) (lf 99517816152213)) (node (lf 1117015867454570708) (lf 1044942874816839688) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3359035)) (node (node (lf 1302683) (lf 7822284264148849655836) (lf 1302683) (lf 1302683)) (node (lf 1441187618913386528) (lf 8633941019886220738618) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1013431976446263456) (lf 7674737324360576057356) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3506545))) (node (node (node (lf 13221568645) (lf 92369446043676) (lf 13221568645) (lf 13221568645)) (node (lf 128104984289445) (lf 8265096200508301541416) (lf 128104984289445) (lf 128104984289445)) (node (lf 5436465227) (lf 9150666041026793046100) (lf 5436465227) (lf 5436465227)) (node (lf 132507124957360) (lf 7674593220167616217120) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1695883) (lf 136351656640566) (lf 1695883) (lf 1695883)) (node (lf 62126769446957) (lf 9150503889449974857772) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916693) (lf 8191047997842755108872) (lf 14295916693) (lf 14295916693)) (node (lf 3162383) (lf 7674737344151785357360) (lf 3162383) (lf 3162383))) (node (node (lf 118209782210711) (lf 8264898035527627112476) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120623157) (lf 963869283015376948) (lf 8120623157) (lf 8120623157)) (node (lf 999919527894007962) (lf 8781623031379431981064) (lf 999919527894007962) (lf 999919527894007962)) (lf 3457353)) (node (node (lf 1008911880453079196) (lf 8634031075386093895708) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8338874188302428700867) (lf 7822338327135587500096) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638225063) (lf 8191075026037589147668) (lf 15638225063) (lf 15638225063)) (lf 3416479))) (node (node (node (lf 9740061023700435124228) (lf 98967321215016) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129204227498147) (lf 1080956277062664232) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040714443) (lf 1117012562409193562) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 7969759141945038684196) (lf 1728691) (lf 1728691))) (node (node (lf 3288604689) (lf 12885721152) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833297) (lf 9150593961442522431532) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610110881991) (lf 8191093033839028895752) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326235) (lf 8191327255104513048646) (lf 3326235) (lf 3326235))) (node (node (lf 8043618172539944263818) (lf 9150359765465805717532) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11584825526706189451290) (lf 9150639001836842729524) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6510338135) (lf 1044916486805815308) (lf 6510338135) (lf 6510338135)) (lf 3359067)) (node (node (lf 8338730055520019054755) (lf 1080949679992897564) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14430101703) (lf 963875880085143616) (lf 14430101703) (lf 14430101703)) (node (lf 1071984269831225510) (lf 1044949472692011028) (lf 1071984269831225510) (lf 1071984269831225510)) (lf 12080701492)))) (node (node (node (node (lf 286739) (lf 810733703893778460) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 8264952085320225423400) (lf 1368103) (lf 1368103)) (node (lf 129206509478091) (lf 8634058123372137234508) (lf 129206509478091) (lf 129206509478091)) (node (lf 130857655943338) (lf 7674737329858134196246) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 95117487743109) (lf 119858310889516) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292645) (lf 7896026213243641315372) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229322190992) (lf 6493884492663606050824) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1693419988264583256) (lf 1044931881713664038) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14161191059) (lf 123159664394326) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 8633913994989921583156) (lf 12282388643) (lf 12282388643)) (node (lf 6510288983) (lf 7305703361494888349704) (lf 6510288983) (lf 6510288983)) (lf 3211569)) (node (node (lf 720662262378037388) (lf 8855256896282189807644) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12550856879) (lf 1008906378800791606) (lf 12550856879) (lf 12550856879)) (node (lf 1585320401457315920) (lf 1044925282898968588) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391851))) (node (node (node (lf 1597587) (lf 963870384875814966) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 7527136365566029725736) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495239061920104460) (lf 8265123246295321624660) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16040943791) (lf 7231871359099246788634) (lf 16040943791) (lf 16040943791))) (node (node (lf 385031) (lf 131953475846196) (lf 385031) (lf 385031)) (node (lf 11879702695) (lf 7896071249239915102252) (lf 11879702695) (lf 11879702695)) (node (lf 14698569923) (lf 5903633718300100444168) (lf 14698569923) (lf 14698569923)) (node (lf 3416479) (lf 1044957170481479718) (lf 3416479) (lf 3416479))) (node (node (lf 954848892909928580) (lf 16643981412) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12148048020) (lf 8633995059783214399540) (lf 12148048020) (lf 12148048020)) (node (lf 1794139) (lf 8191246156226359771144) (lf 1794139) (lf 1794139)) (lf 3522875)) (node (node (lf 1826975) (lf 864776897073512476) (lf 1826975) (lf 1826975)) (node (lf 4765294659) (lf 9150503897146556252218) (lf 4765294659) (lf 4765294659)) (node (lf 1925347) (lf 1044953870201716748) (lf 1925347) (lf 1925347)) (lf 3506547))) (node (node (node (lf 13221666949) (lf 102265050841116) (lf 13221666949) (lf 13221666949)) (node (lf 1044931881915957412) (lf 9150539916047970631720) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5302214727) (lf 8634085150467459645526) (lf 5302214727) (lf 5302214727)) (node (lf 958547) (lf 8191237162221244547104) (lf 958547) (lf 958547))) (node (node (lf 1433759) (lf 117660227125306) (lf 1433759) (lf 1433759)) (node (lf 91882494649641645491159056) (lf 8634031084182186917932) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14295802005) (lf 7305631303900850290696) (lf 14295802005) (lf 14295802005)) (node (lf 3293455) (lf 8191327243009885143088) (lf 3293455) (lf 3293455))) (node (node (lf 963870386419851398) (lf 9150341751067296202780) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362510377) (lf 981883681524891700) (lf 4362510377) (lf 4362510377)) (node (lf 1794205) (lf 5682263784414951669772) (lf 1794205) (lf 1794205)) (lf 3342667)) (node (node (lf 2617548835) (lf 963856088875843612) (lf 2617548835) (lf 2617548835)) (node (lf 6778691653) (lf 918839883811356736) (lf 6778691653) (lf 6778691653)) (node (lf 16577798343) (lf 7674584206371291693076) (lf 16577798343) (lf 16577798343)) (lf 3539325))) (node (node (node (lf 92368171745412) (lf 112161460944936) (lf 92368171745412) (lf 92368171745412)) (node (lf 8633859947400709554314) (lf 6715425585324827770924) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 1080987063388242016) (lf 1712209) (lf 1712209)) (node (lf 958549) (lf 7969786163542802956324) (lf 958549) (lf 958549))) (node (node (lf 10805715085) (lf 116561923440716) (lf 10805715085) (lf 10805715085)) (node (lf 132504104607889) (lf 9150638997438796218412) (lf 132504104607889) (lf 132504104607889)) (node (lf 135804250415255) (lf 6494001586253917896712) (lf 135804250415255) (lf 135804250415255)) (node (lf 3244321) (lf 8191291228506517274698) (lf 3244321) (lf 3244321))) (node (node (lf 18143888236565) (lf 7527082315773431414812) (lf 18143888236565) (lf 18143888236565)) (node (lf 102816283967642) (lf 7527136373262611120182) (lf 102816283967642) (lf 102816283967642)) (node (lf 105784551419033653416149022) (lf 7453160222693544607756) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3490139)) (node (node (lf 55528894308389) (lf 6641602578033813061672) (lf 55528894308389) (lf 55528894308389)) (node (lf 4765294601) (lf 8634058116775067467840) (lf 4765294601) (lf 4765294601)) (node (lf 16712081641) (lf 6272586621870053474326) (lf 16712081641) (lf 16712081641)) (lf 12886040640)))) (node (node (node (node (lf 1106053) (lf 810740301231980584) (lf 1106053) (lf 1106053)) (node (lf 10846928735012546469894) (lf 7527091329569755938856) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 129207314768067) (lf 9150593979034708475980) (lf 129207314768067) (lf 129207314768067)) (node (lf 7584211051) (lf 8191291199919214952470) (lf 7584211051) (lf 7584211051))) (node (node (lf 112711552835717) (lf 131952938975276) (lf 112711552835717) (lf 112711552835717)) (node (lf 96768634470564) (lf 8633895976193365557292) (lf 96768634470564) (lf 96768634470564)) (node (lf 1080987069898653840) (lf 7674476113383164837896) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16712122584) (lf 7674728331454972461094) (lf 16712122584) (lf 16712122584))) (node (node (lf 12013756563) (lf 136353804124246) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 7822284277342989189172) (lf 1482805) (lf 1482805)) (node (lf 66526963769429) (lf 8191147077034557440008) (lf 66526963769429) (lf 66526963769429)) (lf 3424565)) (node (node (lf 6375612447) (lf 7822257242551085383708) (lf 6375612447) (lf 6375612447)) (node (lf 105565600006302) (lf 1053942375477182518) (lf 105565600006302) (lf 105565600006302)) (node (lf 15101321433) (lf 7674611223571009454092) (lf 15101321433) (lf 15101321433)) (lf 3285391))) (node (node (node (lf 872488965) (lf 112159246549068) (lf 872488965) (lf 872488965)) (node (lf 2751766537) (lf 9150449844055423057960) (lf 2751766537) (lf 2751766537)) (node (lf 14027432139) (lf 8634085149367948017748) (lf 14027432139) (lf 14027432139)) (node (lf 202317723713616) (lf 1044942876024799258) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 81605370723245044590002182) (lf 112162400469046) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433771) (lf 8633941012189639344172) (lf 1433771) (lf 1433771)) (node (lf 46734814781461) (lf 7674521149379438624776) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178761) (lf 7674728333653995716650) (lf 3178761) (lf 3178761))) (node (node (lf 954862087519248516) (lf 6346436651858344083484) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12282388647) (lf 8043735278220454035508) (lf 12282388647) (lf 12282388647)) (node (lf 1558297154224209946) (lf 7969903241739952013320) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3162439)) (node (node (lf 10625756950164884652048) (lf 7822338307344378200092) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13624713411) (lf 8634058113476532584506) (lf 13624713411) (lf 13624713411)) (node (lf 15772442787) (lf 7231817312605183361044) (lf 15772442787) (lf 15772442787)) (lf 3424633))) (node (node (node (lf 188423) (lf 117658213859356) (lf 188423) (lf 188423)) (node (lf 1044931881915941000) (lf 8855401018067335692328) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 7449731143) (lf 8855491115348650704982) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 8191327234213792120864) (lf 811059) (lf 811059))) (node (node (lf 1187857) (lf 128655343566906) (lf 1187857) (lf 1187857)) (node (lf 106114751783081) (lf 8634040091381441675308) (lf 106114751783081) (lf 106114751783081)) (node (lf 47834326425623) (lf 1044923083607244808) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211543) (lf 1044943978355015748) (lf 3211543) (lf 3211543))) (node (node (lf 50031738740763) (lf 7084324429206577840156) (lf 50031738740763) (lf 50031738740763)) (node (lf 1405158271735988264) (lf 1008905279289163828) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 1745101) (lf 6272559594774731063308) (lf 1745101) (lf 1745101)) (lf 3342673)) (node (node (lf 11476967587) (lf 8634058096983858167836) (lf 11476967587) (lf 11476967587)) (node (lf 954875284410613892) (lf 7896161332227578953792) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040878247) (lf 7305793440084505690132) (lf 16040878247) (lf 16040878247)) (lf 3441023))) (node (node (node (lf 221195) (lf 123156577386536) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 7822230229749414133804) (lf 1417261) (lf 1417261)) (node (lf 7583965261) (lf 9150666047623862812768) (lf 7583965261) (lf 7583965261)) (node (lf 8121147479) (lf 7674728330355460833316) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456905) (lf 13691027532) (lf 11879456905) (lf 11879456905)) (node (lf 8855301943827497320592) (lf 7896026217641687826484) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122609976533143) (lf 7674593206973476683784) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162407) (lf 1044953874765119568) (lf 3162407) (lf 3162407))) (node (node (lf 33537051025421) (lf 8264952078723155656732) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094124061) (lf 8633941017687197483062) (lf 4094124061) (lf 4094124061)) (node (lf 122610245099679) (lf 6272586616372495335436) (lf 122610245099679) (lf 122610245099679)) (lf 3408225)) (node (node (lf 99517145063587) (lf 7895981175048344272936) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973352517) (lf 9150593972437638709312) (lf 5973352517) (lf 5973352517)) (node (lf 136355549880488) (lf 8191093041535610290198) (lf 136355549880488) (lf 136355549880488)) (lf 14630838362))))) (node (node (node (node (node (lf 155653) (lf 1106020) (lf 155653) (lf 155653)) (node (lf 99517413499013) (lf 9150359772062875484200) (lf 99517413499013) (lf 99517413499013)) (node (lf 1477229061658411016) (lf 9150666030031676768320) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 1630363545428901930) (lf 8781397859094644441110) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1400971) (lf 98967589650476) (lf 1400971) (lf 1400971)) (node (lf 24741897609229) (lf 8633886968994110799916) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178595533) (lf 666609718516678668) (lf 132505178595533) (lf 132505178595533)) (node (lf 16712130775) (lf 6494019617145101828134) (lf 16712130775) (lf 16712130775))) (node (node (lf 7674638256168252833928) (lf 119860995244116) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959857203) (lf 7084387492795500675124) (lf 3959857203) (lf 3959857203)) (node (lf 9076770979996205891734) (lf 6494019600652427411464) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326247) (lf 1071984269562069086) (lf 3326247) (lf 3326247))) (node (node (lf 88521223397525) (lf 6863008536317934354460) (lf 88521223397525) (lf 88521223397525)) (node (lf 4094074909) (lf 8634031089679745056822) (lf 4094074909) (lf 4094074909)) (node (lf 1008928926440472734) (lf 6051252709085342334988) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3375461))) (node (node (node (lf 1204359) (lf 1053934681110429736) (lf 1204359) (lf 1204359)) (node (lf 12282290339) (lf 7084387486198430908456) (lf 12282290339) (lf 12282290339)) (node (lf 8634058124478159274122) (lf 9150639015030982262860) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13503521126143666798638) (lf 6051252716781923729434) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 7527046286980976582794) (lf 112162266251316) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719403) (lf 8264979109117012951084) (lf 3288719403) (lf 3288719403)) (node (lf 14430150867) (lf 6051198663690790535176) (lf 14430150867) (lf 14430150867)) (node (lf 210014640652382) (lf 7969885243834116915238) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10182981059645083369476) (lf 136354072559706) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4094074901) (lf 8633941016587685855284) (lf 4094074901) (lf 4094074901)) (node (lf 136904298930391) (lf 7674728314962298044424) (lf 136904298930391) (lf 136904298930391)) (lf 3227961)) (node (node (lf 1319071) (lf 8855274910680699322396) (lf 1319071) (lf 1319071)) (node (lf 4362575921) (lf 7896071256936496496698) (lf 4362575921) (lf 4362575921)) (node (lf 15101272225) (lf 1044931879968833548) (lf 15101272225) (lf 15101272225)) (lf 3441009))) (node (node (node (lf 9463472261) (lf 136348770959460) (lf 9463472261) (lf 9463472261)) (node (lf 128104984289447) (lf 8855355982071061905448) (lf 128104984289447) (lf 128104984289447)) (node (lf 13758931085) (lf 1117009263874310228) (lf 13758931085) (lf 13758931085)) (node (lf 132507191877809) (lf 1044953871141240858) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1695889) (lf 12214632502) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 8043699245025388494892) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486509076) (lf 6125012661583527231496) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3195149) (lf 1044957170749915178) (lf 3195149) (lf 3195149))) (node (node (lf 10256777044239291965446) (lf 7527028272577902870556) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1107986125593821334) (lf 9150539922645040398388) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122610245066907) (lf 8781587002582412951560) (lf 122610245066907) (lf 122610245066907)) (lf 3342663)) (node (node (lf 123708011454621) (lf 8043735265026314502172) (lf 123708011454621) (lf 123708011454621)) (node (lf 15235342531) (lf 1080966172667314234) (lf 15235342531) (lf 15235342531)) (node (lf 1603345245796859940) (lf 7231844334202947633172) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3219847))) (node (node (node (lf 1368199) (lf 131951865233436) (lf 1368199) (lf 1368199)) (node (lf 90068884532267569981440010) (lf 8855446054063609479208) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040730831) (lf 9150593986731289870426) (lf 16040730831) (lf 16040730831)) (node (lf 2023603) (lf 8191102056431446442020) (lf 2023603) (lf 2023603))) (node (node (lf 2214731785) (lf 117660629778496) (lf 2214731785) (lf 2214731785)) (node (lf 132503030833321) (lf 1008900881242652716) (lf 132503030833321) (lf 132503030833321)) (node (lf 122610110882003) (lf 7305649318299359805448) (lf 122610110882003) (lf 122610110882003)) (node (lf 3195163) (lf 1044953873959813188) (lf 3195163) (lf 3195163))) (node (node (lf 120409073868947) (lf 774704904525938716) (lf 120409073868947) (lf 120409073868947)) (node (lf 1531963) (lf 1080962874132430900) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 7674512144379207122956) (lf 53332690034775) (lf 53332690034775)) (lf 3490133)) (node (node (lf 15235080355) (lf 8855446047466539712540) (lf 15235080355) (lf 15235080355)) (node (lf 12027664488512300269574) (lf 8855392024062220468288) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577519783) (lf 8191246162823429537812) (lf 16577519783) (lf 16577519783)) (lf 11275395112)))) (node (node (node (node (lf 155659) (lf 16643981319) (lf 155659) (lf 155659)) (node (lf 810740302977712260) (lf 7822230227550390878248) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 99740291179273090748661770) (lf 9150539935839179931724) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 129207851638955) (lf 7674728322658879438870) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 80999653353768227677749252) (lf 112161729380396) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538124849165) (lf 7084369473998944649260) (lf 33538124849165) (lf 33538124849165)) (node (lf 132505178579089) (lf 6051162634893771505672) (lf 132505178579089) (lf 132505178579089)) (node (lf 16577650871) (lf 7453277330577507614758) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 131955623329876) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 8043618184630142189620) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348821) (lf 1044928581165465608) (lf 53332287348821) (lf 53332287348821)) (lf 3457325)) (node (node (lf 10805813397) (lf 8264961085922410414108) (lf 10805813397) (lf 10805813397)) (node (lf 12953542815) (lf 8634040096878999814198) (lf 12953542815) (lf 12953542815)) (node (lf 53332690018337) (lf 7969714092754625363980) (lf 53332690018337) (lf 53332690018337)) (lf 3506533))) (node (node (node (lf 1335435) (lf 864790093561856052) (lf 1335435) (lf 1335435)) (node (lf 2751782949) (lf 8633913988392851816488) (lf 2751782949) (lf 2751782949)) (node (lf 42336231399437) (lf 963886875201421396) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194319) (lf 7969714100451206758426) (lf 16175194319) (lf 16175194319))) (node (node (lf 647185) (lf 123157382692916) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 9150422824656682041388) (lf 7449468971) (lf 7449468971)) (node (lf 14698602707) (lf 7674512142180183867400) (lf 14698602707) (lf 14698602707)) (node (lf 3187075) (lf 1044949473899970598) (lf 3187075) (lf 3187075))) (node (node (lf 117110136348821) (lf 136354475212896) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148162724) (lf 8043699249423435006004) (lf 12148162724) (lf 12148162724)) (node (lf 136354006221012) (lf 8781532959386884407304) (lf 136354006221012) (lf 136354006221012)) (lf 3391803)) (node (node (lf 14966579355) (lf 7896071240443822080028) (lf 14966579355) (lf 14966579355)) (node (lf 12953460897) (lf 8855301948771138011194) (lf 12953460897) (lf 12953460897)) (node (lf 1859683) (lf 1044943974596919308) (lf 1859683) (lf 1859683)) (lf 3359091))) (node (node (node (lf 10000375941) (lf 94568469331996) (lf 10000375941) (lf 10000375941)) (node (lf 128104447385737) (lf 954855486690852904) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436465223) (lf 981902373222563926) (lf 5436465223) (lf 5436465223)) (node (lf 132507124760752) (lf 7305793446681575456800) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1302663) (lf 105565599039546) (lf 1302663) (lf 1302663)) (node (lf 62126769446953) (lf 7896161321232462676012) (lf 62126769446953) (lf 62126769446953)) (node (lf 14564368581) (lf 1044919785072312328) (lf 14564368581) (lf 14564368581)) (node (lf 3211535) (lf 7969885249331675054128) (lf 3211535) (lf 3211535))) (node (node (lf 819742003734659206) (lf 756690506016423964) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362526761) (lf 8634040095779488186420) (lf 4362526761) (lf 4362526761)) (node (lf 1843419) (lf 1044957168468213768) (lf 1843419) (lf 1843419)) (lf 3490121)) (node (node (lf 1008911880453079184) (lf 8855392004271011168284) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1613893) (lf 7896125303430559924288) (lf 1613893) (lf 1613893)) (node (lf 16577847529) (lf 6493992585651732906004) (lf 16577847529) (lf 16577847529)) (lf 3441021))) (node (node (node (lf 756683911430455428) (lf 100066832859176) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129205167038635) (lf 1116985074618499112) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966972615) (lf 8855491117547673960538) (lf 14966972615) (lf 14966972615)) (node (lf 135255098540210) (lf 1044928583044513828) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5436088337) (lf 128655746220096) (lf 5436088337) (lf 5436088337)) (node (lf 106114751733905) (lf 1053936877919043628) (lf 106114751733905) (lf 106114751733905)) (node (lf 122610110881943) (lf 1044925282630533128) (lf 122610110881943) (lf 122610110881943)) (node (lf 3522845) (lf 1044953874094030918) (lf 3522845) (lf 3522845))) (node (node (lf 8043618171440365453450) (lf 6715425576528734748700) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12550824107) (lf 9150666023434607001652) (lf 12550824107) (lf 12550824107)) (node (lf 6510338127) (lf 8781316788803793485836) (lf 6510338127) (lf 6510338127)) (lf 3391835)) (node (node (lf 1351717) (lf 1116978477548732444) (lf 1351717) (lf 1351717)) (node (lf 963883583311200390) (lf 8634040102376557953088) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1108013066850189478) (lf 8191327227616722354196) (lf 1108013066850189478) (lf 1108013066850189478)) (lf 12080734260)))) (node (node (node (node (lf 548883) (lf 810733704162213916) (lf 548883) (lf 548883)) (node (lf 30239724216359) (lf 810740298614734888) (lf 30239724216359) (lf 30239724216359)) (node (lf 129206375243971) (lf 9150566957436944203852) (lf 129206375243971) (lf 129206375243971)) (node (lf 129207784521898) (lf 7969885235038023893014) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 95118293082253) (lf 123156845821996) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119232770189) (lf 8043600165833586163756) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080978823360118928) (lf 7231754255613330292744) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 136905775456473) (lf 8781442903887011250214) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10403111059) (lf 14362116182) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 8855274923874838855732) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769431) (lf 7453277314084833198088) (lf 66526963769431) (lf 66526963769431)) (lf 3244337)) (node (node (lf 1302559) (lf 9150404801462079504412) (lf 1302559) (lf 1302559)) (node (lf 12550856863) (lf 8634085132875273601078) (lf 12550856863) (lf 12550856863)) (node (lf 1585320401457315872) (lf 7231871351402665394188) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3441003))) (node (node (node (lf 1597603) (lf 954875280248963148) (lf 1597603) (lf 1597603)) (node (lf 2751782921) (lf 7822284270745919422504) (lf 2751782921) (lf 2751782921)) (node (lf 1495237412451287052) (lf 8634058127770183745620) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1080995317913600174) (lf 7453232287984164061210) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 385055) (lf 136351522422836) (lf 385055) (lf 385055)) (node (lf 1450159) (lf 8043645201829859950636) (lf 1450159) (lf 1450159)) (node (lf 14698569875) (lf 6124994647185017716744) (lf 14698569875) (lf 14698569875)) (node (lf 3482023) (lf 1071984265803972646) (lf 3482023) (lf 3482023))) (node (node (lf 954862087519248530) (lf 131957099724906) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1499191) (lf 8855355988668131672116) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 1044943974328483848) (lf 52232909840411) (lf 52232909840411)) (lf 3350935)) (node (node (lf 1318945) (lf 8633941003393546321948) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 8634031091878768312378) (lf 5033730115) (lf 5033730115)) (node (lf 1859779) (lf 8191029990041315360788) (lf 1859779) (lf 1859779)) (lf 3252619))) (node (node (node (lf 13221798021) (lf 105563585773596) (lf 13221798021) (lf 13221798021)) (node (lf 8560081976655523119240) (lf 8265105207707556298792) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 6375989323) (lf 9150593984532266614870) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 1044942876427452448) (lf 974947) (lf 974947))) (node (node (lf 1695903) (lf 119859250413626) (lf 1695903) (lf 1695903)) (node (lf 97318524526761) (lf 8855392013067104190508) (lf 97318524526761) (lf 97318524526761)) (node (lf 972894631594852500) (lf 7674566185375712411656) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3326223) (lf 1044953872617635888) (lf 3326223) (lf 3326223))) (node (node (lf 7896026205551422750854) (lf 6641602571436743295004) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8120705077) (lf 8634058110177997701172) (lf 8120705077) (lf 8120705077)) (node (lf 1843413) (lf 5903624713299868942348) (lf 1843413) (lf 1843413)) (lf 3391821)) (node (node (lf 2885984291) (lf 8634040082585348653084) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 8633995066380284166208) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577798311) (lf 6494019607249497178132) (lf 16577798311) (lf 16577798311)) (lf 3359103))) (node (node (node (lf 92368641532038) (lf 116559507521576) (lf 92368641532038) (lf 92368641532038)) (node (lf 8633913991695816810634) (lf 6862999537914772619308) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6510223439) (lf 1117015860944076896) (lf 6510223439) (lf 6510223439)) (node (lf 958517) (lf 8191147092427720228900) (lf 958517) (lf 958517))) (node (node (lf 11879456909) (lf 117661435084876) (lf 11879456909) (lf 11879456909)) (node (lf 7084346957107568115856) (lf 9150666019036560490540) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 122609976631495) (lf 7231871349203642138632) (lf 122609976631495) (lf 122609976631495)) (node (lf 3277089) (lf 8781587038866296668234) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236557) (lf 7822230220953321111580) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362575931) (lf 7822284278442500816950) (lf 4362575931) (lf 4362575931)) (node (lf 123710025195735) (lf 7674521151578461880332) (lf 123710025195735) (lf 123710025195735)) (lf 3277151)) (node (node (lf 55528894341157) (lf 6862963506918730334248) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973352519) (lf 9150566950839874437184) (lf 5973352519) (lf 5973352519)) (node (lf 16175145129) (lf 6125039690877872898070) (lf 16175145129) (lf 16175145129)) (lf 14228185172)))) (node (node (node (node (lf 1138821) (lf 864783496760524840) (lf 1138821) (lf 1138821)) (node (lf 10846928735012479320070) (lf 8264961092519480180776) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8043708269824413548682) (lf 1053954470105088076) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211023) (lf 1044949472826228758) (lf 7584211023) (lf 7584211023))) (node (node (lf 112711552966797) (lf 136350985551916) (lf 112711552966797) (lf 112711552966797)) (node (lf 96768634470540) (lf 9150404810258172526636) (lf 96768634470540) (lf 96768634470540)) (node (lf 1728595) (lf 7969624018563054534664) (lf 1728595) (lf 1728595)) (node (lf 136905708339416) (lf 7969876236634862157862) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 14161240211) (lf 123159932829786) (lf 14161240211) (lf 14161240211)) (node (lf 4094074931) (lf 7896071253637961613364) (lf 4094074931) (lf 4094074931)) (node (lf 8120901717) (lf 1044931879700398088) (lf 8120901717) (lf 8120901717)) (lf 3473717)) (node (node (lf 2080595991) (lf 8043618171436002656284) (lf 2080595991) (lf 2080595991)) (node (lf 105565599940766) (lf 1080963973644058678) (lf 105565599940766) (lf 105565599940766)) (node (lf 123710025179345) (lf 7969759128750899150860) (lf 123710025179345) (lf 123710025179345)) (lf 3309935))) (node (node (node (lf 1409359877) (lf 1053954472319729740) (lf 1409359877) (lf 1409359877)) (node (lf 3288670217) (lf 7822338313941447966760) (lf 3288670217) (lf 3288670217)) (node (lf 114912724082829) (lf 8855446078252865290324) (lf 114912724082829) (lf 114912724082829)) (node (lf 202317723713584) (lf 7969885237237047148570) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1187979) (lf 116560447045686) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 8855301941074556616748) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 7969669054559328321544) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227913) (lf 7674737340853250474026) (lf 3227913) (lf 3227913))) (node (node (lf 1237015) (lf 6641584557038233780252) (lf 1237015) (lf 1237015)) (node (lf 12282388631) (lf 8265096207105371308084) (lf 12282388631) (lf 12282388631)) (node (lf 1558295504352788506) (lf 1044946173351772168) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211591)) (node (node (lf 10625756967207516225552) (lf 918820092602056732) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161584323) (lf 1008908577824047162) (lf 14161584323) (lf 14161584323)) (node (lf 55531981545509) (lf 7969687075554907602964) (lf 55531981545509) (lf 55531981545509)) (lf 3449251))) (node (node (node (lf 319495) (lf 119857237147676) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 981877084455125032) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 9150639020528540401750) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 1044953871543894048) (lf 679987) (lf 679987))) (node (node (lf 1140957193) (lf 131953878499386) (lf 1140957193) (lf 1140957193)) (node (lf 132503030849705) (lf 981879283478380588) (lf 132503030849705) (lf 132503030849705)) (node (lf 52232641372183) (lf 6125057697579801018376) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227927) (lf 7969930296323065118788) (lf 3227927) (lf 3227927))) (node (node (lf 85232590831888008332066826) (lf 7527046286976412385308) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11511308769138041061416) (lf 8634085131775761973300) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 1745053) (lf 6493920523659648335884) (lf 1745053) (lf 1745053)) (lf 3375445)) (node (node (lf 12013838499) (lf 8855419025868775440412) (lf 12013838499) (lf 12013838499)) (node (lf 112163408068740) (lf 8043735284817523802176) (lf 112163408068740) (lf 112163408068740)) (node (lf 15235342503) (lf 7453367392674450538516) (lf 15235342503) (lf 15235342503)) (lf 3473791))) (node (node (node (lf 352267) (lf 11275108392) (lf 352267) (lf 352267)) (node (lf 26941055131685) (lf 7896017206044386557996) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 1080992560946430052) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147447) (lf 1044942876695887908) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940553) (lf 128656551526476) (lf 14026940553) (lf 14026940553)) (node (lf 8855301943827497287824) (lf 8264961099116549947444) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 135804653068439) (lf 7969741112153366380552) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211559) (lf 8781623070961850581072) (lf 3211559) (lf 3211559))) (node (node (lf 18143888187405) (lf 810733701544968220) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362575925) (lf 918834386253217846) (lf 4362575925) (lf 4362575925)) (node (lf 1008928926708973774) (lf 7231817308207136849932) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3440993)) (node (node (lf 99517413499043) (lf 8043555127638289121320) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436383241) (lf 1053947873035321408) (lf 5436383241) (lf 5436383241)) (node (lf 1925227) (lf 6272640665065582018582) (lf 1925227) (lf 1925227)) (lf 15033171975))))) (node (node (node (node (node (lf 286725) (lf 1138788) (lf 286725) (lf 286725)) (node (lf 6641602578041397330052) (lf 6862999535715749363752) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663051) (lf 8265096220299510841420) (lf 1663051) (lf 1663051)) (node (lf 1630361895557480490) (lf 7969786155846221561878) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1663115) (lf 100067101294636) (lf 1663115) (lf 1663115)) (node (lf 33538124898317) (lf 8855247897879028072492) (lf 33538124898317) (lf 33538124898317)) (node (lf 132506252353743) (lf 5460866824533992112136) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712130743) (lf 7231889380094826070054) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 123159530176596) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 7527109350565335220276) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061472918) (lf 7231889363602151653384) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3162411)) (node (node (lf 86322065875085) (lf 7084369465202851627036) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094009373) (lf 8855392018564662329398) (lf 4094009373) (lf 4094009373)) (node (lf 1004422578034032798) (lf 6125039685380314759180) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3391845))) (node (node (node (lf 1335431) (lf 810742500255236140) (lf 1335431) (lf 1335431)) (node (lf 6715398561535624495238) (lf 7822257249148155150376) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1679437) (lf 9150666036628746534988) (lf 1679437) (lf 1679437)) (node (lf 16175194347) (lf 6125039693076896153626) (lf 16175194347) (lf 16175194347))) (node (node (lf 7527046286980775231620) (lf 116560312827956) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719399) (lf 837764095402262572) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 6493920521460625080328) (lf 14698586323) (lf 14698586323)) (node (lf 25636552814) (lf 1044946175365038118) (lf 25636552814) (lf 25636552814))) (node (node (lf 99516339626131) (lf 15033204832) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557072917) (lf 8855301945472603127860) (lf 3557072917) (lf 3557072917)) (node (lf 136904298930389) (lf 7969876220142187741192) (lf 136904298930389) (lf 136904298930389)) (lf 3277113)) (node (node (lf 14966595743) (lf 9150422815860589019164) (lf 14966595743) (lf 14966595743)) (node (lf 4362575905) (lf 8265006138411358617658) (lf 4362575905) (lf 4362575905)) (node (lf 15101206689) (lf 7674728317161321299980) (lf 15101206689) (lf 15101206689)) (lf 3457393))) (node (node (node (lf 10000343173) (lf 1117021359777448042) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402121) (lf 7896161319033439420456) (lf 128104447402121) (lf 128104447402121)) (node (lf 936861435992506508) (lf 8855491114249139077204) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132506789224625) (lf 7231862355198526914592) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1302667) (lf 128655075131446) (lf 1302667) (lf 1302667)) (node (lf 35737416605737) (lf 918828888695078956) (lf 35737416605737) (lf 35737416605737)) (node (lf 14564368595) (lf 7674539163777948139528) (lf 14564368595) (lf 14564368595)) (node (lf 3260685) (lf 7674728336952530599984) (lf 3260685) (lf 3260685))) (node (node (lf 84023517546408279781031942) (lf 7822176177757792567324) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362526773) (lf 8043744285419708792884) (lf 4362526773) (lf 4362526773)) (node (lf 122610245001371) (lf 8191327221019652587528) (lf 122610245001371) (lf 122610245001371)) (lf 3408201)) (node (node (lf 123708011454609) (lf 8265096193911231774748) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161633475) (lf 1116994970223149114) (lf 14161633475) (lf 14161633475)) (node (lf 16040927459) (lf 7674566191972782178324) (lf 16040927459) (lf 16040927459)) (lf 3375485))) (node (node (node (lf 1630343) (lf 136349911810076) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 9150593959243499175976) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893198023) (lf 1053962166686482522) (lf 13893198023) (lf 13893198023)) (node (lf 1859795) (lf 1044926384021225508) (lf 1859795) (lf 1859795))) (node (node (lf 3288473609) (lf 119859653066816) (lf 3288473609) (lf 3288473609)) (node (lf 106114751766673) (lf 8634085127377715462188) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311441748167) (lf 7453223270889304653832) (lf 119311441748167) (lf 119311441748167)) (node (lf 3244315) (lf 7969930297422576746566) (lf 3244315) (lf 3244315))) (node (node (lf 6862900449933387776138) (lf 8633850931400998748188) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1414163272303001642) (lf 1116991671688265780) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 6510338139) (lf 7969660049559096819724) (lf 6510338139) (lf 6510338139)) (lf 3424599)) (node (node (lf 12013887651) (lf 9150593952646429409308) (lf 12013887651) (lf 12013887651)) (node (lf 13893165251) (lf 9150539929242110165056) (lf 13893165251) (lf 13893165251)) (node (lf 1108016365787955398) (lf 7674755343157132083220) (lf 1108016365787955398) (lf 1108016365787955398)) (lf 11275427880)))) (node (node (node (node (lf 286731) (lf 16644104312) (lf 286731) (lf 286731)) (node (lf 810742502000967812) (lf 7896017203845363302440) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99740291233317385855918090) (lf 8634040108973627719756) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 130857656139978) (lf 7969876227838769135638) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 81000833945388945089052676) (lf 116559775957036) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068316686594672508964) (lf 7527091331768779194412) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 132506252353681) (lf 6124949611188743929864) (lf 132506252353681) (lf 132506252353681)) (node (lf 2039929) (lf 7674638259462424887334) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 136353669906516) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 8264979113515059462196) (lf 12148170899) (lf 12148170899)) (node (lf 5973401685) (lf 8781415865796572561416) (lf 5973401685) (lf 5973401685)) (lf 3522861)) (node (node (lf 10805813389) (lf 819740900799725596) (lf 10805813389) (lf 10805813389)) (node (lf 12953510063) (lf 981884781036519478) (lf 12953510063) (lf 12953510063)) (node (lf 53332689952801) (lf 7674584201973245181964) (lf 53332689952801) (lf 53332689952801)) (lf 3539301))) (node (node (node (lf 1597579) (lf 864790093830291508) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 8855274917277769089064) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388872717) (lf 8634040113371674230868) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194287) (lf 8191075029336124031002) (lf 16175194287) (lf 16175194287))) (node (node (lf 253963) (lf 12080414772) (lf 253963) (lf 253963)) (node (lf 7449468967) (lf 7527136367765052981292) (lf 7449468967) (lf 7449468967)) (node (lf 14430134467) (lf 8191020976244990836744) (lf 14430134467) (lf 14430134467)) (node (lf 3227907) (lf 8191327237512327004198) (lf 3227907) (lf 3227907))) (node (node (lf 117110136283269) (lf 15704342628) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148162708) (lf 8265060178308352278580) (lf 12148162708) (lf 12148162708)) (node (lf 136354476007638) (lf 7674737322161552801800) (lf 136354476007638) (lf 136354476007638)) (lf 3440955)) (node (node (lf 1302679) (lf 8043645193033766928412) (lf 1302679) (lf 1302679)) (node (lf 12953452704) (lf 9150449853951027707962) (lf 12953452704) (lf 12953452704)) (node (lf 7181475939) (lf 1044949472155140108) (lf 7181475939) (lf 7181475939)) (lf 3391859))) (node (node (node (lf 11074117765) (lf 98966515908636) (lf 11074117765) (lf 11074117765)) (node (lf 128104984289417) (lf 8634031081983163662376) (lf 128104984289417) (lf 128104984289417)) (node (lf 6376005711) (lf 8634058128869695373398) (lf 6376005711) (lf 6376005711)) (node (lf 1085498367650955440) (lf 7674728328156437577760) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1433735) (lf 112162668904506) (lf 1433735) (lf 1433735)) (node (lf 91880723694654925561987088) (lf 8043735273822407524396) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14564368533) (lf 6125039683181291503624) (lf 14564368533) (lf 14564368533)) (node (lf 3244303) (lf 7969930285327948841008) (lf 3244303) (lf 3244303))) (node (node (lf 963857191810515078) (lf 8633832917002489233436) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8120705079) (lf 9150548929844295155764) (lf 8120705079) (lf 8120705079)) (node (lf 1794261) (lf 1071984263790706696) (lf 1794261) (lf 1794261)) (lf 3162443)) (node (node (lf 1008911880453062800) (lf 9150539909450900865052) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5704884293) (lf 8043699256020504772672) (lf 5704884293) (lf 5704884293)) (node (lf 16040927431) (lf 7231862348601457147924) (lf 16040927431) (lf 16040927431)) (lf 3473789))) (node (node (node (lf 79174032212100) (lf 102265856147496) (lf 79174032212100) (lf 79174032212100)) (node (lf 129205167022243) (lf 9150638995239772962856) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040714439) (lf 9150639022727563657306) (lf 16040714439) (lf 16040714439)) (node (lf 991349) (lf 7231916400593078714404) (lf 991349) (lf 991349))) (node (node (lf 5436219409) (lf 131954281152576) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607913) (lf 1080958476085919788) (lf 132504104607913) (lf 132504104607913)) (node (lf 135804250415303) (lf 8781388844198808289288) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178785) (lf 1044957172628963398) (lf 3178785) (lf 3178785))) (node (node (lf 8043618172539877081226) (lf 6862999529118679597084) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12550824091) (lf 7084387493895012302902) (lf 12550824091) (lf 12550824091)) (node (lf 6510338079) (lf 5903633720499123699724) (lf 6510338079) (lf 6510338079)) (lf 3440987)) (node (node (lf 29140078370853) (lf 8855491083462813499420) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436399685) (lf 8265123235300205346880) (lf 5436399685) (lf 5436399685)) (node (lf 1108016365787725990) (lf 1044953870738587668) (lf 1108016365787725990) (lf 1108016365787725990)) (lf 12214919222)))) (node (node (node (node (lf 548899) (lf 864776899422322716) (lf 548899) (lf 548899)) (node (lf 88858040197222780681601030) (lf 8633886966795087544360) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314784459) (lf 1008918473428697164) (lf 129207314784459) (lf 129207314784459)) (node (lf 1071985919098699946) (lf 7674755344256643710998) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 112711552868493) (lf 11543543852) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390243469) (lf 8264961094718503436332) (lf 97318390243469) (lf 97318390243469)) (node (lf 8855446076609906966672) (lf 7305541231908302716936) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 136905708339416) (lf 7305793449980110340134) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 12013723795) (lf 128657222615126) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 9150422829054728552500) (lf 12550824099) (lf 12550824099)) (node (lf 8120901719) (lf 7674638242969750470664) (lf 8120901719) (lf 8120901719)) (lf 3309873)) (node (node (lf 2214846491) (lf 7084387479601361141788) (lf 2214846491) (lf 2214846491)) (node (lf 864793395251757214) (lf 8855446061760190873654) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 1585320401457250336) (lf 7674593209172499939340) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3457387))) (node (node (node (lf 7158066364012550996100) (lf 954875280517398604) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 7896071247040891846696) (lf 3288670245) (lf 3288670245)) (node (lf 1495239061920055308) (lf 9150566961834990714964) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1974385) (lf 7674593216869081333786) (lf 1974385) (lf 1974385))) (node (node (lf 647199) (lf 102266795671606) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 8265006130714777223212) (lf 16040468655) (lf 16040468655)) (node (lf 8043744303020015894674) (lf 7231799291609604079624) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3514795) (lf 7969786166841337839658) (lf 3514795) (lf 3514795))) (node (node (lf 954862087049461892) (lf 136355146301546) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3691405335) (lf 9150503893848021368884) (lf 3691405335) (lf 3691405335)) (node (lf 1558297154224275530) (lf 8781541966586139164680) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3408193)) (node (node (lf 53330676293661) (lf 8855301932278463594524) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033746499) (lf 8855392020763685584954) (lf 5033746499) (lf 5033746499)) (node (lf 1859747) (lf 6051225691885624573972) (lf 1859747) (lf 1859747)) (lf 3375481))) (node (node (node (lf 7231862348606289805445) (lf 112160655638556) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1044928033423917192) (lf 963862685945610280) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7449731147) (lf 1053959967663226966) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 1044943975939096608) (lf 974931) (lf 974931))) (node (node (lf 1695919) (lf 123157785346106) (lf 1695919) (lf 1695919)) (node (lf 106114751783085) (lf 9150539918246993887276) (lf 106114751783085) (lf 106114751783085)) (node (lf 1761367) (lf 7969714090555602108424) (lf 1761367) (lf 1761367)) (node (lf 3195157) (lf 7674737355146901635140) (lf 3195157) (lf 3195157))) (node (node (lf 1269787) (lf 6715389547731715719196) (lf 1269787) (lf 1269787)) (node (lf 8120606761) (lf 8855419039062914973748) (lf 8120606761) (lf 8120606761)) (node (lf 1843405) (lf 6051198665889813790732) (lf 1843405) (lf 1843405)) (lf 3457357)) (node (node (lf 2886000675) (lf 8265123215508996046876) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289283) (lf 8855355995265201438784) (lf 117111747289283) (lf 117111747289283)) (node (lf 15637995687) (lf 7674611227969055965204) (lf 15637995687) (lf 15637995687)) (lf 3383707))) (node (node (node (lf 92368641532036) (lf 117659019165736) (lf 92368641532036) (lf 92368641532036)) (node (lf 8633913990596238000266) (lf 7084360466799689891884) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62128917192783) (lf 8855491120846208843872) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023543) (lf 1044931881579446308) (lf 2023543) (lf 2023543))) (node (node (lf 14026940557) (lf 119860458373196) (lf 14026940557) (lf 14026940557)) (node (lf 8855301943827497320616) (lf 6863008549512073887796) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 118211661586583) (lf 7305658325498614562824) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293473) (lf 1044957172897398858) (lf 3293473) (lf 3293473))) (node (node (lf 15944730714125) (lf 7896017197248293535772) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124085) (lf 7896071254737473241142) (lf 4094124085) (lf 4094124085)) (node (lf 123710025162959) (lf 6051225687487578062860) (lf 123710025162959) (lf 123710025162959)) (lf 3318163)) (node (node (lf 55528894275589) (lf 7084324435803647606824) (lf 55528894275589) (lf 55528894275589)) (node (lf 5436399625) (lf 1008911876358930496) (lf 5436399625) (lf 5436399625)) (node (lf 16712016041) (lf 8191075027137100775446) (lf 16712016041) (lf 16712016041)) (lf 14228217940)))) (node (node (node (node (lf 1204357) (lf 918826692289069096) (lf 1204357) (lf 1204357)) (node (lf 11342766243) (lf 819747497869492264) (lf 11342766243) (lf 11342766243)) (node (lf 8634004080183119200394) (lf 1080976068271964236) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584210991) (lf 8191327228716233981974) (lf 7584210991) (lf 7584210991))) (node (node (lf 6346382602072256233604) (lf 100067638165556) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95119165653132) (lf 7084387488397454164012) (lf 95119165653132) (lf 95119165653132)) (node (lf 5839167571) (lf 1044912088490803208) (lf 5839167571) (lf 5839167571)) (node (lf 16712007896) (lf 8191237165519779430438) (lf 16712007896) (lf 16712007896))) (node (node (lf 7748434236364146507923) (lf 14630551642) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187621) (lf 8043645206227906461748) (lf 3557187621) (lf 3557187621)) (node (lf 8120967257) (lf 8781442887394336833544) (lf 8120967257) (lf 8120967257)) (lf 3506485)) (node (node (lf 6375596059) (lf 8264979100320919928860) (lf 6375596059) (lf 6375596059)) (node (lf 105565331505310) (lf 1116992771199893558) (lf 105565331505310) (lf 105565331505310)) (node (lf 123710025179297) (lf 1044928581433901068) (lf 123710025179297) (lf 123710025179297)) (lf 3342703))) (node (node (node (lf 2483101701) (lf 963886877550231636) (lf 2483101701) (lf 2483101701)) (node (lf 97318121824421) (lf 8265060171711282511912) (lf 97318121824421) (lf 97318121824421)) (node (lf 13758980293) (lf 9150593983432754987092) (lf 13758980293) (lf 13758980293)) (node (lf 202317723467824) (lf 1044943975536443418) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1187975) (lf 117659958689846) (lf 1187975) (lf 1187975)) (node (lf 1433767) (lf 9150449846254446313516) (lf 1433767) (lf 1433767)) (node (lf 12544308436063486623812) (lf 8191029983444245594120) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3260681) (lf 8781541985277836836906) (lf 3260681) (lf 3260681))) (node (node (lf 10256632915856606773254) (lf 6715371533333206204444) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282290327) (lf 954862083760619572) (lf 12282290327) (lf 12282290327)) (node (lf 14698569931) (lf 7969930263337716285448) (lf 14698569931) (lf 14698569931)) (lf 3227975)) (node (node (lf 106113677910173) (lf 8633995046589074866204) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235326147) (lf 8634085135074296856634) (lf 15235326147) (lf 15235326147)) (node (lf 1603345245797105732) (lf 8191048004439824875540) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3473785))) (node (node (node (lf 581639) (lf 123155772080156) (lf 581639) (lf 581639)) (node (lf 58827831877675) (lf 8634058103580927934504) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448523) (lf 9150666042126304673878) (lf 14027448523) (lf 14027448523)) (node (lf 13651122103079349665842) (lf 6494001601647080685604) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 2214731789) (lf 136351925076026) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607919) (lf 8634058105779951190060) (lf 132504104607919) (lf 132504104607919)) (node (lf 65426780905495) (lf 6272631650169745866760) (lf 65426780905495) (lf 65426780905495)) (node (lf 3277079) (lf 8191291225207982391364) (lf 3277079) (lf 3277079))) (node (node (lf 85232590957989897410068490) (lf 7822194192156302082076) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1405189058732671028) (lf 8855446060660679245876) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 1679517) (lf 7231790286609372577804) (lf 1679517) (lf 1679517)) (lf 3391829)) (node (node (lf 15235063971) (lf 9150566931048665137180) (lf 15235063971) (lf 15235063971)) (node (lf 116561454579844) (lf 8265096213702441074752) (lf 116561454579844) (lf 116561454579844)) (node (lf 16577847495) (lf 7674728321559367811092) (lf 16577847495) (lf 16577847495)) (lf 3506559))) (node (node (node (lf 614411) (lf 128654135607336) (lf 614411) (lf 614411)) (node (lf 33538393350187) (lf 8043591158634331406380) (lf 33538393350187) (lf 33538393350187)) (node (lf 7584096337) (lf 1117021358502264932) (lf 7584096337) (lf 7584096337)) (node (lf 974935) (lf 8191264186018032074788) (lf 974935) (lf 974935))) (node (node (lf 11879587985) (lf 131955086458956) (lf 11879587985) (lf 11879587985)) (node (lf 8855301943827363070096) (lf 819754094939258932) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 9076798002144061571270) (lf 8191102041038283653128) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227943) (lf 1044957173836922968) (lf 3227943) (lf 3227943))) (node (node (lf 33537050976269) (lf 8633886960198017777692) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575917) (lf 8633995060882726027318) (lf 4362575917) (lf 4362575917)) (node (lf 8265145767599913156766) (lf 7453178237092054122508) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3473761)) (node (node (lf 99517413531813) (lf 8264916056523206393896) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973254153) (lf 1080969471202197568) (lf 5973254153) (lf 5973254153)) (node (lf 61030076604459) (lf 7231871356900223533078) (lf 61030076604459) (lf 61030076604459)) (lf 15033491552))))))
set_option maxRecDepth 524288 in
private def p32619 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12c79346d180923c9a05dc6d1017541561a88baea023112c808505382ea26fa7fbc10308c203627dec1030dbb118c06c40919fee0242038c24f00e101de025824f00ed01be06c801d00dd1b3e02c80bb00b21b2c36787c30f6a1aec36e8fbd00d541462cf85048e171c2c0de4fdf9fbe02ea7d8c2ab1f61413e081904c8f8b1cf43a8c7c50ea1413604282b101b110860438420a0970bac06c4fe181763f840a04425810e109236ac6d50175412602c8140a08f17fc20850458d9602ea821c21104311ebe3e587af0cbd41060738702a07f191c17e4fed80b208bc01f806a9f83039411982a70e0701647f687770e06085c00980071f813fb602c86c10dc23fb27efcfdf043540f632382f89f8f02ec7e381bca07709ec17a50399fc61b9a81bc063036213b40a7503583b60a723a2c7350e893fde7fb80ba8d9b1b3405d5017a02e06e2819c4a30aca14e27d1c0651f4540c615a839c84c301f4130472d8f961cb209fc05901ca06640dc813f0e173f8c37946c98e161ddc3644ffd810203d414b8ffca05f22c4816c90b0246218a815c2b3044d1ade35b87649f470acc7d1476d8f961db23ddc7bd0f751b4e36980baa0531da43c187de8ebf1f2c3af50278cfe15ac354502583560e82811c04501e23cc2810c30706d13f760798fdc8e570da435cc6b90e551f563eb87d51f39407e0248072a03b119406c501b88e2160a7d4c04700e51c2606080c71f511ab613180bb0d5a1c22383c7c30e0d3d960248f64a03302ec7ef8fb08dff1ed437f50178de61af63da86bc9fa701741198fd2a02b016c05d8fe1028d404e38882d2a02303bc05d500f8fae1caa806c1010b520732805c0d507413fa63848fe905a11b163e286c49f5b3eb41684f1d8cbe1a8478e87aca013400c35450078cde40167ce90038d423c743ea50019e261e127ddc65f1f761e127ffcf450b811f363e686a09ffb013c04f4ffb8f8a1c227efcfdf0dfd07160e283ae9fe701747f94ff987a23d1a7fbc6cb0f861b0a7fac6cf01751cfe3da873e9fe7075c10c4ff1876e13741f24fef808e3cca38bc05b0e2d3fb60358005027d3c960248f249fd7023416786c51fd31f143894fe7810e117c06c4fe59fc202ea38bc71701753f8e3da86dc9fc31b747efc7b50d9d1c5e3688f4f027d1ac635887169fbb02040c58fa88db31f0c36c4fdb80b600fc0728fab80d602ec7d586ba8dd31e6c3744fd9864e21aa7ebc3a1034a0eba7dec229044e0cd409f46fb9f7a1bea7eac19d027d3f4e01e806a9fa30ea41674fcf8f861bea036c06100d91b963e286e49f9b03cc1d7473b8f861cea7e5c0bb0dca1ab63e286cc83771ab437781ba9f9302ec7e3cfab0ddd05ae041816a9f8b0e8415a83ae9f8704340a646df8dbe1e6c3804fc1827e01ac7dfc6d91f7b1f0c35d46d78f8a1b5a7ddc7d70f593cf60438f3c9f73016c09f4fb78d621c0a7dac6011f671f643c9c7cb0f25084638180bb0d621b4a104c209004208427d8c1d7042d3ebe1678fad81761c447d5c7c30d953ea6026809e9f4f030c1d04fa580ca0afc7d1c1d9044d01ce03080729f431f743d3c63d0d6b1ad43d34f158cf21a9c78a86929e53012c79448918a2e22420b7c08302dd0e6e236858687330e6c06983989edf147c23f8f6e9f3f148c34d41e583c6079433646b78d6e1f027cec6790d513e6e349866f0d661ee235cc6b90f8f1f1c3504f998bf20bd27cbc47f1e873e442c947c986120cba2cbc6a10b2e3d0c3e44f958d0e1a6a7c9c5951f231dec359c6b30f921a827c7cf41006d3e3634086a89f17164c3af8f438f961dea38dc6a11e861c6a7c4c4730c911ec63d8865e8ec31ef43b04f87823619b27c2c5f31f071a0c34c4f818ee61e0c398475d8eba1dae3eb876a9eff1dac3eb87b68d2f17cc34b4f7d81fe0bd27bdc65f0ede1ef43d84f798f7a1c6a7bbc2f305be03627bac2bb04e13dce15c82729ee31a9431d87d50fae1e827b7c6930937164c3dd87bd0ef9124624880c509353db6339850f093e12fa7b5c01f00660f6a0eec1dd03b60dca7b4c373010a076c15d82729ecf13ec27a811e9ec315547b04f6580c209340394f638aae3d860d281c88a0f0f042834f5f810e119c1e084249ebb17243364f5b826200c41064f598df61f0c3884f57818a03540e44f5587ea34d27a9c0670d120fb27a8c7411e9f1e6c36f4f4d8b92174c3364f4b86160cb27a4c0cb01a200da7a3c6710b8a3d1635087891e871ef43e64f4183ba077c3364f3f80ce119c1f64f3d88d2109279dc47101b137b633086670a0537966f68db509b2379279cc1a70afd3cde341869c9e6b112c2404f3381f23cc6030806e839f043409941cb839e03040e54f2f88c61262796c5fb1e571a0c34d424980c203ec12480709e4b018412680708a0f021c233841c8a03141c33185008b03021c1dd8f248afb160406a857c9e53018407e80708b43069c2d084630b053c9e03080fd00dd3c9621c845f08393c8e23083ec9e43102429b8f1f8d421dac78ec7d70f8d3c6e0f082709e331ee43c3c7cb0f0d3c5e147870d8d421c343d487ce9e2b1edc789c7d70fa92eb608e8168936f26dc1ba8381134926de4db837b17593c4625484ab006d3c3e165863e9e1b0dd41b34f0b8aca128c29b4be98a2e147c5f44f0985960a3a349c66f0d253c1e23d847f1835) (ReplayFast.packedGroup 6 0x10ac04786c30e0e1ce4206840f0016005c861815b04c944fe04282bb01b144f63088f5ea27704240858d529fc3016c7f0513980aa00da130c1d5050a098289bc5b50d1619b289ac0c5018618d2899c2e7012e0a72898c2a503aa09f4131512f804201b2896c63905a53f960cc8fe502890e5e0d5837105760e5a895c3711ee90bfe3b987df0ee21e5c30d86010caa1a9217bc2ff01860bda894c2b507413e867d086a6a24f266c1c08ba2a24b127c28684c0a23b127c88e51238f0e1702890d027223f16543c087dea23b143481384c10ec21f6a09dc10f02cd04d609d801f0269446e30d86a6a2331e5c877511785760e7a88ac5bf22271e0c3ca43e183da0cb21ecc3d900460f82888c43d0921443e3d6910d8d6a18fa885c7650f654426342869aa20f159c2ca510586160dca881c75f0f0e16fc32c84bea2030c2c19850ff86160cba302c7c70f22181287ec68d0a1143ee177864aa1f3129426a470d8e1a0a4287bc7ad21eb1e5c30350f386120cc2878c26d06e543be30d8604a1db1dec2c9453b8ace14ea875c4a121d31dbc873c7610981439617783aea1c70aec1ce50e18dda1a8286fc1ff216143763c887c6a0970b6482550db85d20eba86cc26d0c21435e3e38305201e0daa86ac2e90c99434e182836aa1a3076c13950cf80fe01e486450cd825a0cca865c7bb0f29432623e8432a18f16bc303453d894214f2812c2bb06e24092862c05d0e861cfc7db8ff5001e0862861c07f08ae1d3a362c08101e60362046c1b90d8a0232860c5570841368607480dd01ce368285fc1a702021b727a8c05b09ba1f3c7a88146a17b16cc3074045808a028281ec24b207901de07d8076a1770824105830d065d3fa613e81d51fd141a617c80d7092916ee2dd9068a173044408985d98bb2177c33642fb856a0bea1e1c3c5078619b285bc0fb1e1142d611a8fb0a1670eb40d2839c8df7074c7f686fb042d42c6184832ca07f040c81f472b860e1caa857c365074142b6227874ea1571c6c19450a983620532853c3391f71429615b864305f1416e031905aa1470e74850c39f06220dca84fc38d01b1427630a866903be0cbc106509b856a06cc7de4f3b83663cea84cc1330276044419650978c6a42562d98614a12703ec79850918c520362847c4d7029d1bc601e806a8d8b1b14378508d877e0f7a845d067003e3cc2844c03b02ea405a35cc6b906cd421e1dc83eca10b0d0c19e866c9e770b0c79d508386723f5436f821aa09341247d8508186723f5283fc4fb07d941f62308492a0f70ee427583ec87b70ee41ed50799e82082a83bc4dd028d1b26364808ca0eb13dc7a650739e82083a838c1af1f854126380872706b53fa61528fe904c5411e161839ea08b00c408b832f041d410e1dc83de9fef01240364f639ec61c527f8c10103910efe1df83bd0cd93efe0358fbf1fa93fae3c085929fbf3edc360806a9fb704042494fc180923cc27b1c6bd00d51b3e03286ce9ec301e47f5409180f202427adc05d20853d5602e8fde9e13011c79847d783323f6a3e9c6890a051f4603f90468f9f11547f847cb8abe3d8a3e1c55d1ec11ef60288f5a80e3019c03847b580ce3fda3d8c19920911ea60cc8fc08f3f10047aa406b80b201aa2e1c6710b85085e02e821684c701f4131415d80f605720afc07b02bd023603c808c881b01fc20643e580be0f9210ec05d0439086602e82188437017410d414780b6051a0a0c05b0281050e02d8142828b016c0a2440b80fe102a207c07f081d023e03c808e8f3b11f421843298cea0ca2262c6730989130e33984c2898319cc260426580fa0992208c07f082112fe33984be8f370dfc78445c58ce217122dfc6710b7d170633885c08f131ef43d847678f7a1d9a3a4c7bd0e911e0e3de87888eab1f2c3aa40198f6a0062392c7b50e491d3e3e190448e731f0c3a747338e721cca390c7390e411c3e39c870e8ddb1ce437647818f061e023b9c7830ee51da63c187688ecb1e0c3b247598f061d623a6c7830e991e5e3d487968eaf1ea43ab474b8f521d2a3c5c7a90f151abe3eb86ae8f231f5c3c847358e6a1e7a3bcc7350ef11d6e39a875a8eef1ddc3ce47298eee1ca23bac79b0ee91c9e3cd87268deb1e6c37a46a18fa61a823d9c7d10d411eb63e786a08cbf1ecc32f46af8f5a197a00cc6af0031405e0728059202d3ec602e8fb09fab042c02d8fd4a0df03c4022806ca05701948154f9f8d0a3e7a7b9c0851ee53dd60428f749e47019c791441d810e1072053c081014d028e04080a2844f0194113441f810e107a211c087084509e6042827884e302141384273810a09ca13ac08504e93c6e0428f1a84ef021413b414d80c605320a9c06302a50556031815480eb018403a40a18102028204fc081013d029604080a482a3018c0a8414f80c6053a5d6c083175905a6041816882cf020c0b3416d810605b21f6c06707d91a5e34186969e7f0f0479f506d81fa3c92799c04b1e65405e80b806aa0d7068c7e1c0631f8541a62dc80369fa7039c7e9506780c6068c0a6506580923cca831c1a70b3e0722820c23320812b661188ad8a0230ce43814ad9846a34523a9c56b15b11b2e39a8752837703ac03f90110b2206ec3655061810606b47de505f81f601b2124c0490491417653f8ae306aa2ad282dc1a301b141660ec820aa0af)) (q (ReplayFast.packedGroup 6 0x41ea93ac47d0b2549ce33a83770f5949c631f81b5058a0eba937c5270d3549b63ac83d1086949ae3ac87aaa4d317dc7c152678062007c1064fdf8672498a054c6690bd900f619c8235021200f49338fb9016a02a47ef821aa4cf00f411a86e11e9e3edc35f821b015601aa932c66b06893e8e11f8fa2a4c7074c1168216a4c311c492fc1b30b0547560eb91d4a4bb014409c5127a24e0dd41bd89aaa4b70dd41bd89aca4b30d54450525787aa451a716c385070e2a226c6c8590a3a219a6c0cd811b1a38b2906c93111fe0f544864cd587ee33528aac37305263da23cfd1551a861e7c6a45155a41a455292ac12322390e6e27a839aa4a71714928d1a50c79151678a880e81e304742a2404581e201124aec95d12ca0f544af524f84960a4c926c1db0415024607184510121492e33683bf249316dc01b524787723c8a922c51b1f35490e1da8429081549061b983a09ee707847b9523f823a15240b7523d81f201d291dc0e500d548e623485470b0548de2dc84150c1d48d691a923712aa07cc4b2523783de07c44be5235927625340fa893ca46706bc1cf523184da0a6a81cd03902bd48be0258f30a45b03ec8f6522b87de3502914c4a1097d489e3bd85989083074c4204f919f221662912c54702d1488e19a8396811b037c0464d8182fa05cc6c04edb83423afe26e814099ab3b6c1fe8ee899a70abc1558ebe99a3334466a83ef19a548861f78cba8bdf17bc201521f8cd648763328508a437039c11982a70e9e3f8435d800500d5486676d83ff1dd9485e1f983f91dc948361fc83f71df5480e0eb8f5a9fe70aac7f946fb845e1bea8f8cd3507e234aa420c22b23d520ee69c842d193520d641d883507a22102726ce4d07ee393a8aacee908023bb2777c7410e7e3d3c7fa800d0281376e33386610a0917be3a687c08bd717bc33085ea994706647134ca18cf21a92645c19d22a932266448ca3190e05d46504c899912322c0bb8cc2991305f40b98c88995747c4655869924063bba655d1f10be64832654c06719520fdc1fe8dda9953019c0308cab07de32a290ac67f2011484e19c8cb6a42300a400d83de9ddf019c0308eef07ee3532907c6850d3148363ff847f1015482e24f84bea4131a1c8f95207a4121a1490352058d0a4812904c7ff240e481428c87f4a3ff0344066806700c616148ff8582a40f1ffc28987f8a40b019c03184a50a09480e06880cd0d0a1612900c06700c601846a38cbf09b234ca8f8d1f11e5547fe2568504828f087436f8146a3fb034405f8551092547c68fe850b01a2033405f806500c217dc2f987e5093247c47cf85851a8208d47554feb9fd61aa28fed1fb0fde1ffc2858f8d1fd73fac3ef51fb8d0e1a628fcc2e9041547de0998332a3eb1fbc3f283490fd547ce032806306120d128f8c7ff100a1fd48f7d1bb21d947b61278074a3d70a9c7ad51e983a6479e1578218a3cb012c03951e390ce21541aa884ea3c318c42d985e68a8b15140b741e583ca089a8efc53502bd47760ce810b028d476e25791d9879219b28ebc11100420c3409851d5855608728e9c7ad0f2e18028e8c7310ee614e28e7c8af10c2048c48451cd8fc21fd409187eaa397221c0458850a39312948e3c68d0cd947161e991c38b5e16fa8e0c3d10b7d46fe0d2913e85ff159c17f86590cae18047d986a485ff159c17f91aca37b19e434951bb8a3246e61e991028977196425d85c2a3670e1c8d951b78b7e10c48dac7590f1946ce04587ad0eae10da8d8c68d09fd445630d85af222a18028d7c30f02520cc28d6c5670a6d46ae2d787850f2218028d4c09d0539425604380852129469e162863ca34b1e0c3d251a38102021417091a183fe0a6274ac5ff1d29461e3399186a33f37e419c8e60a33b11ec31d4d75a33a35d42148d70a33b10ac2168e0ca113065c844519b88fa3d0a8ccc2f9075d465e23c8592a24b442c89251958a4a4422395c1590e55464e78986a6a323196419981210985463e1ea85bea31b07b47a3518b8eca12fa8c4c6190d4d461e18381e88e3b1e2c38e518581020214174829ca30737040ba8d56a30319bc0f441818d421bb40c04831906207bc0fa88229063206c0f88830a2ff16bc2e0517d8192031c1d0517b894213023f1c7e30fda048c3fb5179807601aa8bbc5c70cd945d63d686b50c751e9e3d387aca2e71eb43c585bea2e31e5c3015003a0061a9a0f4c37903d145b68b6835aa2df12842b38f20a2db1ca4360516b84920eba8b4c7650981459e2b38538a2cb00ac063814c8d6f1adc26051638f121f6a8b0c4a122bf439c3e6515da21612fa6c6c1771b1928f652683d1147907a612f86b883cf079c0f4866ca2b719b40f483728b2b1dec2ca47c588a60edc1f287c5082145662cf8584a2af115c1db83e4a2ab042c7f04ee3883e15442124e5380fe11543a74e339c6a10b47194e519ca2162c2c88e529ca33b8c2c78e50a2a706ac1b88166a2a303fc8a7c1a501b1452e158829303b609c2749c033226e3c440994d1da296347411a8e92a29b03e47fb514b846208f468047d58faa1eda8a4c3d31e8d1ce60318738a28f16bc2e15145a27e0364041837290770f3c1e9883aa28710ac2148d5ea28318f4861c6b50f7d1ce603385008e0f04040798d648d8f10041fe8e0e811f1ba4363808e8d87115c2ff82ad01c6) (ReplayFast.packedGroup 6 0x2cf24e6c9ef0cea271433a8a1718e60e144e64a178cea285c17f90dd070a4c944ec4a1793ba31a44f593390942146499049c5a5f20e144e289c693bb19d42d7928d0c0e0e143cc933b13b927be4f78b5b264a2cf24f7ca1713de0bfc9928b5293df4c945b2443f9f06101c2ab8441267e10fc2fb89ef18e2278c53181f3070a31b24f7d2b503da499c92e89ef205a4d2476f934718693b7e76f838522914ad615082c5256a04d44f78edf070a4d1295ac67513960e1495a534998ce4d1e23f85671bd13b7e4ed89e90ace11fc1e98edea68b19d440b534383920eba9a0c5671f254cfe5b18b5d16d22d045aa84a1235a1dbc3b887830d6a4ab416282a103da0f4c2e2531d87022c7a134c55105d6155c22082690bee4b92964c6830bcd31b66389149187527be63e8c4718da27bc98e4269a592109401183c9078e09a4133820d05420bf4060933d86da19b4343839e93df27bc0918c46a593109401492c905ce0e3482652c985424b24972c6990d3e1a1429452c98bee4b224e6d32513c127164e282ff13994b26212802304d20832614c5670ad630a250bcb3b05fe2d0a175c55104ba101c98b82eb090a11ac2ab864d0c920b942f98a1725ca4b2433a837d251a0d5499bc35314d94b2696492cb8cea4a341c292caa5cb29bc5fc8c0317c64ccc5f94a1785ca285c99b911926364b9499e8b5326662d9a99ec5af251a181c1c0879912f24cee3b99339894246b299bcb1f16364cd65908b29266712848d6851b1eff3dfc8de44e1897e13841f78592969314642878b48a66300dc18c932f896219b23aec4a10eba14f2996ca1326130d4457e475d8eba12fa957c5af261216fa7bdc10d0689371e258814921f92dee1aa8c6e96f30f4c88187b8943f01541ef42eb8aa24c5c12e8087080e10940148f7b05d60b9482590c108764abc6e38675072a2dec50f8b78a6534ca463c4b7b94de2dea6e3c4250066008c09c83bb0052097420391bf1b8d4abe21283c9078e0db4341866c943f0df4946834706a6287a7bdc5511ef610940118269255e0832995c34717094ca62b38c6ea55f10ec953c5f50ca13dee22082a096f319d47bd830316f24abc4c34f7b8cea4b847bd92b7264d3dee33a92a7135e26e44d984a10cf216bc7bd91aca54f19d41c2928d254d29be1a9835514dd4b96972897a9b8f446450b931b1b8e4ca49468b6706b22852994c381130648661ac893c9b8f2c846e39218a64f2f8c9468be0a64b16bc303879526471e0c8e25321824643a298fc5f90876194298ec56707a6378298dd2b725654c661c091e2a1eb16bc87a8770a5cb4b945ad531785d24c5421283c7079210ec326865106da17343365315890a4c4e235864ca51f19d49474a6986a629a2988c51b09894c3e1aa8baa942f2c9450b8b6aa61b0d5c43f530b857609e2984d1130c0d4c1e97b8c449edb0f4c7b653058eca1f048de530387da17c2980c50b0d354bfe4d186b9860a1ae297ec61b1e294bee94690dd19014be694690dd18854bde1aa8be0a5eb19d4979c12322bd4bc61aa89b4a4ab27b492a8c58a5df27c492a8c5ca5db26041c08b26a5d70d3c57f52d7a5ae2f8a86bc67521ae2ed288cc66f0ce62d12639d28d0f5a446463952e1a5c24ba61c2837d13614b9e63c835517f14b962d7838121ed4b869708c7525c70d545fb52e18cea4a324cfc377070a267a96fc34b17254b7628789129fcb016c7f252db836e3e4296cc35518894b5e1aa8c48a5ab0ddc1c289a2a5a71acc968c7b923794b3e4c0837b16290dae35087ad0e661e5c1b54a4d949a0d5c62252cda2261702965c9b906ae250a964ca3906ae3002963c38506fa26d2962c3d3228d4b0e1a8889ea5831ee434952bf8ebe1e4c25f86590c0d4af69428b0506f625c295dc34b06ae21b295ccb23070225f295bd2b7070a0df44d552b792ea0e0458d52b5902e311a959cb3f16824ac6338928ca55f0e1494652ad88fe18fa416c97f07022c9240bc47f221d204e40b882d0702204a40bc38506fa205a955c34b18894aa6954928d0a2630b2954c513185d263e1a5898ea54f3004952c34b16f14a8e0f082b904f14a8606180c104f200c40b3529f86962e1294ec34b13214a6e487851512054a565878b5b12f64a545ae529986ee0e144cd5297967e25d45848b41252b19c42d7837b21ed4a4e45a929191460d3c44f528f86ee435a946c5af21ed4a2e1bb838506fa265a728c35513d9393e1aa89f096f7300c1a58b7a9b970af431a4dc78a16371c2c585911ca212f46e54dc79b8e3b7c2c68e4e86d7181c32d85af06d62c42944cb1106f625f2943c51b0a1a2d3a942c38106ea25ba50bc359142d4a0e589837b12fd437686e90eea4332ca45928b23219746f42d790cb0c0d371e25e8de90b1a371a90bc51b1169411608690449ec303847b05011846a4042896c0ef22593f460758fd09ea306847a85041854e410266ac47319a9477e90b921885ff186c17f5159833e477a8a8c2b522a1069e0d39158a07b040c81e47d188ae1f423e7c05f0f9d493e02a924ea487112c9215239835a48e2912c1ad24494a060d9904680e303ec03840f1835a03c2902c52324093c6e15c8f1a9d7b01541ee4ebb9d7a3aec1f98d08a4ff49e4051927d8042008c93dc27301ae107a93cc0c3018a09cc01a841ea4ef0aec139507b88da))) (q (q (ReplayFast.packedGroup 6 0x30ea5fcc6750a9a4cfc61d4b498cea310487b86050b5a186496c85958be64b22190c9770cea09742a88553080e1654416837d070a26cc4d689a90cfe16bc863849f0f2a1e243c1832124ad16564bb85510aa6101c5a4854d0b2a2756285869693a719d40918f1f0a32314a2cac67504ba274c95889d5024616545f6912517f127564ea9349137d1656958867502464bcc60785951831274e4e98bfd18ae31c44f48595836e15ac933859493a719d412e8e4f13c21acc4e992558ad61f6433f86a89c9f19d409189dc969325dc33a825d0aa2154c2038b492562393c28e89f1184a317409183d51e3f127c78f4e4fa56219d47278bed24aa26d2727d2b10cea393c0918355184a4bce1ea910ba21613125a4c9770aa6101c2a68b48a4ab127c979515f893e457a5a4cb4917d72ff41aa8c7e969319d412e8e5102462d245f5912517ed2d2612e835524a925de12e855125de154c203931b2632153429f89770d0a13fc2858b49105a4ae486383d30f321d6499d838111454cee4b9897b241711e42184b49a63619cc5a48b5d12fe2c9459981b708f23e425a4c673251a1ecc59891cf0eca0f3c2624977a67620b495c90c70f2a1d845a4897707022c649058b1c92ef25cc4bb920b87aa482a99dc673268a2d744bf8b25169a06dc286933aa68b19cc9468b2316b62d2c2869344a633153498c534f92e625f4957c3d5255d4d2624f83d522b94c6620385510aa60974220931b269a4c649a4534d8ce62c645918b2112e22c941ea90c70a364a343ca87990ec21d649a5c4c502fe10d29a4c67326924c845ae53498ce64a34969851b16b54d1e1889136a68b4a344be8b5b16964cfe0db933b8ad63e4a977c3c108ce107a92ac9e524aa311495892d6a4ab49549778c78a4ab19d4946925518e9499e33a86b288832d9c4c192b116d507761348551262a110414e829f05b20b9493390a101aa06ac21281dd21b942860b490a0a43b06ac0d7921d06e5274628889d0a00b159c802531d8ace402298ac2e908820a72987c1ab02d14bfe14e829f05ca083297dc5af1ffd4bc62fa820ca3a716bc8e952eb8d0617c2639c0c3018a31ca96ac1b7124d4b1e34485f0a54b147c493529781aa0e7a537ca6f18054a560db8862905b4b1c4164c4d8ad63132941c66f0ce22d9a8a4c2b104f143d63b690eca1df4be463c50e786b2283286ec0230419435e1aa88e2a1a70d549524bff97fe0d3c5ce4f8186aa2fc27bfcbfd069e2e6a6f0c2e1054131a625780369787131425f8327097509a62af8268977b055c29e4b058d021a9a526cb4516360d3c57c499da5d62c8a398cb6721ea2d82303c2230bd50dae32a869284d3154412e840704d20dac29d873125320e141bb899d0c0e16bc4d046078c0e1e643b993390aae267a398ca4d259e1cc429d825d080e0bfc2ab9294949b1cc4942853b162609742039297251216bc30387990ee614f45828159149a25c2582cb05149b4ce486a848925291cc6586837b12f114ee96a928286d71544134825d080e0dac29d8731177a29325dfc68909fd2ef633a928d21ba310c4f58f811789293633a825d080e4a3486e8c688e6309a41b5825d149a1cc433a92fe8e6309742038730977714945dac68509fd1cc63988675176a45245e1473182b2434c39887730a7a435a526c55104d20dac12e8bbb0cea1ae229dc67516264a8c7af825d080e14ec9468bbd0bd617d42f98a4c977b14ec203825d0cea4a3448f8b1325463d7c5de85eb0bea17cc4a6835713d92ef6203825d0cea4a340918f811626101c8738bc721d22ef424490d506aa2ea229dc25d080e24845df8bb51396056486987310ee614ec2ab8c3a977f2484589825d080e439c5df89f11bc243549784de18912278c18e8f7f26712efe20381231f022f245e1930f05d2435498a8489087210945df80330046159c1e981391bc1439e2f990e69f03056429e8f8121a5439e589864b0c920ac422f8c72a1971d943c64b1388d60af4639436b84d2154412e8407252e19cc3e3876b16264a341b58b1116a605644be4b1396262d544bf81590a7931ce13c8035084927be59d89ef16812de6250851b2672432c3b74a17a63a25e24f3c35511d90c7628d892885d7040424c426984d20bac2a88f5f080e0c724f2c38506fa26e24c1c98307022ca218ec25d0aae0c724eed0f721ce1f324ecc46b0c69275e5bc91bc938b142c27f431d942e19d499d89c50cea2764639838513ce27844f289d721de19e42d784a10f2a0c743c449d993ba4bec99f851b05fe2762865c761064a13024ecd0cb13b14cfe17f89dea5f719d41c2812325f643dc3e6851b21cf196487349dda67e27744f5533f8cea0e1409192fb251a146c8758c68a67719d499d8c3b189230d44e583850f8e4b4c3b5850b0a2a46b4617834b093a46c45c2533b92524cec4ed933313e14cee33a838525f24c8628d92d2a5f310fc63750e9a672128428d90e8942f4be450b88ad26424cec28d90cb05fe2d4a99dc2ff16b14c865ab8b6521eb43d499c52f996d62d545ae93331681394633a928d1ca226ca95ace4f136943868708182a4bb1464875d0eb267145261e9812309423c7e88584c29dbf11fc7c8443f9e3e4ce2134c26908be1544175843e98db1e8c31d49cd88fe18ea21fc55704ba101c4e6843e942f2cec4f7cb4305fe) (ReplayFast.packedGroup 6 0xa460bf826704ba110433a83850b1619d47b9825d25de101c1484441880e099c12e817f0881162e5698c0b0e1a3102148c38525623024568808b0c0a1a843d986190e1e1d642f58291086a17d40f78a3c888329ec1c392b282ff099c12e92ef080e05fc2a984411832154c2c589dd0ce642ac86392b10f2a0e0c3c1895d238542ae4b2838325b127764e089ed13ba25aa78fc78324ad162e339897312aa25f41ea90c70f2a1e643c1875924ae10d41468f1e888311042a9817f04ce162c60cc97f137f259c4df89e9070607d41ea8f468b170974203858b0aa60e244c792b10706274e1a589568b1709742a9934e82ff1104133927b24fa49fc12e92ef02e204e460c817f0b16048c1c2867325de101c97092bf0a9a14fc1c48c5707aa1ecc3b284c50a162ed44e94c5795922dfc0fa83032155162e12e840702460e14339928d0f6643dc30287650cb2186426184c10a9a0f3c2d6859518ad05fe20392790ce64bbc2039113080e0e1c5418a79218e0f542a685410f2a1e6454087610eb210d4218817b02fe36fc2c584c4a227181487b928d0c3216b42ca8b6698333dcc12e92ef080e444c9578123070a19cc93f8407257e153460c83d506960e2494e8b94a57f2bb460e808b0d421ecc6b486ed0eb2060c219854d0b1e31c2957c123070a097433987b321ee1d9432c851d0981444e8899279950a0e1c95f5113a4f20e1c889527995064abc53c51138ce6181487b928d0c3216b49638b4b0a224b4a220c67304ce0974203927908824bcc8898c0326222ca2889c67322260df497f855313e14bfe946855313d9444e8898b6aa5e71104133825d080e4bcc97f93130aa626d298cc12124154c4e3399311a6220e0c2a9895aa6234a342a989b2a5ff154c4b852f38882099c12e8355080e444c2a9897ea22719cc78f837f0aa6255278fd28d0aa625f2220c26724f209742038f1f08822f646018b2918022afc4eec5af07aa431c0fa91130b8511061338f1f24f238b4339825d25de101c22089dd25c149e693c8f99083e00d413982b1057a19342a68492a5c32bcc612870d18fd3e6606b845f08d60c847cc864893bb0e040b8867304ba4bbc20389dd0a9a4b6497052f18c3216524eec40704ba0e04339928d024606dc97889d513b94bc65788c210d42022c3768182888305c43398441257e4b6630290f70c3216b42ca4f1f84ce097496c84071e3e19cc978838525e62aec5ea8bfd0e1b07d4045870ca5e71a3c0b884070a9a4b82978ca77164a2c8c1c3928ca5b3099c1aa8381080e097478f8673257e4a342a68b5aa57f19cc96c4f1f8d1e05c42c4851b257e4d341c28f1f11d549ee018803324f54b665428b6316660f5404592d78f661d6421a52bf87024a7e28d867325a50b6602780a084cf15442a982670a820dcc18b8311257e0b6494f839ea57f030406a841f0046028497f52ab8b5e4702954c1ed03e60a6c1728a3aa43b46c490e839e85b3030c06b82d9083e0a7401180a0a53f0ba4190829b053a107c0278035014203dc9788650a53b1ecc3b29310a4cf03dc05052338b7e3c648de520b8eca13128c6d1b50869449688192d097774b5c5a049bb8a6246c24bbc35513510c8622f931284cf3e142a88bbb0642099c4bb89bb1892393e1c4929e937719d412e8553080e4a342d790c7070a1e544dd8bf98f0647025ddcf850642099c4bb82e904ba15442a9840717762fe44f8838925392fe619085510aa6099c1748977080e09745dd8e4f07aa19d41c2812307121c6c8928ba106061ecc194875917f1449633a83d5070a048c3d987650a3a1312727cc2518330e241a58b7e977719d494690c7070a1e543cc87830eb230644e08b49871226261a589888643099c4bb832107122e6c1a58f8518fd0c8613389770cea09742a892ef0aa6101c19089c9070a0e2487b8605170616b430c859525550c867c2826712ee09742a8855316920c841c289ed0712263a190c675080e0c825a4cc2107120d2c5be497784ce09742a8840712ee2d245dd840704ba2d0486387950f0616bc8e08b2a977715449778553177625fc5998e4f1f0a2daa816c45f083d393e1ea86791c9e142c2888b4d095a2efa727c40725821d543af934a98a7186486a4c1987aa495c5fcc43503da02241504bbb84ba101c9924b498aa22cc459f8b491f0a2d9a5a4cb6304ba101c28e83cf257e4b424bbc2e9256619cc4bb92b116660f543d98759086a02248c682a092ef19cc5988b63064318143d986190eb2435423983cf0861099e12e855125de154c20389770cea0c842568267256e4c9c5a492b118161ecc3ac835518922eec61d83d12415099e4bb825d0aa2154c2038267105a0df41c289b31352431c1ea87950f321e0c3ac9257086a07b40f9808905420b944a14267864212b44bb826704ba15449778553080e2fe472792b10cea3c7c5dd83d9026a072c81692f3137e2f5460c83d318a53c7e9588f1f07aa449409192b4a24b19d48854f1f984a39461aa8bd497f30c84256897704ce09742a892ef0aa6101c5fc8e4f8a1614048d8923298af308428d8c1697f319d45fc8bbb07b204d40e591cf11f627745fe89e918e20f3c629c1b71b892fe65f5867521ee1ecc32c87650982048c728432192ee19d412e855125de154c2038321256e4c9c5a492b1139630bc5fc854d2552)) (q (ReplayFast.packedGroup 6 0xbbc98f417982f205c40bf817b03ba29742ab8a17070a19cc7168a8f080e19cc1c286b30fb229dc1c4843b173e1a048c4915c9c5b0e140918673080e38b48e98619070a19cc21d864d0c920bbc97d81f30be6281252eca5d02e205ec0ee817902fe155c1c281230ce618143398f5f080e29dc54c842507921f343e387610f22165430c86010cb227542604e2d95ba49745724c1995c64ce45754a778ce631d421f8c6a94bb05e450bc38516f91e6628592d282f705e41c2812302e219cc0bf84210846035c06a845f08d600d4019816902f609cc3e68f790f761d843cc864d06e60bbc1d68301065215842d5850b0982195c250869314ee07d40f78a5c8f33035406b8171214105ee0bf8423079200cc210846b08be035406b8179070a05c47af840721aa428412e817b06420b942ca870da5624cdc600417b880e0e140b8842108be11ac86a84230066035406b90a104ba4ac419082e506ae0d5451c417982e205fc203817b02f2077438685af139238b421d879923191c360bf817b02f205c40ee927d02fe05ec60c817982e23d7c20384210846117c235803300460f2409c817921aa0e24386417982e210840628423004602841dd803301aa035c339840702f24ae421180330842035406b8f5f080e428412e911282f705ec1e9851d22491e661c387990ee6155c50b4bbd977a0dca919cf1d02ae0c041b9417b82e205fc0bd923303ba49ec93ec387150549ee0bf817b246630663398407183148ce0b8920b9ebe108421180d701aa117c2358321006a00cc1e490d505de09cc0b4838906e6089c33285f0938b0f54919417b82e219cc0bf89c502f607742208604942f29fc99c8a8082f705c420384210846035c06280d50066008c1dd80a1027205e60bc825d214105e60b890c725621e6450b83810ee614f458c817902f60f546af49c582e219cc0bf8407138a07742208c198f8e1dac5a993390aae2d6a4e2c1712572108c1e38f5f166219cc5a984a11e4215c45a58689138a4b4a5dfc34f1561060e2d7867114f62cac1c38182976b0974863498f870a263a364c385024630645da462390823562130d20b0f1907de2858bbe81c70f5433991d30f5a4a34311878b0eae495c21a843103ee098407186c88ed3147c61c44e18f021da43b2867f09c149b62b5900889c3127c2b584e0a3b30c448dac68b068915262a4866ca31b180430c915d8be61922803c67322b93e661c19008969f2d848138b4e9f1319cc3d6878b2589315e5798b7f140529a663f8b7f14d131061a588c698170bbc326417f8aa205fa5cfcf85173d2fe67bb83ae96ff1a1c5c94b7d8ce6147496942f185e20b7406c49cb8d163ed24e4c6730c09170e21a91b50b85263e0458c5693130d1c5bf4287868e2e6a133c78b238505fe2a9826702fe0a1c4ba895f1392272c4bbc67512bb0e0c547428784ce05fc1438ad31816022c5a08407188219d41c1926d0f651bb61aa8e4f17c50a1e0bf8267050d10ce3c185c0850f101c14384330cea0e143768a8f1f0a3112376d2ef080e2b443768ad6886729ec5958b3f168a0e1c045867123a61ecc30c8759086617cc7c442878cde0a1c1c2895d12ee0e24547834b170525de3378385151e4bda4aec35515620e241a58a90850f19bc53d8b2b167e0e1c2d7818397f21f320bfc55304ce060c14389bf04ce05fc2a98183050e101c4bb828725de101c4ae838313122fac7c289ec93130e0c5be495d8ce625944b5895d21560df44ad854107123e641b989570fb219a4340927a92ef154c803838312ee0e244c48beb131d25de1c1897717d640b61aa89b2a00f154c1aa895b0712274a7ccc78723850a1e4aa897f12e625f41488407050e25fa60ec6650d3130264b9897d17d60a1e4b9897d07aa16bc9a785bf050e46325f5c3d50ce61ecc3e6928d0eb21e0c21a828524ad060e133818318124bbc2038beb13bb048c1c2867325de101c5da89dd1839315e33983d525ad307660e8c2518ae0e2418886871532107c1e391d8976b19cc5648aed15e60f543d98765098a130c285849d093e2ed456d4beb8d1e048c1c286731832394404587b30eb20d2c21a83d517360e245f54e51983a315c1c48e509833048c1c2867315922bb41ea87b306961d9454d84c50986142c288849d23622b6a604c673080e2ccc542838713bb022c60c418393ba05fc1338182953303147cc4183870a19cc20387b30eb2060c54c8b7d011630225c9c5f90d312df63398a8f1f0a308254cc38514ef19cc53b82911f0a2bc253bd2ef080e2b1c56586eda3a618642f985950c920f2481641838ce60e143d987590d421bb40918407069615342a08373062229dc54c8b7d1726401c04584330b1e060a53bc67314ed2a663398a8f83ea4bea53bca99151e0f5485549dd82fe4bbc133840714ee15041b9866906221c36339927d0b5e1c341ea90ab070e38b4539868125e2277293ecb6715062bfc1c386810d661f6493dd1890b2942ae2d791729f6b17cc34c4c198f661d64604c3cf086929de133854d14ee16bc38683d505220e1c540851b246529de3398a8316b60e1c99049dd9f6a1a9a386c67314f20e1c302d3230f9911061c3838114ed0a461ea85af0ce645ca0bfc26702fe0a4422086050aa6272a302c25d080e154c4af89c907064ac22c5c37d07062ac2220c55312e9) (q (ReplayFast.packedGroup 6 0x60c4ba855915f22cf409c8689066e2ce2143c0e311c625fc0bf8607050e038c398837d0aae108423587670c91181e071873102fe101c4bf85af137e2f745f38bdf0ace271430c86068937126c8de49c58c023ecc650460781c605fc7af834b06ae2dd451a85f50c0d26fe33a8f5f080e0df41aa8c37187e159c3d987c70ee63c4c78591ad1f1a30c424e89bb1711263e17282a092ff038c9838730866f128c28a83368ecf19d43d6878b0bea4bec8e181f314791cc63b385570e611d9e0718b3d02fe2cec2b38b450cf22c6c88c87310ece29ec3ccc37f20111d9e071817905ca439a398c17f01c6108c1e3934714991b2624f826787a6099a32fd18b0f1914f624f8c50888311044aa837f12e114de1be83850706256a19bc5651e161dbc3b38789066e138a21fc383064307d47a34269a68e0e7a09cc5e70be217d411340e382fe038c29e8f5f04d1038e0bf80e30a7a04e42038321087e157c29b443f8ce6278c4ed897f087e259a190c17f064214f609c80e30a7a197c45885570ab226fa351c9e71161197e071853d126e05fc458865f02f20b94986465f850e108423590d513cd14f6071817f0a7a101c364865f0e621a8c63c4731a6662974573470d87a6401a364cadf16aa31bc6318383253d1a8e339873115e60e0c97c453d82fe038c351817905d214f2351c42108be11ac86a86a28a7b038c09c855f0a791a8e203865f0d464b9c32f867326721dcc39887b306fa300a351cb7b17e5197e5aa8b6b26662d7229ed2b512fd038e7c280e284d3155c13445379ebe09a2244c7d90d4d0c867af848904d31084211846b07921652071c17f01c60a1c09c853704d214f2143c45f050d09a62ab84070842108c06b80d5064200d401982730cbe15644e0896b04d227b232fc6730cbe15641c483ad13a616ac1c187988cbf1564850453d81c6155c29b80e30272101c2ac8c0912a914de071813902fe14f424484070842108c06b80d508be11ac190803305ca435413d83650cbe1a8c29b837d0ab226e229bc6730f6614dc38646a3931e31aa32fc6730ab2428412e865f06fa4b2c4d9465fa51a40b229ec0e3027205fc24484070842108c06b80d508be11ac01990d50ab2428412e934e8a6f09743b9853d02ae428a21ac4a1200d038e09c867302fe101c07184350d92271450b85af14ee128432f93390a6e30641c1838923a61f1c5cc86a306061aba32fc5af0ee61ecc1c18389153a0c0c340865e94ef2b8c4ef838317d6157c60a4a1795e20e0c53b49c58ce6101c4e28a17266625741c48a6f86962a5a50bca1714bb0e0c5be4a1787120d2c54a4a1587aa440a4e2c9c50e620e2496f49c586960e245c746c9880e1b245ac8b612672159c3b983890fbe3e3458146c9880e1b244e289c9142a4ccc2af897a942b2d4453f851b13bb16bc8de87b90f0e1e4c2e08283218d27162af897c8d93101c210832105de0e2436485af138a4ccc99649c596a22cb428d89c48d9328541a88afe84cf099c3b184be886b038c339817f080e10d436489dd142e2afc5fd843f870610fa50bca170e621dc455b47318ce61cc250bc6730e622fda4eec4a10ce60df41aa8a770b5e474c95887c704ba1dac29b853d0d4648ca364c6c9156a2fc43b8c38313911b26203837d0ce60d545718a8f14ed10d621a93350ce61b245448b6106fe10fa364c4a10ce619e49998b5b150216bc1bf90f70f8e3c7412e876b06022ef221ac67316a22d6458f8a7f0a360dfc969426987062faa071c17f01c60ba4190842102f3077413491a881c704e40bf8435091209ec1b2840702f21b245fd8c7501c6306a364c27b0ce61b244c793390ede1dc43b987830f2e1ecc863837d04ba2f649549256931f30540718bf48d9319cc6008c6b18420df48b7417984f60d94364898f09424b8c1aa8bd10a3a05e24c7cc1117de3184071c37d01c51b26339851b0d921cc65bc843e8d933e042d78355138a2f3a21ac17f086a12262af81dc886b3d7c20384210846035c1e3843516ce2cdc5ac8b6109421cc40bc825d0a1648749434435915a146c21a85af266627145964435a6662d4a0bcc3d5097e1d8c3c587570f2e495c21a90c703da022412e829e8273285c0bc817f027219cc203848902460e14364868f071227742ab898f14ba07d43e687c71ef21dac1948303172a4ce45c84a5d880e43024c7cc7118ce101c92e46c989120e1409186731ebe101c52e85570d92277472883890696263c5cd4a5d8ce629748778673173e07d4534c7cd1ef21e0c194865b0b81297652e8c7e891319cc2038b55150a49e41c38a6e850f1224210413982e205e4416817f142e2d8c7168a99084a00d40198023041e04e454c842507761a3c0918f5f080e29a414390e90ce607d43e68dd11b9e3de43b083290cba0fc426050e98246430656f925d15cd0a1e1438bfc94d32a64860428794d20a1a716c673080e2df45798c7f131e4be4612855718f12e7e56f90e915cd2d8e0b8882d0ce6101c5aa927914df1f1c3b593390aae2d7250bc17f02e2077421180330842035c06a845f08d643548508179105a0f241e38407142e2d8c19082e5267a29ba5b1c40702fe05e40b881dd0842117c23590d5105a279c50b4a5d98ce43a46384a178ce62d545998b6309420f543e687c70f5a1d843b58757098614f40bb843482f7) (ReplayFast.packedGroup 6 0x4840f683308d570bfc18586710aa63e6435588c10d0e0e54196832f00a2049c0a7834520b2090c34c46ab8d0243dc80442ff91da0bfc2af830b11c21aac2ae88e28d5714643ae42ff8aa6239a144c55f0aa60a2417f89d50d5622642b3867106fe1acc35087c70fb21c3c3b58f8d181e07d43cd825d251a29de2b3837302ae29da7d9c6570a71303e1bf82cb21822cca355c6ab06fa3eca5eed027181d27562a9855f05120bfc3388bdd14fe2b7c1be89d497bb19c4165837f17ba304c860c47d221d2f76338837f13ab1acc3d1861b13990bfe5ee82ff13aa23b25eecbf324662c7a4eac6ab07063eca144c55f0aa62f742ae828913aa430444c49d5861619c41bf86ab0f9a1d8447e890b09420f544ea84c2a52710244464bdd8aba4a4c5ee42ff955e0bfc55d529391da43062b390c08d5719c435987d90d554a3618888c68d57159c355428985122b3c9438ade851319c41bf89050f5a1e2c8e2892084ff16bc31e827f05124b3430150c18c3643044e64bdd97e62f74943c61b24e1313e8138c4f0d57186c35547df8ee61f7c8134a7794ee14e25c5c67f0d022e2a93fc67121551d4e2b3875295f719fc3408afa9f33159c2b5891096fb19fc7cc434796fa0d1c1a9886c8c0716bc301515ba2b61cc2936c67f24d949f60d98584a4f707c4435527987a648a293bd1a50c7d47be23f91eea4e311fc8dd8c6ca2e31eb42d79170a46719d455a895d17e12d760b18b5ca43b2fc41bf8adca417130c86591c296832d545998f8b1681451e59f8b311f162d4a560c67115820e0c0fa8ffe851b0f4c28c867114fe2cb423c85930ef61e1c3aa86b324ae0a3421b4f1f87a2451c0fa855d15612ff61c1888a97a7148c34b4b2597a63cdc5fe49ff9e3e1f3221ad20b164a14641e989ff0869482e79b88e0a3a719c48e983d523861e2c3d6837f0aa6224a8e9c8f702c61cc41b981e7093a46325dac1ed1e951d7620483d524521d743b181570f2e2ed41b9518d8a32099a5ddc37d1775462e33892faa3130f54914916fa19617128b3c5030a0a11b42c1515d88f610c2160c2c103c944660628584a22f058c5e8511381aa124a87bc37f1125286e1ac8a1aa1eb0d4445c4a95952a164a877cf37111943b6257866c8fb7159c250830b0a3643b43ed8f9ca1db1d844ea84c08f4f0b2c3d34f8182421f225e8c30b16bb3da47a54a5d8ed614e24f7c51312052756090832e8ecf27545ae8b3d16a21d9c1e786730f8e10d478987910a16297434b8b5e93ab22ac329c42717a22d042048bbd08f227bc32989d51f012f4628c8bd09f170f3c23c85191f1648a254ac7810f5527f654a834913f943a635987a324e23e42873d11706e543063d08f130d55427e1bf8b28a05b186c34086a49f670bfc5dd4bbd965629ec5de8b1a9e3b0d2c4604bd189420f3c23c8f1d245210243af8bd121d93e062b390f523593cde25084090a323c761e78479097e10c43ab87629ca3128429c4e4f8cae401a716c4a122cd31c64e28b2906fe2a22633c47f0706318e164910e973314645cc4c55869628725efc51f17bd313660c8b610a322d1260cc51f0a3a2cf25c0c51d170130461aa835710e130264968519121d300e1a9888296f72dec9494c018596443a5f7cbef0a324a6a5f7cc010a3a2fba600cc2b0a2e30fa5fbc3ed0bd52fbe2878c5497d70d2c4434bd980c2019412c4bd18ace2d525dec37f151d2eee53c837f163129f653e837f16392e7e33e8f9a97370c2c5c8c12d065d2da628988a8968f15ac2b38b46950b2a141bf8b24964f2cd45ab8b69164e2a3e2048a8e941328241bf89f2971f2e3c4564b27950e0dfc5934b8f8a2a22a25c1c51712250c5e18b8319006d2df645c834910e12dde33e867b16ed2dee5bd83a30c0e0d1c4654b7b8c0e23c25bcc47f1e1d2dd61dd841e96c70d2c46142ff88120bfa59cc56521ea3c2a52ec40914b92bfe232849895cf17b42f48a9988de0fb2547c7c70ed6159c8d68a778cae402252ec61b0c0219543534a4f8bee3cda526c51f25a528d61548fae942f0e0c44c49ff86fa0e0c55d49e79e26409a4f1c0d7252d27762b38c4c93b707d40f989fe93a7159c7c649c586fa0e0c55f42698d1616dc3364183809a03d404f417f8ae2159c62a40e382fe060c07182690aba482a0eec6670cc607724dfc56712ff19e43cc476795020dfc5904731a4ee0dca376c38507062592303c355069622e2134c17f0306108c1e3842101aa035c13443c98a3e170419bcf190d250a1e0fa89fc83bb08942f841838ab6038a0bfc54f01c505ee344866c827319bc96940e3850e038c09c8b4102fe0cdc2af81dd03060e240bd8b850692293a0c1cbe3153210941e383c903050cde07181391682312472780e302722eea143c0e3027205fc21183c9084211ac7af82870b2a3122143c13901c61bb45a0418382f24caa09ccf85027105e618886870cd904e614380e302fe04e40bc8675066e060c622895d15ad0e2e1c5909e830705fc19b80e30712060a19bd317262905e609c828701c6101c88c8b45167e05e42ab8a7b167a147c4ee92d282f30ba40bc4139850e038c0bf8f5f080e108421180d708be11ac01a83c9071204e419b8c4521aa25dc56b433788be11ac86a840701ae0e2409c8183869619d45c1895d152104e686a8b3b22322d1459f86790b5e))))) (q (q (q (ReplayFast.packedGroup 6 0x61632e877105120e2444a832d065e3da40c28a8f10f6439413f892a951f0d4446142898ee219c419681ed05124bea32ec77102c619745b04a8580aa0f743b7c0350415138e81484e28cbb2e443b745398cba14e21e4c5af0cf20f223b8c7990a3e1dc43cc8a7d8ace29de3ea91bc94b346f43dc878723891dc652c87990ee2154c45583891e390f260fa83c894b31dc40b1855320ba29640fa85530f3219e41aa8bf30b5e0f2252cc7710aa622aa3ccc55d0edd1dc65c8876f0f321f6c5ae8771124127765fa837f15c527160fd8203006d1dc628d87708f33242c3cc8b5d0ede0e2448288bd0ace0d4443a832d03da3da4197917f030a1e148728f13205a24324aecf69030a0cba3cccb5d0ede19e4337895d186a2f8c56985670f3125763b7851f0ee319e4141476f82c624cc0b1877115d61dbc5b081f5070631e47c489dc8ee31dbc0b189dd0ce225743b88a8915e616bc0b1855315c612842b38389153a0c0c34091631f191dc64ae89dd0ede058c33885530ee22dac63783830ace1acc3ec83891f1a2e823b8c3890ee2058c5818b590ace3e343ec875f242e49e24aec163113a058c49b867102c627743b789c50aa629642af895d166d29663388a8f13aa07d45ac4a0387d617c24e2c9c5213d1dbe3ef8163126e058c4ee830b14063d2c0f68f6902ae38b43b7878324ae285e2af89009407058c88b892493ff0f54130925684ff186c13f49fd895e44da4fdc56712490a0e5da89cc84ff19c413f86b30f8e4bec3d187910c7a09f4301427f84fe1e8c3c3879322fe0a0c30149dd82c6243a4eac67113fd27363498f1922fd23063c3875f22fe230426047df82c624b2355d0cb24ad0bfe8c987a082c70bfc0b1892685ff0bfc0b1892885ff058c17f88950d5622b40fa918a8e1b19c47ff46ab870622b2219c5230d390f86166925122fd0a36294869c851323a41bf889482c70a24497828905fe058c2a9828d0cea247c547855f11f50a365a9856705190a260b182890712154c1f084330ce20e2435987d91242159c7c688c6886719c43e684330ace2a3c386855f117510ce21981f5112510ce2d7843287c30bfc45885530ce20bfc0b1855d0f5a1e2c1f08a8f21560f4c355470d8d661f647c646ab8abe2caa1f0d1c516750a1e0f9828682c70bfc2a981630d56159c386828d8abe15748a341638aa60a240b182ff0d0a0e24146855f07c215745c9838304121f7c2b389cd15a63e2c56449cd870643bc2d783d9158227e40f983d10be639f21f0c3890aba49a41c187df0ace0f823efc38313f90f861f08a0306922a6a1f0c38307c20e0c44d86538a3247ba1f0c9f915aa2a440f98652851b154c17f855f0eba15745a088a707c20a323aec56711551d4e3a6878c87c312848c6416387c2058c457870d8706225a355cb5307062b720b1c28907120c2c5e8832f02ae058c096891f13ba2e2c35487d90eda39448198c2c87c30a242a9857d07c20bfc2af875d0ace0e2435583830e1a038c3a981f30fbe2a4c4fd868113991f7e2b3867f139a21a23a9c5670ea62b0c54984090d0239fc4e682088ea7159c33f89cd04124a4c73f46ab8712159c57d86ab0ea6273443581f111091aae1c48afb0ace1aac07189cd04121f7a4e6d0e50bf206d434f850b1313447c35447df9cfe1024452475d942e22c2386c3890e1a0c8c3a9c7530c362a1c0f8926914311d4e57d85670d4a1f643c9860305062212386c56707121aac1c1889b0e1a2a4c329c6810ca51c3633f86528d57159c1c48afb1166194e30d86a5086b40048bf43e18aa60bfc32983e11f0a10d2329cb5507062b7a1f0c3e10c36313c3ee86b5139910d65ab838315c10f863a98383168d0bfe1858bd103120cba144c5530abe0a2417f891f0aba23ec1f0867312110f86547892e85ff487417f837f158e2bb42ae8f3715a10bfe2ae8b2517c10a262af85530d1e19c414482ff07c21c3421a86530d661eb43ec878b0ace3e343558a8f126a22c43b38a9b18ae0f440f985c48d5719c43e3876b0d421c3c3558c2316662b244c4831116fe29dc521825d13a91aae44686710aba257433886ab1779194e5dd837d0ca510d62af82ff07c219c43ae8435151e23b221ac55d086a2f2a3aec55f05120bfc1f085530e1a19c45fe875d0ca72c9c5e986528ebb2abc1c18b188e1b19c438687df0ace1d7454786b30d421f1c3ec870f0ed63e3453e8b4d171a316c1888a7716fe097452c8adb13ab07d44ea4a7d8ce249b23aec37d0eb92756163828e8fbf1c343388bbb24da2b0c3388bbb0d661f645ee895d1f0a2c9a386c5670e1a1f7c5598abd15761024785876d0d2e1dec28591968fbf19c43ef8a8f0d6649545f647df87061d765428a7d08121f7c785470d8ace19c45578bcd16fa2c621f0c5531126154c2af82ff07c21c34338837f0f5a1e2c3ae8b550ecf07d41e885c48ebb154c2af82ff07c21c342ae867106fe1eb43c5890524ae07d43b3470d98262b144bb8b2c87c319c458f8bcf17e62ad41c181f50f5a1e2c92b8f1e85ff0a24338855f06160bfc1f0855d0ace1c344ea8a8f06fe226c44786970a161d724eacf8b12151c3644688f306fe1aae25085190e190f862a989210aa6157c338855d11ee0bfc18586ab06fe1eb4482878b07c2495a355c6ab0aa6157c17f855d0d0a0c2c8e98ace9183) (ReplayFast.packedGroup 6 0x1a928f7c10d02a1307660e832ca3a716d41f485eca38f127c288930509813ffe3388f9b0caa3ffa096c12d0f91464e33586650a0545c630d87df22fd458e23d83d10c7646942df514781f207228a0c3d30a3a44b619b85c4a24316cc2f445ef8bde1a4a3cbc2e12461180e2d7878b0f2e180c2e0511f80aa304a877c67122e13bd622a844f08ba3bd285ac3a50c791c663ad8718840f081c36dd0ff1ee91b5e19c90b4824b1b6c36b81248dbb03f403081b30db9432e04282b901b141de08a92249bcb068483b4dcb8c16372a271c2e5041d04fe2718de5027d387e2d990d89bcb1a3c29744e39bca1ffa09fc0d1019a16143ff813f09c63796877880e89c71fe4031806700ca145486592011d5e387c01e8de4827f009400d81370ff2153c4218cab01a203342c2880f004a006c88f87eb0cfe1ffc28a80651d5e018c70f80671dd6136c2719201224206641aa8357027e001480b51218ffe1454890511f82e204c2889c56b0ffd42ae203860e9f3b42ac7ce8a77222542ae3ff9113215614543fc5117860a0ddc1b44f9da156432c3ff44e39f3a0ce42715113901e42ac87bc7ff21df432c65550ed87e63b82421c7ff0ad6159c42150d3875a0962865c56b0ff142ae34290ab101d430609184c4a15742ac3f547d58ace1f52855c68d21530d2c3f7509f8d1a47ca84ec06500c64176334866106891abe18086ae8d6f1adc34946038c0607b412e829aa0830ba432549e58d1647ca4c1c9e5130540ce154912c9e3f0ce482045378d0a3c7a220c53708812c4e3058b12a0530df494250098cea4a0a749c0351d254016149909c9ddf016c7774f998e021afc0358007800e0862645c07b19153e360248f8e9f1719c43594f8985ce0b5c06c4f3780a63dac0994f1f8a4a1a7278ec1ff06593c66187832e9e170dec3594adb83fe3d2a18ecadb0aea0c744854ecb85420a7c16b82789d6f229c1ab88749cff184478d85f09ce7477c6a44e6b8292376a5ddcb7d177539463318665023d1fb61aa87ec9c5b1a2c1118ae69c1b147c40145e18bc219b2704c45f0925367634585ec9b23070c1d74b5797022d5a632c2ef1712070c8724b618c4e18bc13c417f82fe2d846324cb7834a064a608c4af07952fae34690ec96833a0c6a4822f1d612cee5a08beb18222cea636d0f510e1316e1849136986718ac619864c851f097c1474c578a3e284a628c6270c21313e344932e9827021c6094c4198823adc6d182851ce53106620827d05163672620cd91050239aa61bc5eb159e3cfa61ac4ad238d2fde5678bf698670ac415b861098630ac41384c2f8c323c52616c0c1222530ae0ed82769853160c8d841a9835204540a64c23835605ba609c3bb006d2a961c183771549303e084814098070ba41504bfb85d24c2c14d42638bfe098a5fac3c708392fce335832e97e30d145f6c1af029d2e0628f8b80890703042414beb9822228a5f1c4dd19152f86285850117dd2f7e18491c68a7b345c76383f31d950f261e4853d186d2e263288b890c952f76529851914cd2f6e3458b7d0cd92f461dc8b90979f0c140f44b838a3e2e0a5e6c345179704643364bbd818603041ce4bbb8d1a4cba5dac6150c5609c25ccc127006d2e46186830f006d2df61898b7c9607033c5814b8d89e613a43364b8b95c230225c4c46509252df618a803696db118c2494b6b80ba486a5b0c56b18a12476614891c96bb124c3264ad395a623c25acc68d09620c543364b55989a0d545aa4b5797322e225aacb5317ce14645fd4b538a3a2f7a5a6c8ab0ae222a248ecc2b0ae230ca489cf99123a15c448949ef8a3227ba5a0c8b5180623c259dc35910d52cce4788b2d91960d344414b2b869e0d644364b278222044c3364b25839a064a576c47915d92c8e2b38f8a960703341ce4afb963e15c458e4aed879e146476e4aeb812a0b9c14e495d92ba0cb2569cad30a222392571c61b1ee12b46568890a95c314744474adf8a3a242a56ec5170a3a240a566c51d0a2e2b3256dc51d0a2e30ba569c51717b52b462878916959f1a242f44ac9921e143c48d4ac79c1a32dc1fb8e08958b232c561c349110513fe28290a909fd181e3039290958315640b14abd818603041cf4ab58cca1a6a247c487091e4512557c2591f82094a54ec67913992a6e34585e894bb19ec7cd49bf938a0cb24cec61b228246f24bfcaf503ea2db23efc78718d91f6e1e992528f3329743e3448b8c3624e2241c0c50b0d0f2625084a318610616245848301b1058e0b1892702c606143cc831106161d720c2c18507120f243cc81630eb90f265c8818507121e640b183c90ebb23141a588ae8793154c0b18799123e1f6c48441858f32058c0c2879902c6154c3ae8b910f32058c2a983c90ebb1d743378355150626fc5a9475d8cde2ae45918bf1070640121e4c3c90eba19bc4bf8567123d1d7656887db15b90f265f087db17e10616188830b21a626720b1c3c902c6061418588ac87931e640b1818506222d8a0b1c18507921d740b183111881058e1e48163126d0f261e4875d8f32147c2a98799030a0c2c3ae8a76879306143cc831107922faa3b8c61b08fe3dc20c2ca9b0fbe06143b8838916c52a6e3ef818506aa1dc447447df8ee21f7a549c6890cda2a3e2da92488cbb16dc10f85ec851309a401b41858ee224a40c287711159)) (q (ReplayFast.packedGroup 6 0x4c10c50678092419a9b9c06101f603629b8c335067e3f546a8536f87ee0fe46b2859d1acd413e15382ab1aba413c6ad513988ca16742c243bf877e44e29b6c065251a01ac6ab803903b2010401b83bf1abd188e07683ef07ea01cc6af8d671ad201dc6ae862326d306540cc81971aa2354c2768115029d188e225807f1eca355c31193691ac1188e2eb8622a6d33d946ab844b00fe4da49b5d1e50a7d4da61238622a6cf0a9c1548d590ba235b2039cb611aaa066c03f83ef1abe35ac03b8d5d009603b422680731eca08a41238d571ab2074c8f55365818a48be1f7922f1abd4d461d481bc82ab05546a846dd88b21b746b44743848e35aa0d1c543034635722a1c24f2479068e07c81a31e4e01b42a18d64834703e49178d5f034601246ab822b1ab2091c03a422b84564d2c3a18fb723d1167e9168d5c8347135c2cf8d5101f2068c0a7801f1e4e01b46b28543049e35722cfc4d701f2136426e8d671ad2167c831923f8aba14a25b0c3f707de321c7998d5e8a874d4417ac3f7190d0b4613e822b05a1038e13680e308d2150a15cd23305620cfc15c82f51aa114fe1f78d5e85731b8c3bc875b0dc21ddc919833f1aa20cec34581e10572030406a8195072a06940d982fd254635546b4863716c217f42d98d6d0cda11741e38625015648fc29f8d650b1e15cc26b84dd1e7e358229fc6470bce10ec29f8506a47f18dc2998567083a109c240843b1ac90bd619a923f05ea09b487181ab1faa354a91fc33507220eb41c48d55247e066489d8fb8a66b0ed499a8d5ea40701f49015363832a066c0cc8d691aa2118c2ce84ed0b094d8603e807f1ab6358c22f913ea5e7086c7aa8fcf00064bca9afc22b046635ac6ab8c8726ba41b46b2535d9ad60fdc7b28c86a6b73d6410d4b7588722dd29acc1b308c6018407e913f05863cec0438d6b0c82425a36ec453089a358c6b280870db94d5e21c8d5ea6ab151c7af4731854e01747ad86d31f5a07440eb877704f6356c312912b1eea17f41b68730a6a73c7c6a850778332065c6a88d530abe41da9a8c2a90c7208a40778247049a35646ab91e907de1bfc6af87151e660b4c1d48d5482a706bc0a9814d09da007c6b383f507f235949a7cf27190d4d361249067845a355a19ec0f900ea3cc400e801f20ce13c46b384f7269e0cf49a6534f9abe11841fd8d64a69b019c8a88f4d155d4d2e1d9845b07c941468288508a2ef17348bb5349a692349c1fb8edca6930fbc1f98d3e9813302497bc51d25ed4d1619687c909df014409944e789de139c33641b981ca06e299fc0570abe04d299ec68d0a054cee447884d0246221299bc901114a0d544704de7a286377a216d3371bce10b46b25337885e10a46b15335809601b23ebc45d0fad4cce1dd83dea5b70e0496d51218c4e4482733ce6704763402997c1ab06e54cb62d38fdaa657046c0b3532781f648ba415c3f707de34aa40dc355103520a6252817a904f20a44158379104d138e3f984e31b6d36f623e85989b0336046de482986ee0e0c41447f38102021414f44e3803a00b4271820c8fdb1fb43f95323850a0a046e651838cca19a42f34e25a20a45f26e0c22304b136de04080850539324e8c18db682ef361471281771b8132460bb8d86991b32449918c8d04fa324a991c281050a3382054c6650151340e2a6858499e333c42ff8d028a4312942908504a20b021404191049923324466f828b1a094c86256854aa63f088c17285f504a54c6e1369231053e03d405053179e9643fc028826ea62b0e1c35953138be23cfc307531187aa470a984c58f033606f2971c61b25c5489e8dd9226a60f23ac1aa88ae9fb308ec7ec530586ae4c22525c51f14952b965098b5b03e22a024edc9db15ca07bc530526ba4d610da97fc51d114d4bee1ab887aa5f30d5c43e443d887a03dc22f8494a5ef147c4834fbb9f7616fa979c6bb00d54bc6622851918e91da628e8768a5cf22d40fa8932959f17ec56752e38d020dec8014435886a446a970c5b30c2109be136826f0415180e1628602a5bf17c496b833b0cd9078e15f8fa5044e078c19652d989d63cfa96bc2bf03c9150e1e3854308494b4e1a281af179a47240a7428f86f20a3a966d10325814b2e5b188ac9d930ff47644bbb977600da962c23b047a49de93b85c4a24b0f3c8924bf5895a2fd26fbc19d032e067c6fb52bf80b2016c02f8cb8a57306740cb8cb2866f471428e83368a9315241b952b588e24a7a628c5b318a14ace31390bca5632154433834f10a135e60be81731af11976344865d23a600da957c2bf044d3ece15e82789c53088c1294dc98ace3c4c3b58fb30d4937162fc869e9b8719cc3594d8b8a4e1a720d8c1b10b0d35f66be817702e6362a6becd7d02fa38a26dccdb91ab136f66b38dbd02ea37226ddcdbb02ea37126dccdb902ea370a954cd5f07e23582946c03f25194a7e1618634a53b08cc7cc529b805e0f7294bc1e704e14a4e1fc8deea523079c7ba528d847201aa942c0c101aa12525bac45f16e949e600f9278a5070d2c4594d7b80fa01ec6bd527980660f7292bc0fb075d1c2e0cc870b1f71495603e82a504fa3eba928c0fd00e94926456856b115148ce0f082b9044d489607c81cca43b082482c921b8612014419752178022005c7ad520188ba11442c951f3a046094230ec61d0ada) (ReplayFast.packedGroup 6 0x150a2eacd5b03a2098e156826280ef01c46b0806f1aaa118c07e80771ace4da42ce84991ad641b43238d571aba08dc0378d550c8e357407586411ada0aa422d906d1aae18dc07e805f00c201a42ea8d592196356c03e827d1f5917563238d5d0c8235b48368d5701fa419a03bcd6b00e235842ea8d5d00ee03c22ead06d1aae03f42318c8b1e5208a41238d590baa419e0378d5503a6018403491e70dfe1c5481ed12f202744fc6ad4c8b80e24aa2078c3f11abd01c607880231ad63c9c01180711aba0f046b1807f0772357c6b2844b19160fec6b34c8ba6ce01bc6aa80eb26d2173c2eb8d6d1ab218e402e874f075208c480940f181e22dae6ac84f58bae35aa078c46d07da13ec6a884f509ae01bc6aa806100d22dac6b2903d028a35ac2e485cf1e9a35b41578c8b01e2354c114906701060dbc0368bdb1f4d03c623683ed09ae13ec6a88199028a480c6458d5b01e2354a81ecb6b1aca11448a18d6c96d711b41f684fb057217569ac8d6c857301bc6aa8d5103324dda034c2b9207a321c5b58d65028a01a46ac81950182113c7e08d57214e21042ea503d96d635940a2903d1ac201a46ac80d508020ff46b38d5f1ad6421c83d85cf09ae13c46b48d6d1aa2416c1578c8b2115450e2e78d6a828b03a40768144a07b2dac6b282f516d63594060922e96d735ac5b58c8700de35540348d592286357415380eb2079450e06a80c10c8e1264898c557250940f60d98d6920b640f4853c07b2115416e22c905b1ac140f60348d5900ba065405d8f4f035e354481e81ab227540f60348d59032a429a5b5c0691ab206bc0d58d511aa62dac7a7908096d735ac0d98d69035606946aa80e516d6358482d8d5300f601a46ac805d032a1afc7f68d57207a02ea82dc45d0b9e35b281ec0691ab2034c15582a720b52dae0d58d5300f606946aa80e5036635a40d78d51227635ac0348d59032a034c22c84dd1db62dac5f18f4f1aba0aac35f8d5b1fda40f46ab505b9ab6357481ec2932079191632284989d7f079c13c47d781aa030424c421f81d6039c0a2cd5500de321a034c21f0db23afc6b080690bc635b43eb81449d7f06540d781ab0366354489d8ebf1ad1087e35d905b043e321a897c2a504fa3f4282dc0691ad609141218d5d1aae3fde073928c8eeb090c6b5441f848a35aa10fc74300d306bc20f8d51190e087c0348d6707f235ac2eb8d60843f06946aa40698eea321c0728069032a3fdc10f912f0006001401f87171aae0aa41568d5d20b6356a897c06901ca087c7df908b8356354a2eac59f1ad501a611480690452107e06080748763116c6b6406980d205160d78d5080d335ac2e88d6d0bae358422d85cb0baa321c0a28069057306cc6b44145990e034c11381d90dbd01a66b084dd1ada065406a80c1066a0514371874507ee1f3c1f28d651ac601a41f983b10022005438b8d5f05520ab421c8d5d1ab6107c1c882b925bd3fde22d845d08ae35846b492d91ac51f5e11481a51aaa06ac6a9807b0e86321c8978ff70fae422a7fbc1b31ad211740d58d5300f644ec0ca80d501a6321c072912f17c63fdc6b0512f8552068a10fc3350182034c113923303b2356c6ab807d055a1f5c10f8c86a11707646ab505b9f460e548a54ff780f6322c36784d700823d668438d5e8faf06940d98d550fae35a210fc21f225d3cce0368c869e4b0ab43bacd031ad91b7e11d8d568aeb03fc82d454381d24c2229fc3f71ac1084e1fe8d5e834735ac1228d5c828f01dc29f406f9ad6051c0378d60828f051c2b4406f834635b41098d5900de11949b28d64867b2d846b242139ad6175c2e88d61034635b20a3c54300df03e403081a5028e35840d18d6d058601ba0a3c06101f246fc6ad8f251aae48f41278d5d0556074c1148213034a051c10b86fd1ff644c42fe87010eea173c6b685ff1ac6021c79f80d90bee0c747998f3f1ebe12b429984d725de084c19e855b1aa215d46a993551ad21f4c0d085310b1215ca2a1c5430ad3175c6ac454388ce118423684490b9e35b42b485431ab915a615780f91e4a355c0e9821300ba358c03f8d691aca08c407786391e66357c8a18147042e1bf438286ff0ea21d6c7fa92430ad23cd20a3c33501f2356419c908b1aa1003e006800f028d0b4631c80ef05460afc15d8d591ab64d749af8d571fe63d64168462180fa075c42091eb1aae08a41198ff7190d15d610e86df23b90c766b680c308a2116c22e84571aca35846b48d6309d6359c97084eb25de3d7c2ad85751e5e1a5c310831d18f2146462453819e62321a5e5c401190d08be19f8d508433045c5e541d583aa0aac1178218a6ff0fdc6b2537d829a35429bdc45f1aca35ac12382f482ab135c26e8154a6f33554950cb610e0d3e1e19f81451aa1340e2e88d6a89f306cc0ddcd030b0d03c61b880f100ce06cc236913f01b606ec6ae80fb190e13e4639d0111ab113e678d82e324661a2c19d85dd0cd906ee1b880f108da06cc89f81bb1ac63cfc2a38c7309f205bc3068f8683770dc4078846d036644fc06d82bb00b601fc22586d50d9606ec6b3907b09d6357c8a183ed076a103401a83978bfa09e20ddc0db00b6112c03f80bb0dea0dc40428591037606f40b883a322a64a841cb801f006616cc5ed537789ae0abc9bb8d6b20da3f7c6ab53778e023d3c19c8144a6eb))) (q (q (ReplayFast.packedGroup 6 0x119c6b485351ac5005e00b805d022f0b0c6b6405d802e017415a8d5c80bb005c02e82bf1ab1017600b80c3003e017411482331e65017610f81171ad2117402e41158576356a071c21f1082355c9ae86d11ac90176071805d0229045e019811708a2116c6b281bb1ac1045e02e821f01c6045600b81151aa601ec00c86d31f6e0aec6ad81d723cd038e00b80d7018604546a98119022e067c0cb8d691aaa01bc64380b31ac20fdc1fc936f1aca359c5b684ed0aa206c2059cf4d1ad5005e08a8d530066038c00b8d610166067c83f8d68816700ac012806901c603640a98d550e0e17846b685751aba18e422883dd01b602cc6ac81151aa601ec39841538bc235b41568152837713ec7914153822a354c0cb80b31ab2017408a8d5300f60064015802500d2038c06c80db01761ba400b8d610376358c1ee8119022e041c0198f5524060cd46ad83a106ca057c29984250c1a19b42e98d6a802f17846b683dd0056009403480e301b2036c0598d5900ba04546a9807b0032041c22d92a11aaa065c05d81531eaa43147ad86e91ad20cd400b83e50ae242bc0af41bb8bc235b422b802b004a01a407180d901b602cc6ac805d022a354c03d81170032041c2b98d61037605247b383a11ad20d940cf8fcb22b106ee2f08d6d08ae0f74015802500d2038c06c80db0166356408a8d530032041c27c81bb1ad1178608c811722ee35aa2b9c3dd0056009403480e301b2036c0598d59022a354c00c810708a613e46b48153032e4de20a9c07b1eaa0cd40a944f980ba01ec0cf8f5501760cd437483a106ca45621eec119022e35ac1ee8f4d1ac10f76015806901c602cc6ac935f1aba4dcc20640e3816635641ee80e309f23582039c0731ac9038e1ee8229016635642b980e31ab61124062805d022a354c03d801908da119c2378d691ac635b40cf85350daa1b2c3e89335081b08d464343dd816635642b980e31ab6112402e81151aa601ec00c840d1ac211b4233846f1ad2358c6b6819f0a6a17fc36a86cb07b910362f08d65003e10322f0c57301c6356c22480b31ab204546a9801908c635a40cf92028ae702cc0348145072e35942308d610ae6321c07380e51aba35541d6900d0bb70fe46b34573828a3594230806f1aaa03ac6ae8f290bd513e69af8d5d046a4d3464340e3822a354c071819f032e35a46aa846d08c60cf46b040e3803e038c233845f1ac23594206c0c509f1038e08a8d5300f6006422480b31ab2017405d86e90daa1b2c07180c5020e007c0188d63081a09e41b291591ad211b42318d611aca13e61fb9380881b358c6b6844900f6006402e86d50d961b4c3bb85fd07ba14d46b4846d08c635846b283b70c4a11ec20643dd889200cc00f8411081e0ed421383dd1abd038e2248107006211bc238846b1ac235a46b1853522b20edc0714397804a00ac03480db028a03642328d648687092464342ad822e0454019845d08a2116c6b48d651ac23d9c79140b3867e02ca0a3cb611aa902ce08c81170166358405ac5dd0bca19b2059c119022e00c411381151aa600640598743190e051c05a819f1ad2118c9bf414781ce068a071c41106ca0e5a05ac0b10e86321c6b6845b00be08a403d80b4816700c411380b30e86321a059c02b004a01a406c80db0232045c01880b11ada116c02f8227045204546a9807b003202cc05acfab007e35ac1218d56816700ac012806901b2065c6aa83f70e0d006600c80b31ad9006605a8619217a0aa46ae8019054600c407180b5055a356c30682a91aba18641a18d6100320c541a0866d096a179c27c8c871e52051c6b244f987e6357c2c0937e8737172c6b5434389ea006205ac019054600c40598d6d0552357405a80e3883e089a05ac019016635b41568d5b25460dc46a980330056009400f831706ca041c0348335067e354408f84b5016a35841cd8f5f1ad2358c8ac86e71fc63f5205ac0330056009400f8019016635b41568d5b25460c5c1b8833f023e12d41c482a91aba3dcc1498331054602d46b1842501c603149bd82fc816b00cc0158025003e00640598d6d055a356c951831706e20cfc08f84b1096a00c47888d51066a0aa46ae82a3020e01a47a88d690afa3ef42ab8d6507de3dac6af40739ad2358c1fb80728167340c00c40b18bb6178200cc2a3004a00ac01880691ab20abc15382ab1ada35746ad8019016209cc8258634816335641558d5b01620dc4019802b004a007c18b8019055e35b40188609016635a427c84b1266213f408f40b39ab20aac6ad82af1ada182c6b185fd01620dc46a98365054e35740158019004a45446aa904f1aca02e405a81070066163c29a91590dd61b2c3bc84110ae60edc26b8a991ac102c66ac82a71aba01a401582a30032009406c82ab1ab600c47ba82e721c500660128d59209e35941558d5b054e35741578d6d01560a8c083803100d211c46b48019074242cc1ce8279066a0c546aa83a30c12163c5e683430e16354200cc2af1ada11ac6b1846f1ac20edc2388d69004a413c6b282ab1ab60a9c6ae80b9016602c40838033003e00ac1b2831706e2354c29a91590dce1bac36584110bfa45546ab81d3003200fc039c073190d413e1578d6d00d21194827501d9aaa06647dc833515793f262008d669e53040c8f64c8b856e40722a1c3a3028a0eb46aa819b1f92) (ReplayFast.packedGroup 6 0x355464385d11ab2068c1088d5103a6356c10e81db033635a4276913883b70cd4153823d0752087c30c8c8503b6357c020923b202e1afc36087270d620d6c169838522e9076e153821f066a1bec6ab81db047a003c02a8c13006e358c1dc8d6108a64bca10ecd5d1aaa321c6ac82111aa2003c034814c83a7051c6ae84731ad606143838d5501fa321c2e88d59042235440d182a7047a016410f81d284230ce43d441d380fa003c0349037029a35a419a905b033640620d1c18501fa359c64385cf07f235820c2c64108ca04720a9d353190d051e6b5811f8c821194081811d892a155c24c4117866a0cfc6ac8235043504560078069211d02e627a83f31ac102ce15a83ad1ef902b60b78d52802f040c6454011990e02b405b80b9002e01cc0348011056e3ef2039c0871ac635ac22980198b9e358200bc06518e500466ae8d55190e005c6ac8019002248e46b184530bc63582008c0690892161426b82c3015a003c89d8d5300220d943d883a11e9e0cec1a086bf047a4db200ccc870b3a178c2e892931ac1005e05680b701724042008c0b70892161493084d70a6640e43d8400f80d200ac0128033016635840398d53001e112422d845908a611346b68d691ac635942a3841d24720b0c0c2400f801e35a408a80731aa602cc6b0801f004a045c6ae90611aca004411483f720be321a008c115001e35a401280731aa6045c6ae90611aca02cc6b0811d1ab2004408f80171aa2006405d8199028d045e0598d61023a35640078d69022a004408f80171aa20064012802b26be02ec0cc81d31aa9045608f811d1ab202cc6b08115058635b415a82bb1aba356c9af82d11fe63594382874522ae4d2c6b185811abd045608b80731aa6003c6b485471ac614cc08f80b31ac21f142ff8114823f003c6b4811f028a087c6b281531ab9047e0598d61002e354426c8d6709ae003c6b480250056047c0cc8d550346074e85f833c8347035c0d3411f802e354408e8d590672135c08f811d1ab2003c6b480731aa602cc6b080171aa2016c00c802503463fd47aa86ff26be08746ae81d320c2355c6b283f70685068e0078d6900e6354c012802b00d201fc6b184690a8e120c06c411f801e35a40398d5300d2035c08f807f1ac6151c2c3411f823e357408e8d59002e354402d80191fea1bfc0598d6100324d7c10d411f823a356400b8d5100b600641588d5b00fa08448ea411d857e047c64380731aa60474019801f004a00ac0188743044e0e6c5ed411f816635841fb800f1ad200440398d530166358400b8d5100b600640838033004a00ac01880691aca42fc2318d5501b2066407e8c87023e135c26c8d670b3a15fc29985471ac601fc1db86cd0d9e1d44020803f0816357c6ab84271d79047e0078d6900e6354c0598d61002e354400c81071fc201fc1f98d631abe151c2c04011804a00ac03480db028a03642318d64801f00c40078d59057e004419a8227023e087c0d1411f80e6354c0088335204a356c03e841e8023003c6ac82bf002e35440d080b31ac2137400c81071bca1b8c3a2811f202a00441f2400f89d60e5c6ae80b31ac20ad400b8d510342137400c8107023e003c80a441f802e35440d080b31ac2137400c81071fc10f763058fb2872f087c00b8d51034202cc6b084dd0032038e9af80bba18a485c1f2407387ba038c6b680bb1ab2005c6a8819d003200ac03482b7072e01cc9b99011190d01ce0718d6d01663584235847108ca01ca1eec0171aa202ec6ac83391aba0f7405d8d590166358400b8d51004a00ac034841f0892113436e80d90e0e321c3d48d54883f357410f841e87bb045c071c0bb1ab2005c6a8819d00f602cc6b0801908b613e42b98d5d01c60f746434573856a13e605d8d59002e354427c8339023d13e600b8d510176356419c80b31ac2116c20f411f8166358400b8d51020e0094015806901b6051406c8d6508c6117c6b48f511ac502ee0ab80b31ac2005c012802b006201a415f85730176089c19a8315023e12d4258841f0892116406c84831ad1107e00b8d51033a01ec00c81070e2d02ee05d8d5d02ae0afc2b980171aa2067403d80b31ac2016c00c8d031ada13e43a1845b0486321c3a78d570d764a3205dc0310176107c81540bb80f6005c6a8819d0032055c15f857300b602cc6b085751aca113405d8f4f26e115d60ab82bf0ae601ec0598d61002e354400c8025005601a4081909b01b235a42248be28ae702cc6b080171aa2041c012802b006201a406d8145043e0e5c06c8d651aba13e4231845f048a40ac6b48d63066a3d4227cce512306179c333811e816702cc5b544eb802e0ce46a843dd856a0aec6ae8d5b055b087c11992028167005c6a88339016506ee11a8d5882a70094015909a82330ce46ac40b3816611b46b480171aa211240d084611aca0514083801908ce358c03f87168167007c0a98d65269e02cc6ae821f00660fb400c81191e9e4a745b540b382a6359401983ed004a00ac03480b302061ed4645904d0639054e01983ed02a635a42758d6700e22f2a0d8cd6909d63f220a9c14500660fb425884d7002e354400c81070342113c80a807b001e354c6ac811b0169046600b8d51020e135c0a140b3856a005c6a88019020e0094015806901b2036c07f8d5503321c5c03d8d5302360474059405d88da)) (q (ReplayFast.packedGroup 6 0x16e0388d65001235840068c8709e23f22009c0731ab6017c0048d6100ce016c0378d59054e0034643821f00b201a40098ff500fe358c233913e802701cc6ad80091ac2019c034913f0dfe0034643805900b6087c02f806f1ab20a9c0048d6108ce358c03f86cd0dca08cc2368d691ca61c440388d6508de35b431c82d30746035c0398d5b00d20e7c871833506ca0dc410b8d53002601740af407380be016c0378d59054e00341568c8680e3051c0388d631ada00246b0846100d2019c039913f1ab617fc0378d5903ae017c02d82a7001a321c119800f1fe61bf43828ffb0ea21cd4132862506ca18dc24a8427081e14cc0ad80ac80e700246b0846100be019c02d806f1ab20a9c0068c870466087c0349203202501c60048d610782118402f8067001a321c02d806f1ab2087c034913f1ab63c8c03886211abe0ffc6b384f125b235440d08d6880bf017c0398d6480bf017c6b480091ac2019c228844b1ada358c0438f3a80e701a40048d6100ce01cc6b684571ac63f9c224913f063a3cfa039c05f1ad200246b0806700e63cea02fc0091ac2019c034844f08ba11546b28d6d1ac60b0c7f34009801e01a400480b700e90026007806900120cd49be800900de0462004c06f1ab2017c6b2800d190e016c11982a704363f3c35d87050e8a01dc10f83f91ace003c034806b00124d8c1f28d5509ae053c6a881a11ad2118c0d34077801e01a403ac075211e038c22984591ac601dc6b440e380b601bc6ac82a7043e038a07dc1471ad901de02f8d6508c6003464383f326de4d5c249407580b601bc6ac800d02a501be15f806e80e301dc6288b7480df019402d800d190e01a40378d651fce358c27a8d61047a01bc6b2806500b601a420380711ad2118c86580d91ab6051c6b685ff00ea118c0068c8726de126203ac1471ad6356c10f86371fd2184c6ab8243104901c60378d6500b6003c03481471ada01c415483b708a601fc10f800d190e016400780691fea1cfc3e783e51aa20cfc0aa407183b606849be406f9ad6175c037405b9aba35ac0388569001a321c11a8d5d00e2019c03480fb1aae04546ad8ff30dfa3fec03a80fd1ac6021c02d40fd81f6355c08a8d5b1aba3fcc37e8ffb00ea03f403880671ad601a420382b501b217242e786171ada17fc412407583ae0aac03e80fd00ea35946ae8071001a321c02c80d7089211b4233846f1ad2358c6b682630a8640ea08ac0751aca35746b5800d190e493c10940fb80ea35946ae807100ce0034643806901f503f603a8d651aba01c40338d6b001a321c0348229049609146ab8d5901f703ec35d8fcf03aa47a46ad8d6d08de413207dc00d190e05147f640759aba01c46b5864708c20472038cd6b00e201d4323811c80ef10e424a407580de3592038cd611ad6003464380d700ea01c481f937e80e301dc6ac8071001a321c1d68d5501ca112406b80d1019601640078069028e3ef422f904f1ada35a46b1819b00fe3fd439f86ff22ae1f3c0aa81171aa101de6b585d11ada03ec13d8075001a321c9bf844901ae034406580691f7a117c6b480771ac503ee03a80d71ad6003464382f90c8e4dfa078c00d081901de1db807707ca1cf43a08ffb1e9e03c419a81db1f0d03c681592330ba901de26e807680eb035c06880cb1ad6003464380690452092c1228d571ab201d46b691e90e0a1d141fb8d651f7a117c6b48d630f9e455c03bc1151aa101d60068c87028e4dfa038c05f1ac901be6b0805f801a0bd202dc2b501b100360068d6a8097154c0b74019801e01a419f814c801b01bc6aa805f1aa2016c0cc804b1aca051400c8229049e091c1268d5d1ab2355c9b383a90672498c38086ff1f6e3d3c37a87151f720ae4169800d08ee1b4a00cc0711ada0064025936b1ac901c603a8d5d00e235840258d65043a35649af821080e3012c6b2845100ea35749b3814500de355402f8d510332016c1d480711ad2163c15c86f70dde1ac43a7903300fa00341188d5b0e16356419a923280eb03ec03a404b8b3e051c6b6805f1aa201bc6aa80fd00ee35a422e906d1aae066402d806100d2087c9b3804b01e2091c6ac833924c61bfc9b08ff481e3051c6b6805f01fa01b40118f230bae068a025d367043e051c6b6805f1aa201bc6aa80771ad211740cc8d611e4e13740258eef1abe0ecc1f2405f83a6135c02f8d6520da051c6ab8d6d01e2359c278922d24a2415c6b08d5d048e357c1158d5881e3017c6b280fd00ee35a4117906d1aae01bc6aa806100d2163407884611e52357411b82b90dee1ac481e40f180be35946b08f27009603c215cc21f26a108be0378d55033601dc6b4405f83a601bc6aa800f00d2017c0cd81971ad2354c27d84fd1ac2188c6b1846920ee151c20e816f06de476a02fc05f0b3d074e0078069029d017e0e9936700de355402f8d61075235540a28473001e01a40a784f109f635a42d5844f10021ff47e3405f80de35543118d63001e0fbc6af80610096304c226805f028a01a41d483f51ace3d948f2814f1aae08a427984e924aa079c6ad41d380de3554007858f0b22074a108cd6100de355410e8d5926ba355c8f486ff0e2a084210ec74326d508461d4903283b7068411741d39ace40dc6b441a3857235620c2cd5b22a6354a0a3c1471aba35ac2398069030a02f405f870701fa) (q (ReplayFast.packedGroup 6 0x9a2226c0511f1d0a5e0cc81bc801f0a5c00743f9867208d47df80ab21050fd615e860b21a10fc63319264815f02bc9a483f907ea0fc469240af815e11341ff83fb1a5d113676b84011a4102be0578ed888974a54476443987aa146c96644338cde1f347cd87830caa47021b5c51f232e1dec3be87870f760dac8e0442b8d6a0412207c40f0b3110962b58fea883f1a14219440fa21a1dfa206c2ed1b210b46168836684fb0ba413e8c0283d708940f5440ba45a0eba1f2c67322c10ede0ac87988767119400843b187021f321cdc3870f990e5e28e9124815f02bc77343718b821c74156436588ca191200ac0dd007601ac35d86d90e76116476d84dd002a0f921a1c6890a090cf60d7833f1f850c763428bf50cd90c1e30d87df23850bfe17f863a85eb27bc96e890685a301f435642b98a0a043427f42ad860a0ddc194429583560e7a145cab506590a2618387ae850b14641e98bc284fb082481a820c84cb0d3445142638332405a127c5130aca3d0a117c51f08ea15b424d422b8fb21cb43b6853906d1087e10f895b06ea256210fc37f06f2265a10ec38707022ada10bc38706f62ab2109c06717a10846339910a840f34942158d2283c335d470541d78376075c52041db87860fb2010c021006204ca0ebc3cf147907560958127151d074e029908c83770f4c51e41b98bee47ea0d8c0f30149069e81690012385068e2a88425088d061622f841c8303016411982a71f5505be1ea920a82bf3bec77283fd1a9105760898c6882b70c2462d828882ab043c0b4415381e6051e02680a0828b0f442d791b68233399c11a822d19d9045e01a827104ee0af491b408f8086037c0ba808f02b90456018801f04150446136829e820b11f431d40fd8402263a07dc4a5095238b2078c2e90ca103b6315909081c7486c85840db8b6a0fa42f340bb8092083a006c00d1b4a364c13e8d9e817300cc20e40b786ae22ca057d34907fa34c2056c079054a0a047d6401980ca0062051c1031e5d01de0b08373052a064a03ac25f060e0de41b340738c321842038d2e1053618648d3406f84be3b0a034c2e1075d017e1bc8b0e80bb0dfc7c5405b84da1852025c205025e0cc2009c32d0666044402681910142156c09940118586453a007c0f5009e028c2af8ffc801b003475c82851ced003614582811cd900260d58cb6800f03b48564005888e15447af400380b60cd40088d59000e004c6a8800d190e0014001800901b6003c034805d1f46355c01f8f2500d6356c35d92330db2012c176913b20390176006800500060174004405b801a0014001800900b601766ae8105055203ea02dc0111ab2000c02d8f251ab5016e0088d59000e004c6a8800d190e002406d800f00d207840258d531f7e00e401f8d57047e0a4c10340118006003c03482ab1ab600446a9804b86e2012c8a940118026354419c80030556356c00482a71aba001c0068c8701b63efc020803f1abe355c9278d6a800f003464381bb001a321c02e80070dbd00160048707001a321c07f8d5d0a7e000c1548d6d054e178c6ac40038026354400480db001a321c00180b7002200140388706802301cc6ae800d190e08cc02f8d58800b000c0068073001204140088d631aaa01bc6b080131aa2321c02f8d59000a1aec36c8fcf1e7e135c9ba87b08023004c6a8800d08ae115400840059aaa017c6ac80131aa200346438073001204146ae800300de358406d806b00b600146af924709ae4a747a787b080bf017c0014073800602dc0098d510012036c0068c8702063594038cc7300de358422885e31ad901be0098d5100120034226845b08b2359438380119ada00446b4405f9ad6175c2e883b11ac1001e00481d90d1602fc05e800d190e003c19d83bf00bd000e00480bf017a0034643800f00063564003805d06760d0411d8d570032017e05c8d5e80bb08a4004800d190e3e946ab82391aba35ac08185d70a7e3592003c0710006356400380131aa2002406d800d190e01647d58005007e1c5c6ab833500b9001e007806900fa01fc03d8d5b1ac6354c1b8854102dd000e07880131aa2002406d800d190e0164642805f1aba01bc1d180030d761afc36080730dea1ac46aa82cf033206e43a7838700f60602001c0f10012036c0068c8700d601c4001800680e73f3c36c80131aa200240068c87001e070c36b9081030901be078806f000e01c600480131aa206646aa8707034235a40068c8707fa357c5b084011ac241ec6b3400781e2002406d800d190e01647fa8fab0dfe001a037c0131aa2002406d800d190e01f403d80af1ab6354c911870280bf004c6a8800901b6003464380ff1aaa0664808405d83b200240618775044d016e0068c870082002406d800d00d6321a00cc1d9077d004e0048013020635940e9800d190e10046b384f10a7d004e0e980131ac213c46b38d5d00323564153800d190e08cc00480db0802359402d86f51f31016e0e980131ac213ec6b484f11ace357400481011aaa066c2c682b8802700346438d5d003235640e984d7002635a427685da80270a9c0068c870466002422c801303364de2009c00901b602ea004c00f00d200246b0801300ba11b46b481a11aa2016c0a7405d80b601c46b280091ac2003464383fd1eb1016e00980711aca00246b0800d190e016c6a881a10361) (ReplayFast.packedGroup 6 0x33c066824b0fba1d0687f83a08e7316a4012801b0cca1d0419745a989ae0e6c09f85590d06009e1cd92110d36006c012813701a202fc8e687a90b52009c3be811c8e6b0fcc74d45458736444c655450f8a1e142c903839a8a1f142c1cd91090aaa1fd428787f88a430cbc2aa874287370e6c2ae85210a621f4406881790e720bbc312806700c21f7a290c5590737203c39c81790a8a0e6c84f87ef0cfa1f4417087e90fc20e1c29081ed100a45043fa87350aaa1ffa39ac51f1ffd148639c81790a8a0e6c84f87ef0cfa1f44177880b00ce018c012801b06660cb409986650f6214842b18f6f0ffd1516407839b00ce019403187eb21520fc484e868d0a8a142c282439b901e0e6c09f8735213a15142aa874e8a8b0194033868b0be218642a24735a1521faa1cdc9e5101e1f843fe87350f761f440bc873905c21fa4337839a8b53033405f85a903911f463e881790fe21ce43e88bd901a202fc2fa84988e731ce43f247f18b4e0eba3e8c7d10aaa1fc23fec5170ff11fc63e88179019a02fc2ae93428fbb05e4012801b0fe11f463ee8179004a006c3e887f1838a04ca3f6c5630ee91f763e8806700c21f743efd211015d1f760bc81c50fba473490887a88fbb05e40338063065e0ebc335866520a214b23e8c06700c248443d7c531015d1ea603380611952378c6ef83f319591ce6407802500361ebc39c87a906ae1fac3a087c88e731ebc3e887f90a621ea439c868d23fd1ebe3ee87f90f520d5c84e87af0fd51f762aa87d18ffe145433d869313ce1eda144c49f05111cd639a86928f9f08ec11a8e648f63019c031921e876f0dec1db47af80ca018c1f88bde8f530d443f740278036009c1064799831a436a3bfc77523e91de63bc87e50be605e403280610036009c68e91f902311df687281788ef305e405f806505de17e45574777813a0a823bac06700ca018c1f890fc8edb19cc8af473f8aaa14ba0bcc17913ca1cfa3a7c51d0a2e20fa0bcc7eb0fe205e41aa880e82f31cfc031806507e242740bc8b028e8b149c902813e8e87009400d87418ab204ca39fc0cf019a0e7a39ec23119c11bb63768a83070e25f2253c4a717591cee4b48385150d1cd633d867d10651cc61bc837b12d51c1e3838d4321da3ba2396c055217517b674582351a190b0633486650cd617b416091828e3b090c2f842bd8c1e185415e92968e2f0aec29c471181ae0e82385c3d122591c1e66a882b1a691c161c38f468c77180431d470393b62b920bbc17719251c06951829a8dfb056494746fb967e0f3c598417782ee05f40b98d7688bb03e41d7428f8e1e0a3a22bc37715411146228845d08ae3bca37bc249229a0eba120cee51dda0fbc77d407f8482407a03cc07900fe35fa37ac0c7220a0e72375c68d0a0a376c33584b48dd30b1c1668af48dcf19c43398c44896b2fac5dd448380f6120a259c4b5096600da372c38106f62dbc82a8a248dc7146c4c545498a921b8c4c3835113711b8e1a683591329152649f8953069e250a1e3c3c718b507866ba81e11ae610bc70b413d827a06646fb81a11c5d0b2e5388a05059628ea1d2c10b0e150c5e11d923a817343c48aa4093888225c4814826d102a204c049896d0b66016c05c80c1265e0c6418b834d127a0b9436a92310b1a105416c43178a924bb205cc971205211042d990d90c66024c1cf409780b611ac86c409392e240a4220831107260e5440985b300b6436418b846b1306451404983a525d9024e2208971205209b440a881320961b5404b80b9012648622a4c9712052110470f8619074a0c444b68b050fba1ad485a8970874b40a42208e1f0c3216cc2a489830cf20e947d04549862e4364136932f208d0c5e02d826d02f21a1c18883950a922eb4878416582ca0df41c289a882cb2c641c0897281270b8c36a8093246202fc05e841b0b1a0c5c0b290f08173031406080c30172428236fc51712311b7647783551165065e36e8197033a37d236ecca31be11b5e95c8cc3033232c236ac26d05391b4e0ff83328da31444486436f83560dbc99546cf9cd2363c1408e708c0310a430046bb86ee2562356c6ad0d751b361a588a68d9743fc3e483988d83219409188b28d7737546ec86391bad1ac645e88cb0a2222fa356d323000519161e988588327064c2a98c22854b19b41978113077d01f603e82a51fe918960818498882f105c85e4623915a146445345758aea1ee2310c47d0c7d18367a0820c8c171afc7fb4609803a4a6a2f4c9310bc311fc96d45db8c3645d22ead25911bd167e31990bc8b23056425091d1204116360fc8201006d161e06e91788b03241409188aa8aeb1d7c8bd4573921e219c09188b48a831504475456991de22041a988b28a8f091495182988897112c4944543925623bc0db88648a8321f41a988ae8a7f4c1c49945398cca19ac75f4533a59e0ddc1c289a489fb147c57e44fb870a0dec58541e78cd2199433581e725463ecc2f4416d933e25ec4cf837b161d046e08d816c89f30ddc35943b382020eca270c50f09c10d96081836481b71a2406d44f585d20a6a279c68923a5062e2358dca82a7062c0a944eb80f235ea26ec02f1d2513660308f8c890711645f14477862a2f3223ac683260511c6185895c88df007c82244698fda204222dcadd159111565958b2c88a70d2c56142698626)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b5403a8bb6948306cc894496f91920d44440491983fe0b8456d8f1d03ce0a6a368c6d112312556520895506f225ba553cb970a362e1a51dcafd0a362be2395c37b0e55264e1c2899281fb026407e4701a5164af212ac70104a926066dc8d791922389a4b2caa71475250e4b28981136524ee52f894306fe24ea4f9c9f3070a0e0c49d49f3927a0e1c4f9477d9e960c2c3be413b86de06ac09d832e96c32d8445c4b9196ea080c0fd8b6e971306bc0d9850896fb19ac18784fe96eb0cb4199812b0cbd098e7238ce304c637e256ec64f1f4617aa541cadd16220de45414b6f8cbe01941974a8b96de0dfc1ba8a8a96df2dbc1bc8a8c96d7472c45d4b6191da222c03a88cc852b0c2c7a582951ed129d6196832f09df04542774331861a0cc23f6c2531e961fb2520c38706f629d2402ca410535140e06b83ec891f0c2c17790e5100a2abc0e0848f0c5a193a0d6d15b0352140c1a1854f035a0fac2c14b4b91920d3c4774b2da506232258cc871069e21b2587c86d069621aa55cc65f153720cc1974981870e2ae239dc73b15360e1c4c04a5f870e0e044fb4a2d870e0e0c4b7422b94c628b44a7822b14bd2c2e1bd837912752c0e1a788ea954f0dd41bf8aa695ff0a84811825a95eb0f3c60f4ae787422abe0618221155d2b968c38bc495bb0ddc1c18aa6959314744844ac38c5a0fac2f54ab7964e04ca55ac3b915cd2a6e18d83830e752a4e17081c4951f034c06082f894e344d457f4a61a1ae229a52bcdb11c8605d472d49d186b2212a4e3c9d1138d290616c829c876741041d980f0890b123424280d892cb0dfc1c08964947b218447d808b112d28ee55c83791751210e1c292f4843f087c421837b070e2a7a512c54b1dc60cb4502c03513cf008c10549e58cf2400a4edc4a50a1127165ad835714c126fe52b8357169526564ca838306ee27d24d4c38f01b1267e90e8952932f3144313912120823c6a4caca0706f227ca143c2871421263e06080c50b05262e060911881ef03dc5c449718c4e19224aed2f9115d256e21c8742816302c4327491d923a328226ec02309b925661ca8953868a24fe184814f021a0cba432c51710ed20ce097883290870e0410f48418cce1774284483f8cce13dc6ce483ba0ca4392251c4a30ae20eda41ad3450042052400d4833825200da0eac3090f923dec0ea482b88ee2fc240ac56b131107562dd90b082f743fc185832d03f6080c56d815d02f61dd40ea85b302521ff20bdc15d02f5204e626834b16ad203e2dd880b895e1dd2402d105071620060e387ff85da0eba3fec30b065a080c7b490ff0ff7043c09947f98c360412115c37b13a6159c0ac822a8feb189c87d47f1834a3e9c0e447ef86f23e2a3f6c22107411fae17091f31bc11fa69198c3682f3186c0bc46338c6218cc06c44678c62478423390bc8fcb133c19747e18ce245ca3bec77d1ed11f7e1e6812121f11f760fa82ac8fa30bb416d80d88f9f12943ba4429817e185a012c025107610a42178c9885330bf414c47bb835e14223d8c2572126094a3d4c257264e094a07dc66701f51dfe129937304ad0cc601083308efb05a40aa811522011bae07a80a48037006c37544b3803612ca25ac01b0969113600d844c854b006c152458d803616321d9c01b07650bc600d82f082bb006c0ae477980362a3a3bac01b1525075600d81d482b7006c0ad40ed803603b23a7c01b1fcd0efe00d83be8e8b006c88f40178036005a008c01b00211d0e00d8bda8e73006c998465d80361972362c01b1f110e2e00d838a8cbf006c5c8448f8036123a301c01b16f917e600d8bf88b77006c4e245a98036492a2cec01b237d137600d84dc8a8b006c362452180363cea287c01b1eed036600d80d8806f006c01b443980363c421cdc5291f290a3e1ea84390caa195c32f85be8433285496042078b6639fa09fc13f22fd027604e829e82f31ad4301863c827f0a3c3c740d183fe0b84199825b1fde0eba067c18d075d03360f68121220102fe00d85ba812b006c4df4067812a1b52032c01b02562e62031c2251535018634990c3233900a6086814e804f08640a74025840e325200dc0cd0736009c014801b24120ccc1458f4b0a4e44a43ee401b80520e6c8ca80290736009400d806100c6149c2ce813724221ea42ac91cc80c73cac1cd406187361a0c014839b004e0194030802500361a6c29381370fd61fe403180670fca1f3c657832719d5019e934839a80c700a42b8854d0ff500a61cd8029004e0cb465585630f620a2c294854f0736210c655402987363e7434c839b1956158c01380d1017e01940318029004a006c03385f9093204fc9028775026e0f7c3d487f50fd61fbc40283d3064e467a033c39b1956158c3bf813e804f0e6c0678027232a1fe2013c027019e143c0f6839b00ce018c655856302f2484429086850a121ec424e832f0242151441a87f509821d8c3c585c5100915160138025019e05e400d839b1956158c90885210f620cbc2af81328a430e6c655806700c214a405791fd108505e61cd92050ff1009e013839b24d247d2013c39b1f2a4824343874502f2156401341798736482465587ed027d033e26b839b21ee15542a2839b0ef216a439c839b02f2033c34d81ed00ce169429083af0cd619a496f82c510161fd440286190fb5033e1cd86992412) (ReplayFast.packedGroup 6 0x88c3e48345021a0a249a2855925ed01d616e80a100ea38940aa817b048e2b8497b838706f2156428e899a848f0b7404e81551c4a05ec05080750aba1ac44b4855516c1055616e80a100ea0554123855917050b760aa80a1051201d416e843d14b2269221ec88f06f2234216ec89906f2236a144c55d05110b56029909882a347bc78c8150851301d40508155048d087e10f838706f2268a123c247070e0de44294247909a0dec444421f95520dec4b3415581422b0404e80a10ffa43fc1858f4b1ed20e342a781548143027417081ff043e1ddc56d868f0142034210fcadb05c21b4c0ff891905aa42640d6c6d3025e2b6c170843c813b01d4347809d048e06b41448511043e15745c582dd06fe0de428d8ba68a23142c97b830b220a129441485b50b6e20cc88084d50ab649e42dd4289835a091c03a828902c61b7c2ae82dd0a2242c43e4896503da04848bf89cd0f1a195c8b4451180ea091c0d6828902c62a2c33e8075048e06b414481630dbe157416e833712c90a26123809d00ea087c1448510835b15640d645398a3a238a0d6c1ad048e01d42aa8ae10a3a0e1c1bf89aa835b01d412381ad0ab2087a16ec2dd15620de45d142dd86fe0dd455041ad848e0274882830b051206b47a582031ed205844074289a20a0a0e5e590b0835b01d412381ad0aaa3d2c0f68943139a195c33e82671179091e56d82dc813b01d404e8283043e1b7c14482470aba2aaa141c283013a058c03a85390a2314443f6c855070e222a357c987070e2a32255c21d13610a0e03a809d0506087c36f82890956091a144c68b0612088c3e48345024e2fb2123c965048e1a4c3db87b91516087c33785af0aba1fb4144837917461abc5d242898cde2efc5598289153d1fb610f82470aba16bc34987b70f722a2c337837f06ea2efc55186af893e1abc46046df8dbe2aec1bc8baa8dbf0dfc1ba8aa88507027403a82830aaa2aaa2a3c37f07022132141c09d1582027403a81ad128614e42888b77050514e6185868b04462562288c37f07020d3c4ab41ad835a2aec1c389b4835b0dfc1c08966813b07fc56d81ad013912ae347855515a60dd4468851111a5091e33d867d16ee0dd45b8409d95b6437c12384ab013a19e403a86930f6e3c4c2a3853925fa1b7c10c8bb106ea2f5a36fcbb706ea2f922a3c67911fa242c10c8f7e8a73446c5ff4247848e07fc86642478cf22b6c03a89b308e2091c19b9126848f2b6c0ff81ad0ab6091a238c47111d906b62fa81ac848f01d456d82470a2e129e92d88d288e30e041ba89a2848f19e403a8adb136e07fc4d984711e3a129c1238bd4894f19a433286930f7e1ad43dc875507a2467423d85ef086e18641f180890be2151c8c14471a5fa26da123c38106ea266203ac07503fe3d2c03a81ff094e11c436982e105aa10f2050c1ff0da60b8416a91a301420f6484c81c50a62091a16ac04d008e151c12840a185c21b4c0ff90cd025e14e42a38fcd014109e6344866917a2197a04ec1ff0da63c74186809d2132026c1508279053d027604e877704f30b5413c443d83fe0a6c9518538848f3c74334866b0da607fc5c8812b0a7217d42a385d7048e0f2c21e80ae8a733c740ff825120463cc48d080c30a711b4633486650cd60f2c4ec85f0894f01d448c8470891f054c1d7447180ea0b7686f839884ab0f4c1e888f2835b0b9412a9023054101d603a85f5035a0b743e482ef21ca3fbc6e042dd835a01d4184868b04460d140d786f5179a17d41ce9031155d06b603a85f5035a0bbc87281a50fda0b7418584711ed21ff4253848f016317d40e480f9020202c412c46b1a1ca069416ec2ef0bea2b9a0d6c075035a17d416e41ad835a2b7a255c68f095506b62aa81ac88df145c47241ad8d1e06b45d642dd852a0b7455741d58b6e2a6a0d6cbc302721294344850b03aa0c2c0d641d58d62147c461407580ea1a2c1848223068a42c423786d1268a15640ea46d18aaa075609c83090d16088c1a281af127e142c70681d480eb2e6403a86df0da204e256acad5170d1b7e5dd8075973219e403a86df1f3501d67128b9902f619e43378f9b0f8e155428f900f15d231dc5cb807517812f16882830b21fe04a43e746f581921bd25cccb9906121a2c1118345216211bc5e2813897a30fa42f84bc5a16207b4184868b04460d140d7893f0cf2142c0ea8809086a201a0ead0b103f6038c3e4815d01c61a2c11181d50ef20fa48d892b5258d2ef64fe8bbd220a02525dec3090d16088c1a281af20622ef41ce8bc501922f2a5e6cf4b127e2f2e184868b04460d140a489fd0b752f168798f0904a12e665cc8bc502721a3c2aa845a978b2e645e1cb8302712e665cc855517772ea456fc66f0f8e403c09c851d15c22b7c45e807511a12eb66048138975344140bd4b9982722d8628f8895125209fc4934b1b906616ec1994b159d8641247584b0b8fb2446a358c66f0f8e403c1a78b6089572b4c1a786b0895319ac25584a9012928be50c8377145d28261bc8383162927d65858941070e27d24fbca0907060df44fb4afd85c2096a57cc383159b0ddc444445788ae29ec1bc8b0888af0e0c22b458b8b1629ec1bf8b1a95571a3c566837f15a526ce4d989a107022ea24d2c89706f223624b4caab134a0de44b44aab86f60e1c55549b386ea0dec4d94ad5988e)) (q (ReplayFast.packedGroup 6 0xf4c11a9212975b010c2948133006626bc1f68ee30aae168c43f8b99004a23f24e1cbad177516464f88c4917921644637476f8ede0f7a021c0430d1e14b422d89c317b62f5460fcb2104520e8c18d807f049a07ec0ff87fd04ee2c525edca8b1387010c03a89c294e30ee43cf49c394e22ffc5ed80430d1e116c29689c31a923b9473983fd1df63c8c019802323ed270e53889c317ff155c1ec49c394e2010c347845b0a5a2f6c6a48ee513860e247d28e7307fa3ac477d84610aae04740eb810304663b524e1c0430d1e14b422d8bdb1dca29c45ff855704aa270c9064bff83da038c5ff4a7180861a3c22d852d17b629c416a846c982700cc011813288db35247728e7307fa3bec24887d708da15444898efe94e32f6c021868f0a5a304c1858c1f00aa0f7c01983b902661f247d28a710f3d307e021868f0a5a116c5ed8ee51a920cbc0288133006639cc1fe8f231df5304e021868f17b6116c2968c1f01c601546094c1f83da2ffa609cd491dca0ff45f68efa97ff010c609817b00660f7c5ed8bff0085304e347845b0cf225bc4e689c3918a24244e1891497ff1a3c22d852d0f920c240bd8bbb022602d47394bf99d3a0fcc7524be381862f8a5f6c9af0fae3e9c24c4be381a607225edcbd700852f661ad90490e46343c7e791e6856b0ad494283a0852f2e641ad8ae70e4a1bcc39186d9052e3f5472683fd1c552f5e34780750bf52c567108eb106722c5215bc0d7056e2fda364d06522d5010e02186c897ab054418489a28d93116c3644a7194e217aa5e8cd490b0e36ca5e6c20b05f200d40ef80c5226a2fda5e1c4610c49005e00b8bc19e4617c25dfc3ed015d2eee1c889528d931b24487495386121a2c4a94bb795ae09845784bb18666011c7f7925700d92ac62e981db87863d240ed4043a4d22a2c0218f828bdb2ac411a85ed1d6a17fc7534b27847a08ec11a8e5e93cf08ec11a8e6307fa39824dbcce719de17fc66f48d399ca33a41f78ce28087010c4d288d2936326c467d49a59e9642c449148d38666426401190b1065a19a4332866b1e9649a423ad2d708e9216e87f87c90741010e34180430d36234c2944475935e11d2021d26900860adc42d913505f104fe46788fb027e223242dc5c70d06081442d830b0612248e4d7929e90b72adc19740438d060ad45d6804305f229d40628669061a279c23a40438d061a6c294850b03da010c87f87c90aae153442d890d11fe24c48c4892280870a4c102827b0d062eb41d68ffd065604cc4d18033021e0d141ef91550086172459340438d061a6c294850b0b46155c2a6842300862e644d2885b90b626da5d6cfa50b961f24593817a975746ac8bf49b199ea0fbc67b40919d76024439a8b9905560d8c3938f98812333ec65d8cc71a5e26c46a04043a57e2e2c36b8b1f16e22acc01283ef0086334c0488d3695b32b645d3cd1f0bfe3412222c3d9088a0a725d2c5a50a512e8e0748b99846a1cd639a83fd07ee3a5a39ac7351d452e5e6cb83fd1b292e2e64a8c9b07de325a5c3ce851d2a3a325bbcd0b1a9617fc69d4b7199e233e25b0c24d16430ccc0239098815703940de406b86c61c8c3938fcf0d7e48ec0358587015636146b78fdf1b0d2c7e6838d2d0bfe348a573cadf158d03a61b187270d7e01ac2c380e91b560fcc6d34adf87fa0fcc7094adb81be06f2378c6f10d7e1c9c1b1405380a601541994ad38b0e2b066d783fd1b512aee3f883ae9567351469c85ff1a112ac669e8d0d0bfe353a555ccb3199e42046614aa988fe26aa378cda10b0e1bc40014aa3a3be47c2550c10320d12a7e7828ec50bfe3bda54dcfc11e6204bc19942ff8c360bfa04fcfdd0ffe027a54ac92d0a26246a546c55b09212a2e7d4901f0665296624880ae8c733c0c76a86391df5294606b80c51eae4662526cfa320560cb48eb8332933f133c87f44c9a20a0c2c87f81d509911df64cf8a33071a153c3be499fa1620c241c8899e94671fc44ac41d58cd216d40ea4a2d8f9205ec3458b268d93246c3648932938f4554469c5a5075d216e4e3885b117e234c340837b1b862c2a4e3c49f1386099c46249c3893e19cc133886125c623624dbc9090c3616bc8b1855711e509861e98261238926d623c8c269367189417583ae93630aac24149af81ae402a4d5ca950c7d15fe95a92de88db11b42a8857e934b294453586c914b5268e196832f00a2073a4cdc5dd06891c463888498930f0f4c8b78f6c92d300cc09949679eae0baa264c4c90cd90b5616a833292cb19cc3d6878b07a616fc32c900692b30ebc54791288e87145c48a46afa26e1de43a1431986321aba4a1c7870ebe24fe2df89198cb2130a46dc51b0b31230658f8385135d22261a88a3290834ba4590480f8c3646723bbc5af1f751c5e1be837f11091b9e1bf89628dbf145c42d445587020df44bd443d887a115459588b888ab10f422a44ff8a6213fa369c6650d8314c45be46b1853e452415044558d1e11541a888708a231b04486443d813a181a1b6c47f182d0c661c0837f12ad0c5e43092d511d50b763308840851f146c147407b86f228b2031c5b700c500fe01f831680f301ec03c42898cde1b9a123c36d0e2d02b607080ac8303039c0c0417b86124d120aac66f149901de18c8076800f066c00340a1938e146c28a89c280eb0b7403a868b0612) (ReplayFast.packedGroup 6 0x3ff411f824b088614b422d8e211d622f4419c916c88cb1f5c1b2874f2179110e934800688531254232874f019610a221dc3f31cae38fc8448dac86bf125494287b508ca17aa14bc917052e0d7c6648d31193a346465e8d4701c20a9c241435f87ee38f470a8eeb1d9a067c78f42979d9e34fc70c8ee71c823be41538da1090509be1378cfb07fe3a6a137c40107f633d2003ca8b000d085671c90831c1d05f67838c2718962bb463d4007800e08540be8043065a3d2c332899682fb0a5c10a8043000e05f4137864b0ca218ac4ef4297875e09be00380430c4e001c174826f008508560218007052e0854858832d1e9610ea10ac2970662001c02190db075e0cb47a586431862085214bc297000e010c1af87c921fe0cbc21dc669034a221c61983a086bf0a5c003804300a204cc015803306be0694443864d217203b40e385290b990d7e17484ee852f001c02190db075e190c137c4ef21fe0cbc8a582158cd218420decd4d046a3aca0ccd0db075e190c618806e823f189c959843b0c99001e0cc8007066242c408f845b0a5a270c16a8ee510ea0f4c43e41998bf6047e00390b100860a2c60e832d1e960ccc34a85290cd619a484c801d0046047c0e381c10c6611d208fc007183a010c16a83332132013401c8023051614a42ab832d0cd219ac34a8f4b0d1e0cc485883a306360ebc95784750b9e047c318854d083a1cd45d188d3004a08b44394007800e05f6021830b21fe0144099810f04de0dca072cd29245634ca01dc041067235c2003c0071f06116c01d852d03da3524048823d075a3b52048c88310de212c43e837b1ffd0236430886710a2216433e9140807702445ea80071f06116c6a48e5d075e38840cc83a306363ff48a58db30076023408a817b1f462c5411a8eb0811b09ec102808d02ea05f472287fb1bdd0246003885a80df18443098087017d001e7968ba5075e17ec7968bd5008614a42ab858902761a3c8a58ffd07460c6c2d183d90b3616cc9708a2d0ba2173c8948195257e13ac39a80e51716334406f8297037a02441b1835f0dde0ce410a8007197d010e021806f08861d6c87288639fde0cca3adca8b088701bc021844305de17d412d444380de3d2c021806f0886307422d852d0eb520ee0eb8ee48eb70cc45fd827721624abc1d1831b17aa193e08c8b14888701bc7a5806f0eb60a2c22d8443066209dc32790b106663f741d68c41255e271c434475b974a193a302c9f50456280430289f88c9f01bc8588043075e0cb47a583330c86293433286692132008c2f889af07d9110e037804309ea091c196406f808601bc41d901e80df01bc221875b10b6010c43182ef0ffa096415f89df0c9e178c3cf49df834a04040e4848701b20e84015817a90c7218c221875b10b6010c3248a75061a082c01189cf95321e7a431c9cf00dd216e7c1852c8eb7110c03783b30085110e02185f5088517361ef80ae8887010c03784430eb60694443864d058613bc42d444390c61d6c037804303fa08144e790d50b9a171c55b90ff0885273e2d381011eae1f2c24948878b4e3fc2431cba500dd1d6e1d6806e8e4b232c4288887070e04e2222cec91d9d110e9858445053a110c05785cf21a9110e221926680df1c9402190db075e43fc1978ffd048e0dbc332875b0d3214b422d8d8110c6214c037884c8eb71c94197866506021f2402190ff06de0ebc7fe90db0c8e1d6c4e78a410b55273e2f9852c8eb714a417a869b1b02219c431885323022132392c04321ca0cac86d8a748df3395471d8da9211234aa1d9d18507651bce54c85df8bbe0f0a21dc43b1c110e9636183390d8e38620cbc19719f90abe0289078832f3a741fe8ea881bb111c0cb83a501562dc46678c8f198a009482940ab888e2e5c39280dd01561bcc37c86bd0eb6161c157835102ea27c44e789c113be0f3c2048e988d8708d4824835b0e4e1afc2c38d9907fa366a1d2c6c3199e323c65a8cc501be0e92361c197172e1b0c392ce4907fa392a361c0dd007602ac37986f91fc61d6c1578fd502ea37f47018e050d863802157ce351c6e38cc79a40e58e6a039419c8ae685570aac1578d0e852f1b5c39187250db21bcc56d8aaa81cb1cd411a8297209203740728d88845708ac5104ad1846208d456c4a5d96e208f45c349c7938e08c411a8d18938f33f411e8e9093632fe467e40159a32381c7668ed31b4608d400a491799fa3a941fb8ea88def4614174859d00220a74402844321a908ce07382331ec60b4a021c043122e2b444d886f717aa271c2968c1e938f1a64972866510023f0419649b1922e2d8437bc91717621bdc48b49a598920f3c6124917808626945d68ad101a21ff410f89c7122e297449b47358e6a26c25d6c04317ae24dc4e3d2691349270e6a48e83168208e48158ed4934b010c56889a513861a7c49b8917121621fc24f867b06a21adc7c088c6938717ec79589a5938614b4199909900460cb433286690cd63d2c85889a508e9270e29689c3138e1a643328a74938f14b44e18695138e29d4186820b00460c2c334866b0a5a248c23a49c78f92038c010820a938714b47c1852917fe081429489c3061643fc099810f138d270e29485a513852486485892f1242462447e49c38a5a04ec021869513863e941028bd5075e3ff45d68863121621fc49788c71302))) (q (q (ReplayFast.packedGroup 6 0x2e1c2c383fd0d7a37fc74381a100f90b4e14b833910ce240444e808b172d0a5e0f089c117662b2c60a819d84be05646f940b1958e2b7c05840ad9c0638dc7448e8f1b2e0674056418183023aaa077cab3004a2dc4155829701de0b4c38c8480852f2e9c68a427786723ab20f3c5ed02e7231c1a889368237246c2b88924813f17ec1218bba8027001c04f833309a6027c196800703ce156c00990b11e9645f4186827702a20e8c18d82970516069c08d8e7302e61944177902b0c9d05ce6168461110e17e208dc09f1e9642c4009832d061a09dc0f382970516001c2a7811b0ab60ccc09780a722fa2ae40a8831b02e602bc79f81a70a9e0e8c1f385cf0bae19340cb850f0afa069415b4297829e001a0f3c007013e0ccc269809f03ce0a2c0d3846d013e079c1458007034e0cb42ad84911e9642c414b80af1e7e0c34199812f0026029c2a7811b04ee05441d1831b0bae09440cb857d075a0ade1d28078852f17ec0af41e7800e027c0a7c4cf0665042e2be803b12260392058d2211971027e003809f0ab6042c87282ef1eae3f6c32880070216080c04f90e50162079c29781a70ab63d5c7ed8013014e0bbc12181fb040606940e480bd15720ee4019814f1eae153c79c8169052d02c6003810b013e43940d281c9017a12a40f3852f05de067c19580b08217001c2ad8013150a0adc04f81e70a5e069c009808f940a023c4e78648811f3c8c7394079999232f469d8c9d1a4e351c03c86d719ae14d4085808e856f001c2ad8013140a3af40f38013000e027c297855b02e6067c097820b09960a967a082458ba602ba0f3cf85013d05ce3238c2d110e0eba09fc13f11f900ee39a8b990075027e0098007013e3cac0d381e7040607ec546824502e60a946e08e2514e22ae2152c173000e079c0fd820304862eec7128ab90772004c04f855b014e05441e68f2b034e2a34122807504520e8c18d82a5065e1bc4180891b126624dc6418cbd1a62137c26d8776854b001c04f8f2b03ce01d40b981fb04862eec71281d503da0cac1528677126624e421a893682e7001c009809f1e56069c0f38a8d048a07ec101819f02520cac13982591b82389425481d5157205cc05a83ca84e72ac4057424583f608a41d1831b05b608fc125827317760ada0f3c09f1e56069c009824503ce015479583a3063617ec82c924d1776347415b41e7848a027c0098007033e04bc79583a3063617ec82c924d1a3a2eec0f382b782a22c52122c09f1e56004c003827103aa091402a85fb0416416401a82b7179909c605e80c905f1091604f800700263cac0cf812f0ab62a842fd820b20b21c1c01a85031799089e39a82311732344c29e83ef1a21027e003852f24d2004c341877c8027027c00942078ce21caa009c32d061a3d2c7658013048e0a6a009c2e70025079e432888283b715f477f41ad8a5e1a64074c6650fc9027e0038555013e001c0fe8205010e2ae41dd81ad05d203a20d6c00702e7153c2ad84211eae0eba074c2d703fa3cfc0d680e90f92153c197855b20561b4421140e985ae021c0ea8f3f035a27642678f2d0bce17ac3458fa2813f08140fe8007013e03a48c290db08720ecc2aa81a517c63d5c0e4854502020a74326824722ed03a604f80e902e506f623c847f11fd03a60038555040a07f400381ad01d23cac2fd84d30f9243fc19781e705820a74040821282e7001c2aa809f03fa001c12280e9033e05cc2ad848e82e706b479585fb033e0cac094820503fa0a74042883303aa10e435783cb2466176468e8883170618e44b740e9800e14bc1d7868317c63d5c0d28545053a1324985409f840a07f400381ad05d20a4c16b809f0aaa03a426987c9065e089c3328669156a0b02074c0071f0614bc2ad849101d2089c0b9819e834f2e0c54a4173892214bc2a781730f3d067e5f984d482e70cac379857d12262a7c0de887e81d3001c3e483090d1604a40ed80ae813f0ba400381ad0bf61a0c34d84cd1ffa001c17481ad0bf61a0c34d8527151a153c16b829303fa027c11384c9099e0eb4197811b02a215f41d1831b122603a40c08173046a08ac440887d07fa069c3614173888e00946658cd9195e05cc42b418199fe0ff474f40e99d5637a46a0803d1c35027e341869b002f133c3e44007800e2c843648006802b0e2c7ba861700220eba003c007002e005487281a5110e4a9a03ccd27193a10bc69f40438922200424a403b86c61c9c35f86c301d2161c01d4015802e001c0218015065a3d2c199825b04a2199484c85d70ba201346f08206802b001c021820303f607fc00a80418b660f7c1dd86150066167c138813321fd005600a800703fe07ec101926908b614b40218017015e3cfc020809f00f2096204fc5b30b9e174c30b8ab70db501e605782430bc63b9431c920c808316cc30a84470b3e09c404f90fe802b001c0ff81fb0406010c2d98a2d1c4a49a422d852d002e2f5419885571002029c1ec8495250a18cc224846308be118430b912b00f208a473982431362005415382150082327465e833916d501061f980411c7a3bac0cf81808663005c122c967075d005e003804305c2110c858833105aa0cb47a583330cca19a46189099004611d471282db05da0bbc934852d08b639cc057824508ca44c400b44759e7e2a6430b4443800e2f5411483a30636) (ReplayFast.packedGroup 6 0x37c12b8fe483b3452c30886430e0d042600b800705be042406a912901d243fc0288bc48213005c00384a500360bcc71282df01b206540d78215066643fc197914b0cca2e2413783c505d20cbc33490ff0666452c30a831b000e135c25c82ef21f2142c37582c5021104fe644802510ad04260f690bb00721c9434083e703b20424123813e87cf27d47cd8882878b014c109426f98a24bba10ac129025e005c16f82f31c4a03640d78007094a06cc26791930ee9006e00b82f3185a001c89490ff185a3f0c00d84cf0a61065e1378196839f271c0cb81d70429006e83e8b6d0a01005e00d8531002e0ebc5f181a5039e0e820ecc1e111760d4448041cf8036267c298401b875e06940e480bd1eae001c1f390b10f92038c184868d0036073c0a4833f094a4b4c22683c50a9e30a200dc68d068a076400d815d01690f9e1d781a517c60f9c1d0414da0d63c640a643e7875e3d5c7ed83d687b70f6c1f383ff08023b1a1f3cd1707f634421edc4451a310f5e7a590ff00a2001c328864d0b8e1a245e28ab6879729c41ef43b98aba0ece29881bc874b17ec0af436392620f4c48642b389a23cda0f2c1d70df1035e15981e4818b035c06282f886bf172427343418d1204cc0ae8ab7021a172428443318d123d7415c42bf8f3e0f6c0de4281954639ca092c12507f6341c688828119290a960128b1f1485004e0098cc0851716cc139415f89220f640af4273989e202c01b41259a2e326c1408d08821304240928c0e84af11642278d2e848f10b46f38ddc840f16cc41441db8d1215fc28441bd82be06b60d683ff07f6350a0d6cd2b08023b820cccae1113905460a8847908fe29120a8ca6508f628fa085c8830a3e21ea021d06510c5001e00380430d920cca003c043000e04ac7f78fa90ffe3cc2074d0b11e960e82021c0070ab2001c91f8f2b008502a670c86c71979029e5db8af2811f11844d94043800e157c02180070ab212442ae845b0aa60682021c043000e15742af83d88087001c2ae85590a52001c2ac855f00863194021819d014e001c2ae855905ea023a021c5f5014e07b4003855d0ab20bd42af855307460c6c05487c921fe0cbc7d281510cca19a40ed8921008602bc0cb8f3f0b9e435485d8c2b009e0e945bb40438c82191c02185f1075e0f9c99640a9814e001c2a9855d024e04ac0c683af21b6191c502820b096e0a92053c0070aba156417a855f2162029c19683330cd619940c690e525ae2d0441d40a7a162001c2ae855905ea0e8c18d832d1e960ccc0a886650cd20c3c186812b032206240c683af21ca066495782470c86191c2f88197135e3cfc93e82b6813f189c95987e918a1010e3208bc0802738741fe8e10800f001c0098a9b15160bb422e4013800e03a4009855b21ca0bbc2aa8f571fb64a9a009c0e90026001c04f81ad0086014c05391af21620cb47a5833304b6389418682130cbe30c426882db05da0f5c12b879e814f010c00380a71c4a134c3e440a781d2027c003804303f602a412c81ed00a60f340d6810b09522ae401983d7014e06f45578fd7061643fc2d484d10cee0a2c33782730e861b7c44882070b8909ce1398db28517219c4998705113906f6019830906820efa054c0e905da0b6c11f81fb0086014c04f8007037a389455c83b907ae02a212bd285085102a6054835f065e13443cf41bd81d208fc5dd404381d2027c0d68013000e010c858832d0666096c12b8e250cd60c3409782db05da2ae415f8f3f0515010e074809f037a09640fd8203002606b40038dc1155e38942548ab9057e3cfc20c841500861c1a15fc5b3079602d42f285e306164a5c30b41bd81d207ec101809f0026001c17681bd010e3cfc55c828b8832105424a8706837b03a411f81fb0406027c0d68013000e2eec71284a9157216e41e590bd0c2a1bcc1858c30835b07fc57e410b9f06027e003810b013e06b20d0c57d033e244c77c409f800e004c074810b037a16cc02981ff03f6027c7128ab909520eec0d090ff065e199415e41a18342042a139d12d1479081e1c38f44837b042c00384cd0d361994269832e833f06f4495847b11f1042e00980070216053c2ad8555092202bc79f85cf2179042e08580e9000e080c0fd809f1c4a2ae40198207033e156c2aa832b092209ca103c73f000d042e93480e9802603a4858832d0cd61994334810b25ae076e31393128217001c074810b035b134c199410b81d2042c60e80070aaa06b40d3846c821717ec0038333099e0a2a074c013000e03a408584d3065e0c3c1868745256506761d990da821703a400380130aaa0674297819f025e04a4265810b249a3142085c555230a056c085419d9f0a03a2085c2e921b62f8c3e181a501e61b541d040e98216001c0748555035a069c2a7891303b503a608580070d3203a434f410b800e042c2fd84cd1e55042e2fd819d0216001c3418f2b0992149c519410b800e06740a88013074607f410285550bf61a3c2ad85b3212a1a0c79584c90a9e3e942638ab92626173c1e58b1302160a741d780f31009042e7fe84910636042a0d0c4d3000d06760ce921d1775067618480e30f92004c00381fd0b66425426e895a8027001c2aa801281df31fc4f88bc9040e31ba056c2bf074101f6077807d06720784446885711ee0674467407d9b4201640c08b97015a)) (q (ReplayFast.packedGroup 6 0x13482c820b0bf646d441f8268809b42c40f68309000e2f2c5d4802b0102021c05e80cb093205ec2238207079a01d4422804d1e8d030e24680ad81e6111a026c731042e269a002c007002e00140a88551075e38940d2804d00360fa405681e303060ccc87f832f074219a432f80c30c5e0aec102811f227a068c5ab825b01de2f720d1c1a304b206a40d58ba08353087c09c41a3851227d411586050346195c7cd8a2314a6461c5184183800e005c0028151075e006c298906b030601442a88689035237b455b425b86a206ac12ccad114b906ae10f93290b21068e4fa822b034603bc09c41a394a6299c8c68a6c83070ebc2a8832d0352464a0a8c0051c4a013400d800707d6143c0d781ab000a0bbc174804d0036005c0c18151000e0fa41f5868905d2389416f82ef1e960cb43358669078a035c94b8c510346191c1b28bf6800b3894026801b000e0fa4002833321fe0cbc18783c50b7617ec5f683b2800b001c02683eb000a006c0ea825900a2410c4d981d504ed09667a58bed056507560ea8051065607ec13985c90bba09620eac25b0bae0942002c04d0036005c5e181d5000a0ccc1978ffd061e0f1422383c10b7609da002c017003601345e1800503ab007404080872086111a002c04d0036005c003868907d618940ea82b31ffa0144195815103fa0a2c846800485670cb41e282778bf60eca0eac0070d12006c16d82e10306075419681d304960eca0eac0071752005c0268689003619ac33483c5252e111c29881bd0b9e154489e41a9a4c21684326418b9712143a0a8c32b14e9050e062862481df147452540a39ffa028c223404d9c4a001c00d80ef065e0cb40288021009903be3698006815b43941778ba90bea06940568258816b03bc5d0404d8d12057429882b88037156c00bc00700361f2407183090d1a005c7cf91fb007b2adc4d185cb0689005e00380170922006c85887c901c6013401e80b50d1a04261848ab71346266a05ac3090d1a0f0c2528129089a18242fd80b5236a13c40de404d809a006c3e48017092217ec084404d8036005c01ed0b103da0c240038223179646d44d1820700ea212442388451e0e45c200dc017007a006c0268143000e4424342869906be0fa418587f1029f0c2c1d7895922520814063865e828749a401e404d800e442427886850d323d2c93485d715760eb402640b9833e01ae13b823b046a398a026c0071f3e0ccc84c804d00720b541d1831b092201ac4f3819f04ed01ae347849103ae05440358d24803700f40038f9f002e12440a781431f4a02e41d78be3034a05341d090ff1e6e006a07fc33910d902e60038f9f01fe0c2c87f80510266043c05c811481ff3e9400386851f3e442407f82d7040a0f642b084ad031614242bd9128831712b40d4916509da268c2a5865f08361b4207fc0071f4a1a1434c8f9f14ea19a407f85f08287053c01e80070d0a1a647cf868f002e124426b83a3063608a4125820304860f641d781a5029a1fc487f8133020e1cd4058833906ba1c8c36c8142829f00f4003801724d20cb4334866b1e961a1496f8abb06663e7c84c804d003a0cb43358f4b0d0a05f44d786c50ac20a7c2bd818b029d05f6342869901ff429407f8958829f14240d4854a82131c1c159879e807b00f47128109002e1244003814f07d207540be83d9076505f60038e2507d2075416d8ba90d120b84248824b0b92173c19683d90cd64a5c2988c090c2201d4977817d1dfa3b747608ef10bfe26920eac1d510520c3c1868b1a829f00f408480170922053c160833187b21c1a160c0070d12092c360832c829f00f47128109000e0754414830f061a2c6c011814f1f46092c32e414f9c4a001c0ea88290d12053c5be42ab991208d44c0427799d208b467d403d807a09da109c32d02320c34815403d8212293400b800705560cbc2fd82c1065e124401e80530c12084a01ed0f909e2004c0cf8deb1d5a00f46a142ab8212293400384a5002e12440978129178a0aac195914b0f9e081c04386090bf61c1c2ec88090bda1f9a155ca4d000e0cb418685fb07ce04643f3883282130aac7128109002e1244003833106660cbc10183d90cbe0fa43d743319c4a001c19e8051065607ec0ae853118120cc40af433d800e1a24196825b04a219ac2eb83af0a6241ac28242ab821209de00b82218a6230241d24109821243fc55d410984ee04241958251025e389432f8665000e0fa4110833d13b606cc0744277802e0aac13b43e787d20b0213bce25065e0ccc00384910bf60b041e290f91f4a13c468e801310da054413b42ab84de04241868017000e20cc1f485fb058109be05e80c726850426094812f000e38943e740179f0a005a00dc73501620ce4113886c802f001c00b82ef05d2006c85887c90612042453a4257861214c441a41098d1a1294157401b80360354084801705d20bbc894830b14e9085634487790be1006e08480171c4a0bcc16f800701b206bc00d81ab865e06cc29891928037006c00b82df05e60ba471280d90212001c1c581b3035608540eccbf5078209bc7a992908037005c16f82f31c4a0364084801b000e06cc0d581d9042b4c842b041d9800e0bbc17482df1c4a0bcc06c8bf51712199419680510cc20e2c0d981ab26660764512842081bf1cd405882350672334407282ab1716) (q (ReplayFast.packedGroup 6 0x186405887350672230c46488c524e222f2026c5fb0771005600280070496483c60485310abe057a009c0210156389401e801302860cac396830d0416013c2238fa30cca19a4187830b009a0f8c502914b03da0b14003822122121a6428585cf0c2e053c0da807500fa1d1c3a687870f56171449392ad002902ae01086650656389401e801302861cb400280ab0d320ee2055c0211f4619a4187830b0656389401e801302861cb4186820b009e01348a580050b9e154c89e40a78c362eaa051c5c50f0a1e34807874d0806026c23f91151251026e56a88c9126a23748c3889a812324bc44b8909118a461c46c401595de00545ce407d833e100a03ac25500ea01f423f840e80fb2bd4621407598720f3c60b404d800a1c1c2fd92eb214a070c0c94013861e199400280071722092c34c8012807b157400240219c4a00140038f4b065a2dd4335866500420fa44d7818a8043001419686650cd60ccc09581271c4a2dd47a590cd000e004c01080d702fa09e2010c005065a001c71290cd16ea0ccc09392690025006e1e883d3180d00566218ae518f9004e332866b001b0fa427f4005800a001c00687c901c6004c1d7868d061215540bd89a3096204248284013801a001400383910aaa1a3418480e30f9242c40bd8ab7134600ac1a2823f05ba047c2bb86c4801b00140068013075e071c00a86f70b4e0f5c4d74015800a004c1d781c7001a155c01e82d903da070401081e3029a38940038637232a16241d18a05150a155453a866b0cca19a4185830d06de197c8289291074226bc2a6803903b20a8c1618015110e006c1ed81970466073c09281988037006c12c8172807b001400983af0382003401e80e88043001400983af0382071c0068e25000e00840ff8887009a15543fe80ed1815013600283af03820e84161864c807b0b0c443864c8037142c8318725124201f42288ef51c460ce40c04013875a003417480050aae0bbc00d8a85140a3e8c00385550dd618dc8ca8589074629d4335866506160cac1b79291225226bc2a68195035e15e420e919318a2142c2d1813f00262b045b580ab046a0ce40f0887280271bac09f86370c86004c11a80dc8037001c002800d05d238942aa855705be0bbc8ca858907463d2c19680e9027626bc33586650cd206bc2bc8b890a9a035c948919303b20f1428586150b460a2400d821310da21bc43c872b1095006e37586370c86004c00d87251242467c4db83fd00d5006e11680dc8027075c4fa887f10da0a945cf82d2801b00140039195001a004c2ab81ff1f4a17ec00d83af1a3a07040a6855507b2075c75080ff1c21006e0038005232a003400981ff0bf63e9410281fd0aae07b41498ffd05ae15542a683d9007a006c87f813b056a06b403a401b9f4a07b4195801a807b169c2d282be8037006c0158132803700141ec8007232a17ec099810f06e60ad419881ad135e141c04890970516079a009c00d000a001c7128013075e07040a6801b21fe0cbc33586650cd20c3c828803d1f4a071c8ca89af00222b3a01ec00707d216ea00dc00500263894006832b002e01441d781c1029a001c0fd815d0d12006a009ce250026013487f803c80eb0244155808c809b001c197800d061e16ec1258fa309e5004e00680050656004c00bc55514e9004e0068051000a1554009896907bd004e0028e25001a0eb42aa824b05b62004114805106563ff47d181ed000e465426b83a30636268c0998107021e005c1c5838d0aee01343da8013027a05043708f4f0e521afc1ad8ad306723402026c6f9011a10ec64f8cdb02ea333200bc005000e3894006855500a204cc087832b1346092c16d81fb1ffa3e8c8a58557232a153415a83310a0e26bc84b828b00ea232c49b829705a60ce45b8400d800a0ccc0068557002e0ebc0a982a0802f00140068557002e0ccc7a58007232a0b9c0a3813b075a15541d185fb07b2084c0f2400d802e0cb418686650cd60ccc7a58005000e465402683af25ae3dd47ee85fb02320034434404d802e3d2c01ec3ad12b1005e002800700420b8400b40219c4a0cb4332866b06660ebc835801b83aa414200bc0050aaa0b6c00b8005000e3d2c2a6832d06020ccc090919500ea03a42bc81af2326142c05a8289014e07a446f40179e96153419686690cca19ac19985570aaa2adc01189af083a0af2002c007000a1a147cf8699002e1f2407183090079005e0028f85000e001434286991f3e442400b801b0aa20134197832d03a60084102815104e6060c1a085b51e7a028c1d78967015a418a026c017000a001c00d85512212142c7cf830106160c34026820500a6026c1998ecb053e0a84090825d05620b141738465088e101c0d488d711a243ac46a41a9835206ac92e885d06f6259448f41ab920a159c554890c8353241c42f837b06ce1cbc3b084c522f60f4c630404d800e1a14934866b25ae19a400d8f9f156e01340d1c02f07be0542026c30b0cbe09e4491833324d210548028aba803749a47cf8a75061628ca002c017000e00143e480e3009a006c8c2855b0345006e0028017000e1a3418480e30f92006c84681a302a302040a841a38d1a042412b4183a12a0a2a0a8c087017a032c08e8446809b001400b804d0ab603bc08fc30914e903be87285f50446434a026c005002e0c2407190b1000e) (ReplayFast.packedGroup 6 0xc2c78e81630b723d2c10181fb1736001c010ca4f04e614a2003c0130abe0134009830b1e3a058c0028b9b220a2e4487f90710a620084023862907b22af400384930379011e2af83d90922177c0234021802601341858b9b181214c487f90711e3a058c7a5910517220014125824d0486028c314862b0c82154c2af802107b206240c8839f24be0dcc0ca83f507b602a40cb8f1f00f1028e2e791770abe0ef452c409b955a0dd455f40958bee4b22048c7ad0422401c3c584ba811b1da4978404f870225aa023c24125022f82021c043188a0f3c1e98c2080870f441e98c0c80830e1c1bf89b8807b312c63d911d18bd009649681b711e1004e934804d061643fc8388f4b040607b478e910500260014020803d0266304c0878f6921ce06cc38481a50b56009403e80430aae15340c292b28087116c0d292850aa2023452b80471ffe046a020c04d061643fc7a5820303f63c74882803d026614b4087828b1ed100f62aa8012804b464c6f68c4f0129004e00286f5004a004c01e87fd009900f60098005009a0c2c87f82950252034c02140138026009678e830b0099004e01e80410122371401e804101220094101804f00260cbc099810f0aa200140e58c09013615f41cc90e70e12244c52b92b08137080c00981fb0515024629485310d0a2e4a020c005004a07ec101803d0082013c009832f13460244099810f022600cc02690e7018203540d987d71f821f4c5df4091851614a2009c30b0cbe045c009404f809e293c0128203007a07ec294809b000a080c048404f804a080c0fd803d0082001402780910cbe00dc197810f0a620e6487380c101aa30b47e08bbe812300cc09986ca809f0094101803d0a6202440fd804f0137197c145404f806616e4099832f21fe199402783c116f902460028025007a080c0fd804109221b2c29885b3156e024412280148123001455e8006811f067c77d407d8a8e1fb203ad2a51265011e4998b03118900f60238025040607ec55c855b00660014026830b0bea4acc313854f07822b74616803c80a7239c2b388e8809f2ed43074047804a07ec1018ab90b7210e40028047009a0c2c336854f006600f43eb8683034e14bc2ad81a0809b00141cc4047800a00941018bc50731010e2a7803d82d2439a012c0051e960e62009c6690cbe105430a400d88722ada004c2dd04e5001e7e08f31008e0cca002c007000a092402183ae800f00141998fef075e001485b8332800b00142ac800500121f240068799001a00243e480070d1a0c2407190b1002644245c99059055e13a41a240138012001c346800d01c60c24002812d211a1f2485885310026009482c82af068a13dc140402581de0022009c00700121a3400680050f920c2407190b10026082c82c82af068a13dc0ee8643019d004e0028009001a1f240c690e4801b00243e48121216207b4003868d000a04b418480e3001a437c8468013017a032c2af811d009a44248fd850b212a00f4184835f004a172c5ef849d10061fdc403918d1011009606580c9010e0204042868d068a089c5cc84ed075a00940728cd10c6a20e441e858f156500f640f8823104a27fc410401380120c240038005001a003e4fe803a801b0024003868d000a04b418480e321620cd41d1831b211a003401680850102021c05e80cb04161264114844700261a3c8fd8243001e1cd41ae87231f9e3ec40cf8eba80271a3484680bd0196126429880af002a003e346824320ea0d12006c00901c60c24003868d000a04b484687c9024e42c400782af20b2199c1a28b8d09ee3e54006400f8012038c18480070d1a0014096908d0f92049c8588b91078600348fd824b019d00362988013050100260028559000a002400682e921b606340c7829d037e0aec3a0400d9c4a0014003800f0aba00242af83d90d0a00ec0068033004612bc3ba877907d20c2c96f8c1108d600f40e18010807b1a141d78fc505ce14843dd400f9c4a003a01dcb7503fa08145b7400f80120034002855f0aba0882006c005000e2e440ff8f1d05c2034401984af219a1994007400980120034002855f1c4a0ebc00281c3004226bc0088b5c8043063487f4015879606f2006c005001a0cbc00480ce802717ec4058b90801b0c3c332866b1c4a0014003803d001a483c27f83c5011e0ee2006c03d061619a4332866b001238940028007001a17ec88483af0a1606d40df81c32522078c38889af002209e496f802300a60f8c5ba81ed009e184400a8091002611fc913801ba2e2242a009c3630b8a004c3c24015924e235c00a8447080e006c01083d3014500860538c3a803730f463b8ae904be4c9200ac01b0b8a1d4c03e400d807a0c3c332866b1c4a00140038b9124d20032009d00f0135003e93482510bae13fa004c005000e008401e801305de0bcc004832f02561dbc007920f0a620ee4140855f20f9003e0108e2500260bbc502800500120cbc03281df03a200f4095876f249a0b7c0038fa30746191c321855f0c22003c1d690710aa606242119241036613ac18d80152212065c60482b6802b135c18d853109ce1a3c39a80b100760ce406f8bd88013008400982ef000a38941958a050cbe013c004830b135d0026004850e80273894010803d1f4600140038013065e049c095801504161dbc0a181df009a44245c684e7042a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c001813d024a2cba09ec1230006029433c80070cde153c98e813c824b001c33787ad0f1609040f041238272048c1c28377024a2d244cc4125800604e4091838510be46f43e087810f7e1d2c3dc87550f0e0742091d1bd0f7204e405280070cde09a40918125166a07fc97e80231161048e13491bd0f821e043db8f130f7e1ad43dc87550cf204e4003822900060e8c337827704f60b840f185fd024648c46f0816d040602246de92750c4211f430e861f219210dc0758567059e0ed420887510e2509de8de87c10f021efc3a587b90eaa1e1c00381d1027509a600181470272001c0a0425f83ea3ffa0fdcc0309ea000c0fd42418bea1fd20eed2a502710296001868f181204e4052838903ce001c45780070006029460c81cf800e19e41c48078828f13d40fd8c028247001c0e740a5814a000c003875d06962e040cc9125117502960918007000602940a082e118321d7433c869300f21ee43df92310f0e1ad445881dd1149048e09182410246000c1a58b810271048e0038003024605048728c03034a03cc0e44123800e02960018c19027101e633786930f7205cc50a81fe8007051c858800312ba19bc052835710e6212c1c287b30f9a1d943c185551d6e0f540918078814b051c858800312ba155475b83971149000e0a38259028e42c42aa813504be473c51e80031002029212fc147216205040a390b10aaa096c12a813906422b8212dd2ff02710966170825184b2088c1284259808a3782124c38900f5091617785f51c51073e39d87970a65051e0a38189800a08ca0a3c555028d054e0038b2c828f001c0a98b2d0eba06240e78241116216bc33c81470c360bfc3c387930b7e180445241cf8312001c3ae81cf0696231c45d82910331073e0c4800702a62cb433788b10d66051a0c4c0070312050440082e1100a48c412283ae8313001c0c4834b1176073c0cc418983120b841244189800e4bfc0c4425783d64a22124c801075e48c414d8245935e1672120c34b070a214211fc34b1175066636688bc8313050409c41538312300c0ce90db02a60ccc2fa82328313066430c811b028206220ccc11b033208ca11ac22d03ad08ce95d92c3161d0666003875d04661554003875d05de193423981988467001c8de87b90aaa053c09c41998a3a1a3c33781991b1a09548d988f280bf2a9402f422b800e2a2a0c8c5b70321089e38e85fa844303bc839421f8cfe109210bc02d01021ac2109c84f06f62282101c7b90f7e10ac0ffc9731e162c1a02dc38506ee2502011d31b003e008c2a7805b0cd24c3c878405b80b6025c20e41fba1b63d5c079859c83d70e141bb89a083cf0e141bb885283cb09b486c932f0c65078e3c381e1a55622c20eed31103ba1fe459e41dd96be0a3c5a141d98c3618ea0eac9e113d61fe44f441d3a4622c420e8c51f232e11e41e892ab0ace15ac21887c50805053e8dc814e839f14741e781aa837f0d5445641bda33a457430c90aa836f145c2378355115106ce5f48355171d06b60d68359103506b64178357103906ae33786b30f72393c34941a9898a48a42c0885c83431a3c5aa4197971e0d5c0584195a61a22c203dc95500f60e1435d4191862607aa0c6c273006e19ac1f4850883170e2498541898cde27920c3ceb70a364bec60c40b7816e22020c2c51f1159060653c8379160d017e02f8a8082fb11ec21b417594fe0e1c4bc417392ea3c2c5844169870a0ddc4c2415f870a0e0c4ab415ba60a3154509415182b60d5c1a5815082b7315c1a884fc82a3147c50e414f829e0e141c1895e829f29ec1c38974824b04944b9414d8a3e2d7a0a3c679161505060a08385070621320a0c885070e213a09fc51f027704ec4b1838312f504ee1c3813a827b147c5a8413b870a2a02092c387070a29e208fd2292182284208ec7550f39046e00280d4823321f41ac88ea822f020405e8b24819f033c16541078966056a07fcb8d068902160428081017a032414c40ef800e41e2074c92508122402072c5b32625037e59980dd965631b2067c6e9180a1ba406740db800e4c5a06bc8c506a221f206ac0d506b243d206ac0071631034e28c896481a325344a58947051e2512067c2c9157d012e025832d03fa2ae2060c51f112902c643d851510ed013e61f83d51835001e93480070162013c4088282816b04bc3e740b1800e0c2411191b5035e254a053c0a713720dec5d740af8a4e3e52056c47b06d902ae6be8dbb000502a6579927f15e1029e1c08375134d028e20e8614813b43c40c381108137383409c404f800e0c24002868b044602742d98477177a20aa020c041157e010402740799232463a026c37f0f4d011e997839e807b122c49b402592660f4c4874021804a219a009c0210135001e0098559000d00861bc837f175d001e009804d220a0c2c5cd8f4b17223c740b185b9000e008430783bb078217d406d85950bd614ac03f82808043011c009804d06162e6c03c8a4f17de008478e8163220a2e44003923721fe04840028abd13c60bec24b8639169600f203cc047009a004c5cd8528808f0084003804d0026441406d8b9080430134009830b1e3a058c8828b910b723d2c10181fb173600840268f4b049a004c1858f1d02c644145c88007246e16e487f8127040607ec5cd827315620f6424887ae800f004c02691051722) (ReplayFast.packedGroup 6 0x7b40b48e0d212a19e44e6870b107905d611187ea82d30184045820103f21294347816902921de4842416984461a348da905d07220c54301818d07d2153c80d8226824b08042c6818d07d2089c08ec5512035022e003808b0342041453091bb25a1022e2ad80070d1e041499b85f5000e018426b86dd07a20dac23c851f0cf246f42b383070bde1ee43e2811c80df000c0f6868f020a022c99b406180de157c03781251526001c34793370bea001c1e881b70dba1a2c111847b0cf20c1c03086a30c320392092c1250bea1a3c2978b8302cb12441ec8255033e3b72092c55d00df001c092806f0d16053411183890fd607b42ad814f8d1e116c0a7868f08b630bc072406f824a001c3478335000607b4121824d0d1605341c4816508b601bc400839102d205ce84a863301c901be00181ed00dd059617083a3045209ec2aa816482d33ffc29992fd0a7505963478b830a5e153c489857d1d5e3b4c6a382a701ce4d6c167415f84864a8c27a406f80de3ffa0a7cfff02ca14ea092c0070ce217d436e81250aae04ee003868f036e478c082847f25b6055424d856b028904960db868f23c6000c99b81ed07a210cc8968385070219ec58e4123a3724ada050c01d034501be00380a1039e4a64192806e814305b4050851509f504160df88e881ab0014023406f8cf246f47cd86b70f720c8c32c9122808f011c2ac806f008e157496580d5047e0a3c0cc40d5a596066414788a480df157c0234035806a4372005caeb0715000693a8dbd0c42433c3fc81050ace15bc07582a9059e3ebc389800100161d447b084112191011e02380d50c0e011e023855b00de0622068c6a10e6605641b4409392920dec514406f80de001c0b4406f8126057c068806f06960492068d1bd0f72001c09c814d029d024e003815f01261a3c40940938246057c0498047000e46f40b9813901a21f5409d417385c209b46db91330716104c617861282d314740cc4093800e1a3c0af8813000e19c48de87b901260d2c8dc8172812719e40498f9a82bf155c02341538a163c52092c00711624bf400388b10cf20cdc5a1406f800e01bc5538a3b02a604941c286e31319054e33c815f02a62a449228a9680df001c33c8671237a05a47cd87bf00de05e44588385132105a60038679237a3e6c3dc815f12da4c5453941658cf246f47cd87bf02f214ca092c6790ce204e43d68aa702f204920a9c67904fe04965ca92451709048e2a88046821f110430c8e1e81a305d41c2817507062582049c169024501be4c98b00808f024c0038047000a054a023c68f0126001c00181ed01a210f42a48ff9024a1b94102830b21e209b487f810f008e0b0c037415b89560874373415382a60d3c444415394362dca092c68f0a920c641a88a5e81a300140494011a30a435486d8629038e0042049c0d1012608fa068c8a50127181c049800303da049406888b1000607b48bf918b0f0e19e458582330282054c0a6c5f503390346049800303da0344092c3851ff1034600181ed01a20494045815a824b034400181ed0cf20f4489685c50f1a1e1c2d982410eb21e8c0de814c81a3155433c800303da0f4497f912c8127213c1a58850811719e41e8851f2259008e20391ac8007049400193070006022c068802321620592011c08b2162000c068802306fa0e04049882d03564aac22a878d08f2147c3c083a70b31051658e83851359008e00180d108821c040d58841051e4adc011882d08f20514204854f118106ae00180d1072e155495b40d1824a03420bec8e106b221ca0a8c3d303550346001868f01a24cda0a3c5752379034604590b101a2051c00180d102a223a20a3c151037d04fe4e8885481a30344092d0b10115046e1ea84c281a31554068835504b5034600185390271022e00180dd00061a3c022c00716f5000e0458003023642c44ae40038116049408d90b1000601141ab88a4808b282c1c289448007046c1c48125023642c40688003028e050409f80450f461e943d587870eaa1d243c081d0808b14cc23e87f9020a188429d8619058a08dc11e90bd054244440228ce8827f42c41c4816c81a3051c08d90b1024a022c001813f13e605f41c2805b06462544068802308fa45c44a7417da16224f41bd8389140d051e08d90b1024a000c0a38248827f284c1c2894a824b055409f8357024a42c400188ac827f022c0018125216204fc0aa813c827f04fc0a8c51f086504fe001808b10f504f65978357147d0496002808b0006054409c411b8116046c119412395ee0dec4b640a587a223e2045c08b000e048c09280a516620e144de41258006001c045851f13c20e145ad40a58116001c09186ed05c2029400191bd0f7e1ad4092813d16ca25f497e837b03a622c209ec1eb070a008c0ea41258116001c09181fb0dd9048e00181dd0117048c28f81250006022c170825116c5049604581250246029428f800700062cbc5af813d02da008c45885af0c36458a09ec0070cde1ecc3ac813d01123782045c123000e000c09f81230a3e000c47c866f0f9a1e0c001808b0ece2252045c1250006048c003813f0a3e001c001866f0f661d64597885f15022d7c045813d965e0f440be41258006051c0918007000604fc091851f024a000c47c41258246147c0928003027a0914537413d8cde1eb43c58767024b)) (q (ReplayFast.packedGroup 6 0x2c621f88b081471fbc450406f8ce229a2029c06f000e028c02983090022005a051c06f0612001c008812d065a1f240f68a05022a04840288065249a41640ef80b1014630d447188e70a72051a058c679002219c41ac886906fe400c8c586190c2221fa029c06f000e00440588053027e038405b87b9237a2d4c445887100fa12940f8870d0b5a2f7a05bc671016d038600380110d1e0d642a3810b0271014e058806f0cf20c240038011025a0cb43e48a0500ca077c61a80e116a6014c53b40e186b221a443a887b06fe491205bd315111502c603780070612004419687c9022a014482c80a38d162fc2047d1b5021a2fc2037c0110ce2028c445808f14c201bc451838303ea1f343868f471ef2196c25e832880df023c008806e8147004438b808f14c214740a8408f8aaa0414047801108820552047c1050a3e023c2a988e714fa0412050c38304bd023e00883550e2e061409c40798aa6244c53b406f8272275c2c540618c66184200ac5f52241004600a8005002a1bd40088557002a00140308015216207f40f687c900a20c24003817d0cf201bc25a85ad0b821e2c3df91bd0a720d641cb887480df1a3c22d870a80c31554008c015000a005437a801500c20044096855f002a19e485881ed000e01e40be401180c2005433c868f216207b43e4805106120044037855b0266268c089808f181214c453b85632679023e0e5868f17de14ac4e6844b1cb901be03080150cf242c40f6800702fa01bc03cd2f7031901be00a800700c242c40fe81ed0f9201441848011157204a421c806f0a1602c4346822b07860efc551406f8cf227347ff934708e1018600a90b103fa1f240288061025a049c5b7855f002a1a3c18490b10f92014405f8beb17de46f43db8f130cf207f4003817d043205a408386191239018600a8679216207f43e4805102420c2403787fb21e20a2c3478bef00c23e6a037c015006b42c40fe87c900a20c2426e8ab8802b00d42ac8015011e01bc01a83890aae3adc28e8078811f155401a401580de0b840088aff006a01bc17080110aaa0ebc10085a70b4a419400a403580de023c17080a1024a00d2050c55d006b01bc04782e1030e0044037819d011e0b8405b80e102760b1434580350f7a0a4c051850b133a06542a7855b01410386008806f033a023c17080b7058a1a2c0cb91bd133a1efc0ca86b50b6618f430c90bd1e7e179a047c13d011e0384092c55f024903862ae813c811f01bc09e8011011e38a46e0804904f636dc08e822304520e8c347833517de14ac76a8eb1054e086c37f8715059e3f440708e5d031e36ca047ce291b82023c05e8fc0811f38a46e08049033a1a3c08e852f0ab6023a09ec06f027a09bc0a781879d6e061c4eb414f802238a46e08049023a00440378e2903da06741c48223027a1a2c0a7413d802201bc09e8199027619e434581ed006a1ef4051850b139a0654233854f0ab6107461790bc83330044037813d032e153c34789130afa14bc77f413d9b820ebc1c891468277156c001408f89222e0c04740a3a1f2129402a860c814316cc23380a280df1a3c59d80a102761a34347846916760044082851f044604f436e847f023a080412982c50c7e1e8c8dd806f14c1047611184f30f62180c08e858c80df15742ad806e82771a3c59d8011044606dc09d8a610a5a0f4c77287a90402287c82185b51b3904ee2aa868f16760044338810503661a2c111813d0dba14bc23f8efb0922157c09d413d8d1e2cec172912104a61a8c0f68a9c802304f42ac80110f92054c2aa813c83131a2c184817b1346044c8da85d10bae172c96f4169878e42f20afc08b0fe50046008868f167604f40af816921b607040e3838f01b2121c31690d480f319e403c81e7027105e61e392b2827b04f40028179027a0c2419681fd03da1f24028868f002219e40c48183181206340a9855f02f906364e682191215062618481290dea02d20bcc13d000a1a3c008815f027a06240bc8bef06120cb40f687c90cf2054c2af870b02f9062606380c9220a46141ce4179827a0c2419687c900a207f455c812d09b902c6058835917d104f60af80110d1e05a459d90db071e0e440da867902f2062475b8187043246f478a87c10c321e0486a8473090a04f20c4c391094a153c0c490d5020215740e441898c32173c80d81f71e2905e633c868f1676436c0da8169032e46f453b8f150f82244c30c87810a9e435475b8473090a086409ec8db027905a68c281ac82bf004434785fa824b061c8de87b90ebe1e1c75b8679043204947cd83231149054e184868b134605ec8da81130b9619b2092ceb7027a49142e0865909820c94452408b805a00741064061a24e471c2534011800e0184045812509c60284400838921b607041c780d9090e15dc60580110c32173c0af8dc70fd616342578153236104960458061024a155c1c8838f05c2071440080070aaa09641ec813503da0b640b4808701961f8c24a82470cf2450441b41698402088c06c857707d6371c3bc858d042a304431989d8824b022c050c557014104760a491b48143001c3479337072e1554530408b8bea022c030868f044605a40bc80a10fd6080409281490296163425783e91376047410a412583f2088c34691b520ba0e4418a812482f31a3c2988c0902c905a62ad808b02ea) (q (ReplayFast.packedGroup 6 0xc3388335003e156c02f81310072244c014803080bf02e402f40438b663e543438043015602c6189822501fd02ae0218f9f026a3e542d980150712004410491fb07223dd40b3806b25c218c42e7807707e243f492f855109220f6404c906f247a02ac058933b033e1b3a058cdd11ba60fbc6e740ab87b248d40558235130102661ec8209033e09540318e7a80ef13a4842406b803e47ea034c86903e62212033d33b1fb23232031c209033e0384035886880873e5429480110a16153c52883af0ab60bac0da80338afa08244898033007f067c74040338ce23e4c381403199d637ec73283f91c6100a633880a101c207cc434401f8b66174430840158062007c0198b5912b614a2008c003002249a44084011800e000c008801516fe00fc4c185590006004400a803f000e2dfc021813d062231c4172898301fa1a2c11191d90bea041408e8253035e4894014807717e100fe5bf80070712053408940158022001c00180150372260c2ac8003000e00540dc8011130631c4021813d007e24dc49c892d0c3649c42ae80b0807f0c44878803f03ca0b8c033404386ea0ddc594403f8b72058405f858d0132044200ac00724d2000c45a926900220ddc1c4800311bd0046008855924d200440038003007e000c0609269002a0e2403481b5000e22d402181ed00dd010e17086711bc20a6c044825d008643844d340438ce21ae200ad2690006004400a8007007f15542b94015a4d2030400a83890006001c33887cd1ef204fc02140158aaa0046060803f002210341c8838f002a0362021cb4517721f7456b40118022000c9348063181214c402183d900a6124476e40638abe00fa024c19f1cf500fe008800324d2001c2b98c09121e0f4c10840118a9e15742ad80c1002247ec024840b1f3e2dfc8fd83a30452000c19a83af049600fa024c0c1072200447cf8b7f0ab647ec7ca8003066a072407c83ad0afa0e8c11484cf12260124121849106c2067c3938ed11bd23aac6a086bf1fa5017e0b580270afa0d8448980a10e461b6402f832700c501262be804880c738c47ea8dfa8093244c2488361033e1c9c7688e810c16350201fc57d0922244c1b0819f0e4e39647408d410d7e00fa008c0c100220bbc345814d0bea091408280fb0092088200ac2ef000e05342fa8245020a18b403180ba8023005406080030ab600440ba81ed029d004633886b30fb2153c0038011005b19542d793290d51004633887c70f221acc3d187cd0f0600b4386801112fe2bcc0ec8aca829f462c49b40158ab603041c8854f0182000c0a884a50d1a19c411180150b66053c842805322ce142c1d781b51f2224b20a8c0150afa05fc2488053034e14bc77c414f8b660bb43e88633140505262be817f1dfd051e34386670cd620aa060c1b9018105062898f9682371aac08d40c1800603044878003000e04fe1e98125116903062aa80c0827b17545d7413b8a9e2492060c68b044604ec06085f5158613cc09e91d907260e540a4883f0efe0bc426c8104818303040018939125a19c4604847f12ca3b7c88783a917cd030609d8223094a03042fa8ac3027e0c448ec8393072a05243bf82f10d5e0124082413f8276030409ec003000e005409e89370ce2237c45a8bcf113904f62fa931f04020472060c13b000624b4338893908fe030418882070bb624da060c13b000624e4496867100061acc3d187c7201e088c23f91750c32186c49b85b3040e2d64963830107d2237c4788f0f1e1a227412e80c0827704ec00180070ce21f343e387830ec23c4c5a7892d050a243a09dc0030ce2153c0bf9215123504ce4969027123504963388f470f9a0c9c3c18761127d01661e980588227044c5448379162d044e1c183771559043623f821e8217146404841058bea370200ac68b04460052073c407167103062c68070816f19c41088327012102c65f3837d1689016623f8653237649c428c87470ef61e8c90084050b3218fc02c80e7074e066c51a40a99cf239ec1fb88d2813711fc8b8405f9b7e3f546da40539e0e26d463d402da4fe02c4054401183ea16f48e08b3680070044029802d003a017c10590b101361564001409b80a6004402f868f167602dc1c48831104e38347ff405f8022014c003805f0ab20074016820f0007155c001405f80a61a3c003846907120044413809a80a7014c00280c1020a4bfc02f805301821564082810b0022050434886710f661f343b2810d11264cec44784a100de130c18f85bd0f11043633887c7201e07d421f806f097a241442c838911a2056488b410b8a9a017a082c55500bd03860fa927a8183014c1c491bd0f72004433886b315f20302050c8a11152213c25188aa80bf014c002805f25ee02840298389237a1ee402f801101c246e453d40e1a37a1ee409c837923722c22060c88511420de409c40a180a600441c480a1159a04e202fc05f030a017c2ae80110282030428581f5087e01bc38683cd024216b426a90f90cc619ac4158223032d028e3ef806e80bf014c008805f016e46f43dc838901460e0c09c405f8ab6014c2a7801100be46f409c87c10f0203845408a7f14f2441c2b39275036a439454340e180a600441c48acc80bf014c1c4854f0022028402991bd02721f0402f837903021e045868567220e49d40da90e5141102de442835710d1) (ReplayFast.packedGroup 6 0x157c0b2401f8d0e3ed400f4055890a435431480ed0a8a44cc13e8c0304d60f7402a80c2803f018c00a827b0022007c02f856900b201ac311835300ed01ae05583530132238a02cc56900be21c403580b100b22832058c37d00e7259443a401f80c600547ca850b0712007c45680b1120e0f4c05b401f80223e54285838900e6007c4598f950a1602ae04c88a681530f4c8dd807c814b401c32c87e0803f07cc00f890d11ba0f4c1bb8f46803f007c1bb88d101330f4c8dd847f00fb1d1c962840480e721ec13d8073141a286402cc81900b22592039c87510de01a61bb896480c701740968035002901763438fb50d0e4c04039801100be15a40318f9f002215a402f806900ba043458e406986a6043447240638d0e4c040088f9f0ce2018c034837d021a28da039c07d125601f40088f950a160e2403988b303e602a41bb88dc80fb00447ca850b071201cc03e809901560292058c37711ad02967a3855b0149026633881f3046e0264055c55d02d90266887847b0ab62cba03ec6871f3e0e240088f950a1601cc04c80a9015611fc04d88b10ab616cc2a7807d0922131c2be8b47046219b419d8eaa815715740f340a99f3e19c47a3926d07a2156c47a409983e608dc03ec54f168e2aa2039cf9f0ce201cc5328a5b145e49b2039c07300fa284c51583771e8e0f442ad8a3e80fb3e7c338807d141e281c936837b0aba24f203ec01f0aba016a039cf9f0ce201cc5098a55145619fc93984f90eae1ad45858a630ab616cc51f83d1037901ce7cf807280f711fc8744073803e0c8c034c10d141d007e338801f036a0ebc162881680bb0b349248aa880673d1c25e806e80530c2485887c90256049c82c8bf0802b272c0148033002a01a4039805d11d224ac4838895059a0f4c3ed85c50f1e1c3c3cd825d0c32186c970892880bb19c403d805d113624341b1837f02150176166847f24ee18fc1e987a300ba223a03dc07b17ca01dc1e985c50f1a4c643e4407b88fe222c47182c907a649da039c069002a004443d887110ea21a428c837f12c901a60088015006600a4034812d00f6056c474892b112a0b34338827f1e2e1c34026892904ba16b4039407b802201a4096807b0a8e19c403e82c71f161cdc3d18b790a860eaa03ec54711360b3440b407b825a19c4477888b00fa11fc631406990f604b449d88710ce22204434847f180100a64e5802880af222c1a988848053004400a803300ae01a401483530e2e229c31189648053017c03b802917fa228a03bc51911c500a6338802911c501a602f89f700d201ae28c887480d319c4014887480af00540198f9f002215a417b805f041201a403b805700d501de1668353249239d423f898b1e5e39c2035c0110ad2017c451888b070611fc33888e50ad6093c8cd88e70aa22382034c01113ee004402f867100c749b443b405f90f623a41a988ac80af144c472404390aa0d4c427403383da42c4021402987a6024200fc6711dbd00560028f8500660054008820900ae007c1d7838f05f2040c014805f0abe012202fc70303e207cc5438a7b250e22c2014c011008600fa00fc05700660054008820923f63e5491e80630aa602cc014801f0bae172c19f81db09ca019c2af849100bd019e38181f1046e08ec0f98a7f0ace346a014c011002a00cc7ca850b071206d44ca8553005200fa031cf950a52015e2ae8032807f220443d809b10fd00ce7c2803f006600440628625041202cc013838900ae1544024c3d904aa012202bc011004e04d4547807b041205ac7a3838f05f203d40bb8644807f004401980c504123e7c2a780270c4a156c01f40438022009a019c033075d00e60088027026a082402180390a2209fc81740439132226c04d8894807f15f4489803e80673e1401940399b9a08f46524033802a00cc01c8f95002248f47ab8be307221514104838904ea142c00f886905d606d431a806300861b3c2a8819e808704d4104806703ea1ab450c40399f2a00cc2948011041200541c48be304ea47ec0c8923d0d0e17442eb85cb00d601dc03483891eae01ec7a383cd16b204d401c804300ae1084608803680ef04d40f8823704764cec653406b871247ec00885d10b96175c7ca8529036a142c343806300d312b496f406380f600a48c5887e808700e499f833b096900ce1c48f9f0022153c7ab82eb1f2a06d403d850b0ab600ca01cc1b101e61f2a00acf85002900c6737823d19c500a6338870326820a1a00ac3890022082400a807b0abe12440148f9f08ae0f641e9819f004e39ea014cf950712005491f807a803f00a40184015871200441048f9523f60e8c343801f02e2157c24885b3002a010c7cf806900d648b4059838f00ee0be407a8193026e00e403180b907b2075c131406b8b660e441d781c3071e18cc50180d880d3010c2d9801f0abe47ec00885d1217a01a4062833b063901a68fd85d700863e7c00f855f0922004410483af247a009c02fc3d904aa02a2021cf95247e007a018cb270e7a3372014c237045a08ec679402781c201a200fcf950b6600543438043003e02c47ca85b3002a010c00f8f9f071200448fd922d02860314618806b25c2173c03b83f121fa497c2a88098803f0e24343801f1e36051c948401f8d0e16cc0088a8f07123e54294854f018a1614013816723f648b40a182090746)))) (q (q (ReplayFast.packedGroup 6 0x3c00e80130aaa42c410287c903fa057418489a3236a1a2c08480090b360d0a006c68b003a00540088003001a005c09690b10f92049c095802903da07f40908107079224dc2af8021121d005e006800f002a000c00b893700060054487801d0f9242c40f681210aae240422d89fe802f007401a801d0612004400b8a748043046c4804017803a0c2400887c9216200ac0979058801b003c2ac801d06121a2c2d9882b044a0c2433680e3001a1f22009c00f003a0c240088016801f0074184800f002642c410281fd0f92057401081270ee90086010801d0612003c00990b1040a07f40c187c90d1a07b400a80230006268c60989372316029c39c81090a62376a010c01d0612003c02487c8801f0054001801d00261f2485881fd005a14ac5f78023024207b4007802100ca157c0bc8901004a27fc48740218396054c0108e5c805b04b402140259892317488e8c788027003c00a801d00460c240088003004a00c485887c903da28140958065249a077c61a8c5102c6004c7c5870d0fb200b2018c023004a00c400e8309002229d40f680150006010400e83090e1a16b48e44025803a004401c8015000601047c587d90265003e011801d061200540088003004a00cc09690b10f92014449c804b0612003a025c1ed20b2082c92681df186a1a341a2814b019e19c45678619058618f492990a30f461e840ab855f0d66013c6e489dc8067009400a801d00460c24008800300661f2485881ed00a207f41458883127223c449b803d07c100ce012801d061200440198031022a01443e7817a809304a405a4043861200fe26e8832804b007418480150022000c012812d21621f24093852b17de014401c803b03fa00ac083857d02fe05242e88169007a3c0201cc68b0051009600e8039216208143e48023061200540088003039600ac01f84dd009606243fd852b17de43c472e88f107524554012403fa1621a2c10281ed0f920c2405384dd00962adc8c585b3126d00e6018868b0022045400e830917e2416402880338f920072018d0b1003900ae345808e804b0c2426e868b044a20cc2958bef156e172c76a4023800a007600a80031022007200fc6710f8d007600e8015000622d200ec01f0022005459d8003003a07cc01185590ae600941c488de804b243c15683710e3e19643b280250985008e2aa801f804600ac00880151676000c01890db07120e3c1c8801d03e6243c46f8377231624dc02a801f120100c6011801500062274012843e8047004400a8b3b0056000c338802321b6153c0da83890722220c0f9892d124a237c2b383770ab615743e1890110ce05ac4c780f302b2360c2cb842f1e8d008e0158011002a000c44181f3125a22741c186710f6625dc3868773126e19642a7892500464aca015c015000600ac45a402f8ace0eda015c01d000600540f98011167600ac487802f0712237c1bb80328057000c00a801d03e600ac0088b3b0712237c1bb803101463d1a018c003002a004459d838911be246c2ae867110ce128c09d402b802a000c45a802b000600540088b3b0a16243c1c4806911bd00ae2aa8015005614c2017c003002a004459d867103e6243c1c488df06ee024403783d5142e15ca015c50b002a000c297801d125a24e40158011002a2cec00188b504f611fc00a80030ce207cc406809b126e0e2410388df06020ddc7a186a11f2245d4887870d0ade15b439980eb0c3e16c4168402b8006005400e892d0ce222d449c8c671139007600a80110006220a00ac015003a001437a401d802a004400e802f0d0e00fc015869b0d32149c1ef87f700720f4c2f9808b017a007403680c9010a0bf402b8831006100e6015854d00561a1c34d80150ab200fc293806b0fed00ae01f8011002a022c05e801d00da031c040802b0106017409b8039039a045c02181770476322201ccf8500ba00fc00a80bd0022007403680490aa6057c84a82710071012600a80110712022c0249095042d012600a808700ba007401783df010202f40658499088e004401f808b00da031c138858300ce012201fc01500221f9a00ac0150a9a0054008805b002a465401f805f0d0e1a6c293850b0126156403b804312ca210c1c0814502461c0457d82670cfe1f64352810f1059024e00a803f00be156403540778942127c488406b8d0e1a6c285896507121a1c34d85270a160f4c0d487630f1617140f9821280bf0054343869b0a4e4654338806b0712156402f406b914e0d4c4714063914e261c454405f920a234442c84a3120500fe00a8011007e016e3e4855900b31a1c34d852703121a6201fc0150ab20054343869b0022149c285867100b200fc43a83d3023e1d841d8887080b30054343869b0a4e142c8ca8011071219c402c867112ca016c0498a0f127a128c50340599492251c52384a3144d00fe021884a803f0f54092401b83e6261a00ac9cb003e005485881fd040a0c2402c828b0f92018c00d86870d32241c0908011007e3cb202cc01f0f92018c343852905ea1a740a9869700b100fe28582611251006e4e58015003e018c01f839b0d0e1a6485881fd040a0c2414587c9002207b40908f2d0a16006c04c82611269006e486847f003500fe008887b1396005400f801100c6017c858820503fa07b4184828b007d017e3e486870a5227bc34e815300b3) (ReplayFast.packedGroup 6 0x9c456924916d23dc430c8417217a039c45540278d06009a004c0190ce2008c45280090a9e15740504019804600bc459802d006e22b423f86830bee00fc45492490cfe00643b88f71116218642d98467012a48dc1f6403f805a17dc20f8022806f15540114027a4de008e4578015116a229c01188a507aa00bc459847b004e22b43118037237601f44354027914e008c45288af07aa00bc459847b002a22d4013850b0a4a440c45487470f46261c93484050c7e08e44354027802a3cac45a4023804e155c0114027805a229c4578027005e22cc32985670aa222aa011c03f114e22a401188ad0a5213843e08697237a22d201fc8af116649244538653115900de45388b3115a109c23e83d50bee0f642488ee0803322b44528015116a11e47cf8018804f4654456401991522da410f40158d1e00da004c009116600642138017071217cc34b8015008200fc0f6802705d2300c2d180f6808303c44b88027007d002643588af07a211ec18388b1001207b4013811104da02249358070801311ec1e8800924ee18641648e1f110900fe4578017116245fc3c387a3007e010440788b2808322bc458917f0f1a1e0402088ad0d2e142c2f988af084e0f448cb8e7d24922f4c1ec40418be61a0c6c5853700c500fe4578017041200fc30c861b116617cc820403fa2fe1e147898389160a227a01bc037002100ee0748936805300440028016804f009c01440398002232a01bc00101aa1d7201acf830022000446580d5118900ce000801101aa232a018c6711e8e1ecc3f081ed0eca464200cc0010031005e0008233158a22d2008c017002100be7c2802d800222d402388ae80570e8c0084025800e009200cc347003100a644b88af03de21f2012c00101ad005e003801680471434456402180020e6200ed2e12466039200ac5b30029006644f826510d5005e00080de802b17cc04f401180022dea007c045166500261e8919d234a1712001d2e7113900060008003100d000600a8001061227f4346800700060024006919513960044007804900a22424339801703fa00ec01b8273021239ac285886111d617a44934017800600040038009002a0c240078049121219cc0088051001a272c8ca868d022a0bdc07790590ef246d45c684f7042a3ea430c8017138e14644934017947228040268a6a802b000400a89cb0012001c001800c802b00542ac8001002a42c418487c9005601fc093868b000e04b40018009001a14a434e85d70032157c2948a58802b000c000800700120034345800f002a01640c4828c802b0004184802b044a00fa008d0b10001003e3e48000801b04644994009800a00060048001000600348ca800e801b0004001800f0d160024000869b000602bc48a850b00220e242ac8909239e095c3b640098002000c2a08015001a0004001800f0006249c7ca8f9f1212142c7c289310abe02b447d80290012164c8cd89ab0ef60b143af83af036a262432b84bf09820c9437d40158002000c00a855d001b003400080031f0a003a00ac39b001d003600080030a8200340008003124e005c00a800f000600247ca85510712473c484850b04ae084403d920c802f000c49380170712000c00e808d0006002412b813918d62f1c4f68c45094200ba00ec0030712095c7ca91cf1212142c1f2891e802f003400ac00100063e7c007c95d126500360008003001a271400e89bf0ad619e47b7400d801a000c62c800318ea15ac4f68b67070a32048048140801b0004001800f0a8100060008b7f000614fc00a8001002e00340018391100215544d48ac90061005e00b801500022dfc001892700ea00a453b4017802e000c0008b7f0a7d005e00a800d00022dfc00190db034a072403a810118a63c5200ac0210003003400080151526008c8ca802c802b008c0009195005a000400a80030cf20e2412b855500490056011801700030054001893100061a3c019800d0a7e08a413d83890d1e249c47d86790a7e0e8c03a8693006a08bc3dc87bf0f8205c43aa86b50f02000201ac25702a900ce00189270cf23dbc2b38551123d00b6001853e8053159c2a9891e804700a40019307001a008c016802900060e4448a8801071e036428b80319e2a121c629402d8052000c983802900462dfc006800321b619e40da8927034e205448a40298042008e0018023037214fa011c023001a0b8440081c5072200a412c81f905b21a2c111817303160a72014c5570047008c00181b9034e00a403c8c7518b2014c10f40298abe008e0118003124e245418b85130006245433f8815124d008e001801517060e2412b8138801b008c0019307005215340064029804600342ac80030cde1bb44578861123e0e2446c830501a100965648f9a804700340018023232a24ca011c0150022000c499800d0ab2003400180af12120e245418f950a16473c3b68914802f465400b402196fe005a00ac00324d224ca009c5652335003600a800d0026000c1c48a8302aa003200eca6b06ae2d92006c00d002f000c49940158006249a009c003260d00460018540801b000c00681b90a810036001800d00123e141c48a83124e3e54285807b126100362ae800307123e54291854f0019003e1cd854f0712000c006c8af10c2245446c891f0cea128a004c6730cea2cfa001c003002a20440078559001a)) (q (ReplayFast.packedGroup 5 0x24ca00fc007126e431c4994017804a23c4001800f0032005c0f6893303e6220c170829a802f00944788003121e001c49b800f003224cc2d7801705c2007c1c28867235224041ea829d0112170a00fc007126e243c00780190cea1a844ea87211202009c8d485728007003c001800f0032007c0148305000e24dc44e867503d1007e003889d001e00641c180150cea058c2b9800a802b1554499854d124a243c2508559001e15cc2ab8901000e05bc49b400b8e36009a003c933001e00640038901006e002c7c587d9005a1a9a005c00b10ce001c480800f0032186420b85b3124a184412e8015000609b437e8028802b0054390800f0032009c2ad85728017001c480801f0ed6156c48785b3005a00ac30c800b0ab224b2016c681007100ae7c584888017105c3078925080e4ce2003c02511e2003c00c881100560e0c1c28377113a219c00385b3001500ae0158939001e006433a802d0f5900de1c2855f10cd005e007801680570004465802511e2003c00c824108a50096015800f800a003a00ac6710d41002e04b826d001500460088025002900c6440802f91920d3447740298062004c01788cd000a00640008028805f00bc018d269000d00be0098001069a22da003c8df0002001c45b4029869222da003c34b06a2006400380138026142c0178f2b002d004e01f801310ee3e7c43e802900e5004e43e80310052004c43a81bb0149004e01780170d063e14937803110e6220443e80290ce221ec0098036806300a443e855b0aae010c43a402f8062157c017403190fa00a4017855d006221d2017c04110ea00a443e802f0087034c43d4031837600c2017c02f000a21c2017c87d008221d40148671074600bc44187b30eca3db48ca8876808300140178883000a21c44258f8510fa22043388f9f10ee010443d85271e55010628985e0807f220c43e801180020042014c87d007e0014438837510de0e044258029173621d41e980410fb2010c0f685c5130e1e3443b8765008a1f24436855310f2274c2ac887a808b21f41e98121098a465428c887a808721f401f800510e20dd4437838110962e6c43a83d306160dfc4349101013a04842a9887f2416128443c40418f0e250c06685c4807f00641c2884b007e21ec2af88730aa6157443c8b2310e900fe00c83850ab2212a01bc54f10f100463478010805f000406e400f8002003a016c6b50eae1e2c8e083d10b5a06f2013c32900020c0c465401181aa0042011c68f002d006600c80170013008c7cf802f1166002401b847f115900264578027001222c2013c02f116622a433f802315c6153c5a64009801200bc45988a90cfe) (q (ReplayFast.packedGroup 4 0xa000c01300120064002800b000e0d3400080150dea2af41cc8f4b061607b4017868111d610d447685b301b64cbc030400b800e0d447c2800280130d5c0054007800e162400b800d001e002200bc01b000e08a400e85550002231400288b910a20e047a590ff00a20c2c00b87fb14ea272487888c6803b1564003401b800a008200ac2290029001e00d800d000e08a40008f850061006e006868f00160014004400d845200e400d82290019006e0028022802f000445e40078452001c00280158046002c00c40078452001c006c0330019001e00b8015000222e44628671000e22f42f0855d10a1005e2858f2a802b0004461400b80163e14795800f069208a4000803511921a5423f88c503e6001c04d88bd118e3e7c45f856b0cfe3dc430c801c801f0d2400088c31e560d2400091950a4e22fc45e801b1189002e1a48038800f11fc28c80a88007002c4808003002a24b40038937001e006433a8017124a27ec00f83850aba219a00fcf210cae4c7200bc54f0005002e2ad80038006003c00c801710ce0e142b9867500160094478800f0032005c43383850ae6001c49b867512661a84390802703e6220c170829b04ba43bc30c803d0bea4102005c1ed0015005e00b80070abe154c01d4017800e24dc00b825d121e007c3ca8783238a) (ReplayFast.packedGroup 0 0x649a400040038022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32619 : (runProg 6 (evenMask 217) (s32619,get4 s32619 0) p32619).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h52 h54 h63 h64 h76 h94 h95 h100 h110 h114 h115 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32619 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4023 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z902,(R Z5067 u114 114),Z902,Z902⟩,⟨(R u36 Z1836 36),(R Z5641 u114 114),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7221,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4765 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,Z5201,Z1079,Z1079⟩,⟨Z2054,(R Z5860 u114 114),Z2054,Z2054⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7558,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4857 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1235,Z5324,Z1235,Z1235⟩,⟨Z2237,(R Z6816 u52 52),Z2237,Z2237⟩,⟨Z3503,Z7850,Z3503,Z3503⟩⟩,⟨⟨(R Z677 u46 46),Z4949,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u62 Z1516 62),Z5466,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2450 u127 127),Z6928,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4152,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u115 Z950 115),Z5098,(R u115 Z950 115),(R u115 Z950 115)⟩,⟨Z1921,(R Z5741 u114 114),Z1921,Z1921⟩,⟨(R u63 Z2839 63),(R Z7288 u52 52),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z295,(R (R Z4785 u12 12) u76 76),Z295,Z295⟩,⟨(R (R Z1128 u94 94) u118 118),Z5225,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2089 57),Z6732,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R Z7610 u52 52),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4879 u12 12) u76 76),Z440,Z440⟩,⟨Z1293,Z5345,Z1293,Z1293⟩,⟨Z2269,Z6856,Z2269,Z2269⟩,Z3570⟩,⟨⟨(R u7 Z723 7),(R Z4973 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u95 Z1605 95) u127 127),Z5504,(R (R u95 Z1605 95) u127 127),(R (R u95 Z1605 95) u127 127)⟩,⟨Z2489,Z6987,Z2489,Z2489⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4566 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z999,(R Z5142 u114 114),Z999,Z999⟩,⟨(R u110 Z1959 110),(R Z5775 u114 114),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2910,Z7388,Z2910,Z2910⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4805 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),Z5258,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2159 u46 46),(R Z6762 u52 52),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3357,Z7678,Z3357,Z3357⟩⟩,⟨⟨(R Z515 u12 12),Z4907,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u95 Z1385 95),Z5378,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R u110 Z2330 110),Z6875,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3647⟩,⟨⟨Z794,Z5010,Z794,Z794⟩,⟨(R u65 Z1698 65),Z5569,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2582 u52 52) u54 54),Z7068,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4745 u12 12) u76 76) u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,(R Z5172 u114 114),Z1044,Z1044⟩,⟨(R u71 Z2010 71),(R Z5817 u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2955 121),Z7493,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4827 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1219,Z5289,Z1219,Z1219⟩,⟨Z2210,Z6795,Z2210,Z2210⟩,⟨Z3428,(R Z7810 u52 52),Z3428,Z3428⟩⟩,⟨⟨Z631,Z4929,Z631,Z631⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5401,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R u110 Z2396 110),Z6894,(R u110 Z2396 110),(R u110 Z2396 110)⟩,Z3710⟩,⟨⟨(R u65 Z849 65),(R Z5036 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5611 u114 114),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u115 Z2657 115),Z7149,(R u115 Z2657 115),(R u115 Z2657 115)⟩,(R (R Z3974 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4036 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z912 u114 114),Z5075,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1879,(R Z5711 u114 114),Z1879,Z1879⟩,⟨Z2758,Z7265,Z2758,Z2758⟩⟩,⟨⟨Z247,(R (R Z4770 u12 12) u76 76),Z247,Z247⟩,⟨Z1087,Z5206,Z1087,Z1087⟩,⟨Z2070,Z6715,Z2070,Z2070⟩,⟨(R u121 (R u115 Z3058 115) 121),Z7573,(R u121 (R u115 Z3058 115) 121),(R u121 (R u115 Z3058 115) 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4862 u12 12) u76 76) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),Z5330,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2241,Z6824,Z2241,Z2241⟩,Z3519⟩,⟨⟨(R u110 Z685 110),Z4955,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R u95 Z1580 95),Z5471,(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨Z2454,Z6934,Z2454,Z2454⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4200,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z970,Z5107,Z970,Z970⟩,⟨Z1925,Z5753,Z1925,Z1925⟩,⟨Z2854,Z7299,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4790 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),Z5231,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),Z6740,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z7623,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z476,(R (R Z4885 u12 12) u76 76),Z476,Z476⟩,⟨Z1313,Z5350,Z1313,Z1313⟩,⟨(R (R Z2290 u76 76) u100 100),Z6860,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3586⟩,⟨⟨(R u71 Z742 71),Z4980,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u28 Z1623 28),(R Z5515 u114 114),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2498,(R Z7014 u52 52),Z2498,Z2498⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4724,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1008,Z5149,Z1008,Z1008⟩,⟨Z1977,Z5784,Z1977,Z1977⟩,⟨(R (R Z2925 u118 118) u128 128),Z7415,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4810 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1195,Z5264,Z1195,Z1195⟩,⟨Z2166,Z6775,Z2166,Z2166⟩,⟨Z3378,Z7708,Z3378,Z3378⟩⟩,⟨⟨Z535,Z4913,Z535,Z535⟩,⟨(R u28 Z1396 28),Z5383,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2339,(R Z6879 u52 52),Z2339,Z2339⟩,Z3654⟩,⟨⟨(R Z806 u76 76),(R Z5015 u114 114),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1704 65),Z5582,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u115 Z2642 115),Z7078,(R u115 Z2642 115),(R u115 Z2642 115)⟩,Z3874⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4751 u12 12) u76 76),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1054,(R Z5179 u114 114),Z1054,Z1054⟩,⟨(R u71 Z2018 71),(R Z5825 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),Z7507,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4831 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1223,Z5295,Z1223,Z1223⟩,⟨Z2219,Z6801,Z2219,Z2219⟩,⟨Z3446,(R Z7825 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z647,Z4934,Z647,Z647⟩,⟨(R (R Z1470 u31 31) u61 61),Z5412,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2405,Z6898,Z2405,Z2405⟩,Z3722⟩,⟨⟨(R u65 Z856 65),(R Z5043 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u115 Z1805 115),Z5618,(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨(R u115 Z2661 115),Z7164,(R u115 Z2661 115),(R u115 Z2661 115)⟩,(R (R Z3982 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4044 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z916 u114 114),Z5080,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1897,Z5725,Z1897,Z1897⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7270 u52 52),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z270,(R (R Z4775 u12 12) u76 76),Z270,Z270⟩,⟨(R Z1101 u54 54),Z5212,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R Z2077 u100 100),Z6719,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u28 Z3081 28),Z7584,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4868 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1274 121),(R Z5334 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2245,Z6831,Z2245,Z2245⟩,Z3545⟩,⟨⟨(R u110 Z696 110),Z4962,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R u95 Z1585 95),Z5484,(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨Z2472,Z6955,Z2472,Z2472⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4292 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z975 28),Z5113,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5759,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u115 Z2863 115),Z7317,(R u115 Z2863 115),(R u115 Z2863 115)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4795 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1158 71),Z5237,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2125 121),Z6748,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3326,(R Z7628 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4891 u12 12) u76 76) u114 114),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5367 u114 114),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6865,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3595⟩,⟨⟨(R u71 Z749 71),Z4984,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1659,Z5539,Z1659,Z1659⟩,⟨(R u57 Z2516 57),Z7031,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4736 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1017 u92 92),Z5154,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1987 7),Z5794,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2930 u118 118) u128 128),Z7464,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4816 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1205,(R Z5271 u114 114),Z1205,Z1205⟩,⟨Z2177,Z6785,Z2177,Z2177⟩,⟨Z3386,Z7724,Z3386,Z3386⟩⟩,⟨⟨(R Z543 u76 76),Z4918,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u28 Z1403 28),Z5390,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u126 (R u110 Z2382 110) 126),Z6884,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3663⟩,⟨⟨Z811,Z5022,Z811,Z811⟩,⟨(R u36 Z1724 36),Z5601,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u115 Z2646 115),Z7088,(R u115 Z2646 115),(R u115 Z2646 115)⟩,Z3878⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4755 u12 12) u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1070,Z5190,Z1070,Z1070⟩,⟨(R u71 Z2023 71),(R Z5839 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7517,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4836 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1227,(R Z5301 u114 114),Z1227,Z1227⟩,⟨Z2224,Z6806,Z2224,Z2224⟩,⟨Z3470,Z7833,Z3470,Z3470⟩⟩,⟨⟨Z652,Z4939,Z652,Z652⟩,⟨(R u95 Z1487 95),Z5422,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u63 Z2413 63),Z6909,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3738⟩,⟨⟨Z877,Z5052,Z877,Z877⟩,⟨(R u36 Z1820 36),(R Z5626 u114 114),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u115 Z2665 115),Z7175,(R u115 Z2665 115),(R u115 Z2665 115)⟩,(R (R Z3998 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4127,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z940 u51 51),Z5085,(R Z940 u51 51),(R Z940 u51 51)⟩,⟨Z1909,Z5734,Z1909,Z1909⟩,⟨Z2825,Z7283,Z2825,Z2825⟩⟩,⟨⟨Z290,(R (R Z4780 u12 12) u76 76),Z290,Z290⟩,⟨(R Z1123 u94 94),(R Z5216 u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2081 u100 100),Z6725,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z7606,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4873 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),Z5341,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u36 Z2253 36),Z6835,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3551⟩,⟨⟨(R u7 Z710 7),Z4968,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R u95 Z1601 95) u127 127),Z5492,(R (R u95 Z1601 95) u127 127),(R (R u95 Z1601 95) u127 127)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6974,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3808⟩⟩,⟨⟨⟨Z35,Z4528,Z35,Z35⟩,⟨Z982,(R Z5121 u114 114),Z982,Z982⟩,⟨Z1951,(R Z5768 u114 114),Z1951,Z1951⟩,⟨Z2888,Z7373,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4800 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R Z5241 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,Z6757,Z2136,Z2136⟩,⟨Z3341,(R Z7641 u52 52),Z3341,Z3341⟩⟩,⟨⟨Z491,(R (R Z4901 u12 12) u76 76),Z491,Z491⟩,⟨(R u28 Z1349 28),Z5373,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6869,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3620⟩,⟨⟨(R Z779 u12 12),Z4989,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1689 65),Z5549,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2550 121),Z7055,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4741 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1021 u92 92),Z5161,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1995 7),(R Z5805 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),Z7480,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4820 u12 12) u76 76) u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1212,Z5277,Z1212,Z1212⟩,⟨Z2198,Z6790,Z2198,Z2198⟩,⟨Z3422,Z7799,Z3422,Z3422⟩⟩,⟨⟨Z609,Z4923,Z609,Z609⟩,⟨(R u28 Z1412 28),Z5395,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z6888,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3677⟩,⟨⟨(R u65 Z840 65),(R Z5030 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5606,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u115 Z2651 115),Z7117,(R u115 Z2651 115),(R u115 Z2651 115)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4760 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1075,Z5197,Z1075,Z1075⟩,⟨(R u36 Z2041 36),Z5848,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7539,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4852 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1231,Z5317,Z1231,Z1231⟩,⟨Z2232,Z6812,Z2232,Z2232⟩,⟨Z3475,Z7843,Z3475,Z3475⟩⟩,⟨⟨Z658,Z4944,Z658,Z658⟩,⟨(R u62 Z1509 62),(R Z5437 u114 114),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2434,Z6919,Z2434,Z2434⟩,Z3757⟩,⟨⟨Z891,Z5063,Z891,Z891⟩,⟨(R u36 Z1827 36),Z5634,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2710,Z7207,Z2710,Z2710⟩,(R (R Z4014 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4024 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z904,Z5069,Z904,Z904⟩,⟨(R (R u36 Z1839 36) u52 52),Z5648,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7222,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4766 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1081,(R Z5202 u114 114),Z1081,Z1081⟩,⟨Z2058,Z6013,Z2058,Z2058⟩,⟨(R u121 (R u115 Z3046 115) 121),(R Z7562 u52 52),(R u121 (R u115 Z3046 115) 121),(R u121 (R u115 Z3046 115) 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4859 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1239 57),Z5325,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2238,Z6817,Z2238,Z2238⟩,⟨Z3505,(R Z7851 u52 52),Z3505,Z3505⟩⟩,⟨⟨(R Z678 u46 46),Z4950,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u62 Z1518 62),(R Z5467 u114 114),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2451 u127 127),Z6929,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4168 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u115 Z952 115),Z5100,(R u115 Z952 115),(R u115 Z952 115)⟩,⟨Z1922,Z5747,Z1922,Z1922⟩,⟨(R u63 Z2840 63),Z7291,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z296,(R (R Z4786 u12 12) u76 76),Z296,Z296⟩,⟨Z1129,Z5226,Z1129,Z1129⟩,⟨(R u57 Z2095 57),Z6733,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 Z3228 63),Z7613,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z459,(R (R Z4880 u12 12) u76 76),Z459,Z459⟩,⟨(R u28 Z1299 28),(R Z5346 u114 114),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2271,Z6857,Z2271,Z2271⟩,Z3581⟩,⟨⟨(R u71 Z736 71),Z4975,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1606,Z5511,Z1606,Z1606⟩,⟨(R u110 Z2491 110),Z6988,(R u110 Z2491 110),(R u110 Z2491 110)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4590,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1000,Z5144,Z1000,Z1000⟩,⟨(R u110 Z1965 110),(R Z5776 u114 114),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z2911,Z7392,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4806 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5259,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R Z2161 u46 46),Z6764,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3372,(R Z7683 u52 52),Z3372,Z3372⟩⟩,⟨⟨(R Z517 u12 12),Z4908,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u95 Z1386 95),Z5379,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2332,(R Z6876 u52 52),Z2332,Z2332⟩,Z3649⟩,⟨⟨Z798,Z5012,Z798,Z798⟩,⟨(R u65 Z1700 65),(R Z5573 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2585 u54 54),Z7069,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4747 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,Z5174,Z1046,Z1046⟩,⟨(R u71 Z2012 71),Z5819,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2956 121),Z7496,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4828 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1220,Z5290,Z1220,Z1220⟩,⟨Z2212,Z6798,Z2212,Z2212⟩,⟨Z3430,Z7812,Z3430,Z3430⟩⟩,⟨⟨Z635,Z4930,Z635,Z635⟩,⟨(R u28 (R Z1420 u12 12) 28),(R Z5404 u114 114),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2401,Z6895,Z2401,Z2401⟩,Z3712⟩,⟨⟨(R u65 Z851 65),Z5038,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z5613,Z1765,Z1765⟩,⟨(R u115 Z2658 115),Z7153,(R u115 Z2658 115),(R u115 Z2658 115)⟩,(R (R Z3976 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4038 u12 12) u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z913 u114 114),Z5077,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1893,Z5713,Z1893,Z1893⟩,⟨Z2761,Z7266,Z2761,Z2761⟩⟩,⟨⟨Z267,(R (R Z4771 u12 12) u76 76),Z267,Z267⟩,⟨Z1088,Z5208,Z1088,Z1088⟩,⟨Z2071,Z6716,Z2071,Z2071⟩,⟨(R u121 (R u115 Z3059 115) 121),(R Z7576 u52 52),(R u121 (R u115 Z3059 115) 121),(R u121 (R u115 Z3059 115) 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4864 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),Z5331,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2242,Z6825,Z2242,Z2242⟩,Z3524⟩,⟨⟨Z689,Z4956,Z689,Z689⟩,⟨(R u95 Z1581 95),(R Z5475 u114 114),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨Z2459,Z6938,Z2459,Z2459⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4260,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z971,Z5108,Z971,Z971⟩,⟨Z1928,Z5754,Z1928,Z1928⟩,⟨Z2855,Z7302,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4791 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),Z5232,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),Z6741,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z7624,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z483,(R (R Z4886 u12 12) u76 76),Z483,Z483⟩,⟨Z1322,Z5363,Z1322,Z1322⟩,⟨(R Z2291 u76 76),(R Z6861 u52 52),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3589⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4981,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R (R Z1630 u31 31) u64 64),Z5517,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R Z2505 u128 128),Z7017,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4733 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1009,Z5150,Z1009,Z1009⟩,⟨(R u7 Z1981 7),Z5786,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2926 u118 118) u128 128),Z7418,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4811 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1197,Z5266,Z1197,Z1197⟩,⟨(R u110 Z2169 110),Z6776,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3382,Z7713,Z3382,Z3382⟩⟩,⟨⟨Z538,Z4914,Z538,Z538⟩,⟨(R u28 Z1398 28),(R Z5384 u114 114),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2347 u125 125),Z6880,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3656⟩,⟨⟨(R Z807 u76 76),Z5017,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1706,Z5598,Z1706,Z1706⟩,⟨(R u115 Z2643 115),Z7079,(R u115 Z2643 115),(R u115 Z2643 115)⟩,Z3875⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4752 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1056,(R Z5180 u114 114),Z1056,Z1056⟩,⟨(R u71 Z2019 71),(R Z5826 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),Z7508,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4832 u12 12) u76 76) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1224,Z5296,Z1224,Z1224⟩,⟨Z2220,Z6803,Z2220,Z2220⟩,⟨Z3449,Z7827,Z3449,Z3449⟩⟩,⟨⟨Z649,Z4935,Z649,Z649⟩,⟨(R Z1472 u61 61),Z5413,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u63 Z2407 63),(R Z6899 u52 52),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3733⟩,⟨⟨Z859,(R Z5044 u114 114),Z859,Z859⟩,⟨(R u115 Z1808 115),(R Z5619 u114 114),(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u115 Z2662 115),(R Z7165 u52 52),(R u115 Z2662 115),(R u115 Z2662 115)⟩,(R (R Z3986 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4058,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,Z5081,Z917,Z917⟩,⟨Z1900,Z5728,Z1900,Z1900⟩,⟨(R (R Z2769 u118 118) u125 125),Z7273,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z285,(R (R Z4776 u12 12) u76 76),Z285,Z285⟩,⟨Z1103,Z5213,Z1103,Z1103⟩,⟨(R Z2078 u100 100),Z6720,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7586 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4869 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),Z5336,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2247 36),Z6832,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3546⟩,⟨⟨(R Z699 u94 94),Z4963,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u95 Z1590 95),(R Z5488 u114 114),(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6957 u52 52),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4334,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z976,Z5116,Z976,Z976⟩,⟨(R (R Z1948 u46 46) u54 54),Z5761,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u115 Z2864 115),Z7324,(R u115 Z2864 115),(R u115 Z2864 115)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4796 u12 12) u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1161 71),Z5238,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2126 121),Z6749,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3331,(R Z7630 u52 52),Z3331,Z3331⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4892 u12 12) u76 76) u114 114),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5369,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2295,Z6866,Z2295,Z2295⟩,Z3596⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z4985 u114 114),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u1 Z1663 1),Z5540,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u115 Z2544 115) 121),(R Z7032 u52 52),(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4737 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1018 u92 92),Z5155,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1990 7),Z5798,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2936 57),Z7465,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4817 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1207,Z5273,Z1207,Z1207⟩,⟨(R u110 Z2180 110),Z6786,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3388,Z7727,Z3388,Z3388⟩⟩,⟨⟨(R Z544 u76 76),Z4919,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u28 Z1405 28),(R Z5391 u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z6885,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3670⟩,⟨⟨(R u1 Z814 1),(R Z5023 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1726 36),(R Z5602 u114 114),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u115 Z2647 115),Z7090,(R u115 Z2647 115),(R u115 Z2647 115)⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4757 u12 12) u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1072,Z5193,Z1072,Z1072⟩,⟨Z2030,(R Z5840 u114 114),Z2030,Z2030⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7518,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4849 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1228,Z5308,Z1228,Z1228⟩,⟨Z2225,Z6807,Z2225,Z2225⟩,⟨Z3471,Z7834,Z3471,Z3471⟩⟩,⟨⟨Z653,Z4941,Z653,Z653⟩,⟨(R (R Z1498 u94 94) u125 125),Z5432,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2423,Z6911,Z2423,Z2423⟩,Z3739⟩,⟨⟨Z879,Z5057,Z879,Z879⟩,⟨(R u36 Z1822 36),Z5628,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u115 Z2697 115),Z7176,(R u115 Z2697 115),(R u115 Z2697 115)⟩,(R (R Z4000 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4128,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z942 u51 51),Z5091,(R Z942 u51 51),(R Z942 u51 51)⟩,⟨Z1914,Z5736,Z1914,Z1914⟩,⟨(R u63 Z2827 63),Z7284,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z292,(R (R Z4781 u12 12) u76 76),Z292,Z292⟩,⟨(R (R Z1124 u94 94) u118 118),Z5218,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2082 u100 100),Z6726,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7607,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4874 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,Z5342,Z1288,Z1288⟩,⟨Z2254,Z6836,Z2254,Z2254⟩,Z3566⟩,⟨⟨(R u7 Z714 7),Z4969,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R u95 Z1602 95) u127 127),(R Z5495 u114 114),(R (R u95 Z1602 95) u127 127),(R (R u95 Z1602 95) u127 127)⟩,⟨(R u110 Z2481 110),Z6977,(R u110 Z2481 110),(R u110 Z2481 110)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4530 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z984 28),Z5125,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u110 Z1952 110),Z5770,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7375 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4802 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5243,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2145,Z6759,Z2145,Z2145⟩,⟨Z3351,Z7662,Z3351,Z3351⟩⟩,⟨⟨(R Z492 u76 76),Z4904,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u95 Z1378 95),Z5374,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6870,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3642⟩,⟨⟨(R Z780 u12 12),Z5002,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1692 65),Z5562,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2551 121),Z7060,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4742 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1022 u92 92),Z5162,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u7 Z1996 7),Z5811,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),Z7483,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z334,(R (R Z4822 u12 12) u76 76),Z334,Z334⟩,⟨Z1213,Z5281,Z1213,Z1213⟩,⟨Z2204,(R Z6791 u52 52),Z2204,Z2204⟩,⟨Z3424,(R Z7801 u52 52),Z3424,Z3424⟩⟩,⟨⟨Z615,Z4924,Z615,Z615⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z5397 u114 114),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R u126 (R u110 Z2391 110) 126),Z6889,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3696⟩,⟨⟨(R u65 Z843 65),Z5032,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1760 u100 100),Z5608,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u115 Z2652 115),Z7145,(R u115 Z2652 115),(R u115 Z2652 115)⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4761 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,Z5198,Z1076,Z1076⟩,⟨(R u36 Z2042 36),Z5850,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z3021 57),Z7541,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4853 u12 12) u76 76) u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1232,Z5318,Z1232,Z1232⟩,⟨Z2233,Z6813,Z2233,Z2233⟩,⟨Z3498,(R Z7844 u52 52),Z3498,Z3498⟩⟩,⟨⟨Z660,Z4945,Z660,Z660⟩,⟨(R u62 Z1510 62),Z5439,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2440,Z6920,Z2440,Z2440⟩,Z3759⟩,⟨⟨Z892,Z5064,Z892,Z892⟩,⟨(R u36 Z1829 36),Z5636,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2718 u100 100) u114 114),Z7212,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,(R (R Z4018 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4026 u12 12) u76 76) u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z907,Z5071,Z907,Z907⟩,⟨(R (R u36 Z1844 36) u52 52),Z5650,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7226,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4768 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,Z5204,Z1082,Z1082⟩,⟨Z2059,Z6029,Z2059,Z2059⟩,⟨(R u121 Z3047 121),Z7567,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z386,(R (R Z4860 u12 12) u76 76),Z386,Z386⟩,⟨(R u57 Z1242 57),Z5327,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2239,Z6818,Z2239,Z2239⟩,⟨Z3506,(R Z7852 u52 52),Z3506,Z3506⟩⟩,⟨⟨Z679,Z4952,Z679,Z679⟩,⟨(R u62 Z1519 62),Z5469,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2452 u127 127),Z6932,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4176,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u115 Z958 115),Z5102,(R u115 Z958 115),(R u115 Z958 115)⟩,⟨Z1923,Z5748,Z1923,Z1923⟩,⟨(R Z2848 u51 51),Z7293,(R Z2848 u51 51),(R Z2848 u51 51)⟩⟩,⟨⟨Z297,(R (R Z4788 u12 12) u76 76),Z297,Z297⟩,⟨(R u7 Z1132 7),Z5228,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2112 121),Z6734,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7614,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4881 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u28 Z1300 28),Z5348,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2274,Z6858,Z2274,Z2274⟩,Z3583⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z4976,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u28 Z1617 28),Z5512,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R u110 Z2493 110),(R Z6990 u52 52),(R u110 Z2493 110),(R u110 Z2493 110)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4688 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1003,Z5145,Z1003,Z1003⟩,⟨(R u110 Z1968 110),(R Z5777 u114 114),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z2914,(R Z7393 u52 52),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4807 u12 12) u76 76) u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,Z5260,Z1182,Z1182⟩,⟨(R Z2162 u46 46),Z6766,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3373,(R Z7685 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R Z518 u12 12),Z4910,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1391 u92 92),Z5380,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2334,Z6877,Z2334,Z2334⟩,Z3651⟩,⟨⟨Z800,Z5013,Z800,Z800⟩,⟨(R u65 Z1701 65),(R Z5574 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2586 u52 52) u54 54),Z7074,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4748 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1049,Z5175,Z1049,Z1049⟩,⟨(R u71 Z2013 71),Z5821,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2957 121),Z7498,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4829 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1221,(R Z5292 u114 114),Z1221,Z1221⟩,⟨Z2216,Z6799,Z2216,Z2216⟩,⟨Z3443,(R Z7813 u52 52),Z3443,Z3443⟩⟩,⟨⟨Z644,(R Z4931 u114 114),Z644,Z644⟩,⟨Z1447,(R Z5405 u114 114),Z1447,Z1447⟩,⟨Z2402,Z6896,Z2402,Z2402⟩,Z3713⟩,⟨⟨(R u65 Z853 65),Z5039,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1791 u51 51),Z5614,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u115 Z2659 115),Z7155,(R u115 Z2659 115),(R u115 Z2659 115)⟩,(R (R Z3978 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4041 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z914 u114 114),Z5078,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1894,Z5715,Z1894,Z1894⟩,⟨Z2764,Z7267,Z2764,Z2764⟩⟩,⟨⟨Z268,(R (R Z4773 u12 12) u76 76),Z268,Z268⟩,⟨Z1093,Z5209,Z1093,Z1093⟩,⟨Z2072,Z6717,Z2072,Z2072⟩,⟨(R u121 Z3060 121),Z7582,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4865 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),Z5332,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2243,(R Z6827 u52 52),Z2243,Z2243⟩,Z3531⟩,⟨⟨(R u110 Z691 110),Z4959,(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R u95 Z1582 95),Z5477,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨Z2461,Z6942,Z2461,Z2461⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4262,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 Z972 28),Z5111,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1931,(R Z5755 u114 114),Z1931,Z1931⟩,⟨(R u115 Z2857 115),Z7303,(R u115 Z2857 115),(R u115 Z2857 115)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4792 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),Z5233,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2121 121),Z6743,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3318,(R Z7625 u52 52),Z3318,Z3318⟩⟩,⟨⟨Z485,(R (R Z4887 u12 12) u76 76),Z485,Z485⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5365,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6862,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3591⟩,⟨⟨(R u71 Z746 71),Z4982,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u95 Z1640 95),Z5518,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2507,(R Z7020 u52 52),Z2507,Z2507⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4734 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1012,(R Z5151 u114 114),Z1012,Z1012⟩,⟨(R u7 Z1984 7),(R Z5790 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7461,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4813 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1200,Z5268,Z1200,Z1200⟩,⟨(R u110 Z2173 110),(R Z6777 u52 52),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3384,Z7714,Z3384,Z3384⟩⟩,⟨⟨(R Z540 u76 76),(R Z4915 u114 114),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u28 Z1399 28),Z5386,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u126 (R u110 Z2377 110) 126),(R Z6881 u52 52),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3658⟩,⟨⟨(R Z809 u76 76),Z5018,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1712,Z5599,Z1712,Z1712⟩,⟨(R u115 Z2644 115),Z7084,(R u115 Z2644 115),(R u115 Z2644 115)⟩,Z3876⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4753 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1058,(R Z5181 u114 114),Z1058,Z1058⟩,⟨(R u71 Z2021 71),Z5832,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7510 u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4834 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1225,(R Z5299 u114 114),Z1225,Z1225⟩,⟨Z2222,(R Z6804 u52 52),Z2222,Z2222⟩,⟨Z3458,(R Z7828 u52 52),Z3458,Z3458⟩⟩,⟨⟨Z650,Z4937,Z650,Z650⟩,⟨(R u95 Z1484 95),Z5415,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u63 Z2409 63),Z6900,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3735⟩,⟨⟨Z864,(R Z5045 u114 114),Z864,Z864⟩,⟨(R Z1813 u100 100),Z5621,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u115 Z2663 115),Z7167,(R u115 Z2663 115),(R u115 Z2663 115)⟩,(R (R Z3988 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4060,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z922,(R Z5082 u114 114),Z922,Z922⟩,⟨Z1903,Z5730,Z1903,Z1903⟩,⟨(R (R Z2770 u118 118) u125 125),Z7274,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z287,(R (R Z4777 u12 12) u76 76),Z287,Z287⟩,⟨Z1108,Z5214,Z1108,Z1108⟩,⟨(R Z2079 u100 100),Z6723,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3105,Z7587,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4870 u12 12) u76 76) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),Z5337,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2248,Z6833,Z2248,Z2248⟩,Z3547⟩,⟨⟨Z705,Z4964,Z705,Z705⟩,⟨(R u95 Z1591 95),Z5490,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6963,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4514,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z978 28),Z5117,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5764,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2875 u127 127),Z7326,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4797 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5239,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u121 Z2128 121),Z6751,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3335,(R Z7632 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4898 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1341,Z5370,Z1341,Z1341⟩,⟨Z2310,(R Z6867 u52 52),Z2310,Z2310⟩,Z3613⟩,⟨⟨Z758,Z4987,Z758,Z758⟩,⟨(R u1 Z1666 1),Z5547,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u115 Z2547 115) 121),Z7050,(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4738 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1019,Z5158,Z1019,Z1019⟩,⟨(R u7 Z1992 7),Z5800,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),(R Z7466 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4818 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1209,Z5274,Z1209,Z1209⟩,⟨(R Z2186 u122 122),Z6788,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3390,(R Z7728 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z545,Z4921,Z545,Z545⟩,⟨(R u28 Z1407 28),Z5393,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u126 (R u110 Z2386 110) 126),Z6886,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3672⟩,⟨⟨(R u1 Z817 1),Z5025,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,Z5604,Z1729,Z1729⟩,⟨(R u115 Z2648 115),Z7107,(R u115 Z2648 115),(R u115 Z2648 115)⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4758 u12 12) u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1073,Z5194,Z1073,Z1073⟩,⟨(R u36 Z2035 36),(R Z5841 u114 114),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7519,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4850 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1229,Z5310,Z1229,Z1229⟩,⟨Z2226,Z6810,Z2226,Z2226⟩,⟨Z3472,Z7836,Z3472,Z3472⟩⟩,⟨⟨Z654,Z4942,Z654,Z654⟩,⟨(R u62 Z1504 62),Z5433,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2428,Z6912,Z2428,Z2428⟩,Z3754⟩,⟨⟨Z882,Z5059,Z882,Z882⟩,⟨(R u36 Z1823 36),Z5630,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u115 Z2699 115),Z7189,(R u115 Z2699 115),(R u115 Z2699 115)⟩,(R (R Z4010 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4140,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z943 u51 51),Z5095,(R Z943 u51 51),(R Z943 u51 51)⟩,⟨Z1919,(R Z5739 u114 114),Z1919,Z1919⟩,⟨(R u63 Z2833 63),(R Z7285 u52 52),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z293,(R (R Z4782 u12 12) u76 76),Z293,Z293⟩,⟨(R (R Z1126 u94 94) u118 118),Z5220,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2083,Z6727,Z2083,Z2083⟩,⟨(R (R Z3121 u92 92) u122 122),Z7608,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4876 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1289 28),Z5343,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u36 Z2256 36),(R Z6837 u52 52),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3568⟩,⟨⟨(R u7 Z716 7),Z4971,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R u95 Z1603 95) u127 127),(R Z5496 u114 114),(R (R u95 Z1603 95) u127 127),(R (R u95 Z1603 95) u127 127)⟩,⟨Z2485,Z6978,Z2485,Z2485⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4540,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z987 28),Z5138,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1954,Z5771,Z1954,Z1954⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7379,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4803 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),Z5244,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2151,Z6760,Z2151,Z2151⟩,⟨Z3353,Z7668,Z3353,Z3353⟩⟩,⟨⟨Z493,Z4905,Z493,Z493⟩,⟨(R u95 Z1379 95),Z5375,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6872 u52 52),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3644⟩,⟨⟨(R Z783 u12 12),(R Z5006 u114 114),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1694 65),(R Z5566 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2570,Z7064,Z2570,Z2570⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4743 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R Z5166 u114 114),Z1023,Z1023⟩,⟨(R u7 Z1997 7),Z5812,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),(R Z7484 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4823 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1215,(R Z5286 u114 114),Z1215,Z1215⟩,⟨Z2207,Z6793,Z2207,Z2207⟩,⟨Z3425,Z7808,Z3425,Z3425⟩⟩,⟨⟨Z621,Z4926,Z621,Z621⟩,⟨(R u28 Z1416 28),Z5399,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u126 (R u110 Z2393 110) 126),Z6890,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3707⟩,⟨⟨(R u65 Z845 65),Z5033,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5609,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u115 Z2655 115),Z7146,(R u115 Z2655 115),(R u115 Z2655 115)⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4762 u12 12) u76 76) u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,Z5199,Z1077,Z1077⟩,⟨Z2044,(R Z5857 u114 114),Z2044,Z2044⟩,⟨(R u57 Z3022 57),(R Z7544 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4855 u12 12) u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1233,Z5320,Z1233,Z1233⟩,⟨Z2234,Z6814,Z2234,Z2234⟩,⟨Z3500,Z7845,Z3500,Z3500⟩⟩,⟨⟨Z663,(R Z4946 u114 114),Z663,Z663⟩,⟨(R u62 Z1513 62),(R Z5458 u114 114),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R Z2448 u127 127),Z6924,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3760⟩,⟨⟨Z895,Z5065,Z895,Z895⟩,⟨(R u36 Z1831 36),(R Z5639 u114 114),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2719,Z7215,Z2719,Z2719⟩,(R (R Z4021 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4028 u12 12) u76 76) u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z911,Z5074,Z911,Z911⟩,⟨Z1871,Z5710,Z1871,Z1871⟩,⟨(R (R Z2744 u54 54) u61 61),Z7244,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4769 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1084,Z5205,Z1084,Z1084⟩,⟨Z2064,Z6713,Z2064,Z2064⟩,⟨(R u121 Z3048 121),Z7570,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z387,(R (R Z4861 u12 12) u76 76),Z387,Z387⟩,⟨(R u57 Z1248 57),Z5329,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2240,Z6821,Z2240,Z2240⟩,Z3517⟩,⟨⟨Z683,Z4953,Z683,Z683⟩,⟨(R u62 Z1520 62),Z5470,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2453 u127 127),Z6933,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4192,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z964,Z5105,Z964,Z964⟩,⟨Z1924,Z5750,Z1924,Z1924⟩,⟨(R u115 Z2852 115),Z7294,(R u115 Z2852 115),(R u115 Z2852 115)⟩⟩,⟨⟨Z298,(R (R Z4789 u12 12) u76 76),Z298,Z298⟩,⟨(R u7 Z1135 7),(R Z5229 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),Z6737,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7621 u52 52),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z472,(R (R (R Z4883 u12 12) u76 76) u114 114),Z472,Z472⟩,⟨(R u28 Z1302 28),Z5349,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2280,Z6859,Z2280,Z2280⟩,Z3585⟩,⟨⟨(R u71 Z740 71),Z4977,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u28 Z1618 28),Z5514,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R u110 Z2495 110),Z7011,(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4716,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1006,Z5148,Z1006,Z1006⟩,⟨(R Z1973 u118 118),Z5783,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2923,Z7403,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4809 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1193,(R Z5262 u114 114),Z1193,Z1193⟩,⟨(R u110 Z2163 110),Z6774,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨Z3376,Z7707,Z3376,Z3376⟩⟩,⟨⟨Z519,Z4911,Z519,Z519⟩,⟨(R u28 Z1395 28),Z5382,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2336,Z6878,Z2336,Z2336⟩,Z3653⟩,⟨⟨Z804,Z5014,Z804,Z804⟩,⟨(R u65 Z1703 65),(R Z5575 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u115 Z2640 115),Z7077,(R u115 Z2640 115),(R u115 Z2640 115)⟩,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4749 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1051,Z5176,Z1051,Z1051⟩,⟨(R u71 Z2016 71),(R Z5824 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2961 121),(R Z7499 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4830 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1222,Z5294,Z1222,Z1222⟩,⟨Z2217,Z6800,Z2217,Z2217⟩,⟨Z3445,Z7823,Z3445,Z3445⟩⟩,⟨⟨Z646,Z4933,Z646,Z646⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5406 u114 114),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u63 Z2404 63),Z6897,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3719⟩,⟨⟨(R u65 Z854 65),Z5040,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u115 Z1803 115),Z5615,(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨(R u115 Z2660 115),Z7158,(R u115 Z2660 115),(R u115 Z2660 115)⟩,(R (R Z3980 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4042 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z915 u114 114),Z5079,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1895,Z5721,Z1895,Z1895⟩,⟨(R (R Z2766 u118 118) u125 125),Z7268,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z269,(R (R Z4774 u12 12) u76 76),Z269,Z269⟩,⟨(R Z1098 u54 54),Z5211,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2076,Z6718,Z2076,Z2076⟩,⟨Z3071,Z7583,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4866 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),Z5333,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u36 Z2244 36),Z6828,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3534⟩,⟨⟨(R u110 Z693 110),(R Z4960 u114 114),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R u95 Z1584 95),(R Z5482 u114 114),(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨Z2463,Z6954,Z2463,Z2463⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4264,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z973,Z5112,Z973,Z973⟩,⟨Z1937,Z5757,Z1937,Z1937⟩,⟨(R u115 Z2858 115),Z7304,(R u115 Z2858 115),(R u115 Z2858 115)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4793 u12 12) u76 76) u114 114),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1148 7),Z5236,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2123 121),Z6745,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3321,Z7627,Z3321,Z3321⟩⟩,⟨⟨Z486,(R (R (R Z4890 u12 12) u76 76) u114 114),Z486,Z486⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5366,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6864,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3593⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z4983,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5519,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2512 57),(R Z7029 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4735 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1015,Z5153,Z1015,Z1015⟩,⟨(R u7 Z1986 7),Z5792,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2929 u128 128),Z7463,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4815 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1203,Z5269,Z1203,Z1203⟩,⟨(R u110 Z2175 110),Z6780,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3385,Z7723,Z3385,Z3385⟩⟩,⟨⟨(R Z541 u76 76),Z4917,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u28 Z1401 28),Z5388,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u126 (R u110 Z2380 110) 126),(R Z6883 u52 52),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3661⟩,⟨⟨(R Z810 u76 76),Z5019,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u36 Z1723 36),Z5600,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u115 Z2645 115),Z7087,(R u115 Z2645 115),(R u115 Z2645 115)⟩,Z3877⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4754 u12 12) u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1067,Z5188,Z1067,Z1067⟩,⟨(R u71 Z2022 71),Z5833,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7514,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4835 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1226,(R Z5300 u114 114),Z1226,Z1226⟩,⟨Z2223,Z6805,Z2223,Z2223⟩,⟨Z3469,(R Z7830 u52 52),Z3469,Z3469⟩⟩,⟨⟨Z651,Z4938,Z651,Z651⟩,⟨(R u95 Z1485 95),Z5418,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u63 Z2411 63),Z6902,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3737⟩,⟨⟨Z875,Z5051,Z875,Z875⟩,⟨(R u36 Z1819 36),Z5625,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u115 Z2664 115),(R Z7168 u52 52),(R u115 Z2664 115),(R u115 Z2664 115)⟩,(R (R Z3990 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4070,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z938,Z5084,Z938,Z938⟩,⟨Z1905,(R Z5732 u114 114),Z1905,Z1905⟩,⟨(R Z2771 u125 125),Z7278,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z289,(R (R (R Z4778 u12 12) u76 76) u114 114),Z289,Z289⟩,⟨Z1114,Z5215,Z1114,Z1114⟩,⟨Z2080,Z6724,Z2080,Z2080⟩,⟨(R (R Z3118 u122 122) u128 128),Z7605,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4872 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),Z5338,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u36 Z2250 36),Z6834,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3550⟩,⟨⟨(R u7 Z707 7),Z4966,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u95 Z1600 95),Z5491,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6966,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4516,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 Z981 28),Z5118,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5766,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2878,Z7327,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4799 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),Z5240,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2131,Z6756,Z2131,Z2131⟩,⟨Z3337,Z7639,Z3337,Z3337⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4899 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 Z1344 28),Z5371,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6868,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3615⟩,⟨⟨Z774,Z4988,Z774,Z774⟩,⟨(R u1 Z1672 1),Z5548,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u115 Z2548 115) 121),Z7054,(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,Z3858⟩⟩,⟨⟨⟨Z87,(R (R Z4740 u12 12) u76 76),Z87,Z87⟩,⟨(R Z1020 u92 92),(R Z5159 u114 114),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1993 7),(R Z5803 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),(R Z7472 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4819 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1210,Z5275,Z1210,Z1210⟩,⟨Z2189,Z6789,Z2189,Z2189⟩,⟨Z3413,Z7798,Z3413,Z3413⟩⟩,⟨⟨Z599,Z4922,Z599,Z599⟩,⟨(R u28 Z1409 28),Z5394,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u126 (R u110 Z2388 110) 126),Z6887,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3675⟩,⟨⟨(R u1 Z823 1),Z5029,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1743,Z5605,Z1743,Z1743⟩,⟨(R u115 Z2649 115),Z7113,(R u115 Z2649 115),(R u115 Z2649 115)⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4759 u12 12) u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1074,Z5195,Z1074,Z1074⟩,⟨Z2038,Z5847,Z2038,Z2038⟩,⟨Z3018,(R Z7520 u52 52),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4851 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1230,Z5313,Z1230,Z1230⟩,⟨Z2230,Z6811,Z2230,Z2230⟩,⟨Z3473,(R Z7840 u52 52),Z3473,Z3473⟩⟩,⟨⟨Z657,Z4943,Z657,Z657⟩,⟨(R u62 Z1507 62),Z5434,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2432,Z6918,Z2432,Z2432⟩,Z3756⟩,⟨⟨Z884,Z5060,Z884,Z884⟩,⟨(R u36 Z1825 36),(R Z5632 u114 114),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u115 Z2701 115),Z7199,(R u115 Z2701 115),(R u115 Z2701 115)⟩,(R (R Z4012 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4148,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u115 Z947 115),(R Z5096 u114 114),(R u115 Z947 115),(R u115 Z947 115)⟩,⟨Z1920,(R Z5740 u114 114),Z1920,Z1920⟩,⟨(R u63 Z2834 63),Z7287,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z294,(R (R Z4784 u12 12) u76 76),Z294,Z294⟩,⟨(R (R Z1127 u94 94) u118 118),Z5222,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 Z2086 57),(R Z6729 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z7609,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z436,(R (R (R Z4877 u12 12) u76 76) u114 114),Z436,Z436⟩,⟨(R u28 Z1290 28),Z5344,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u36 Z2259 36),Z6838,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3569⟩,⟨⟨(R u7 Z720 7),Z4972,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u95 Z1604 95) u127 127),(R Z5497 u114 114),(R (R u95 Z1604 95) u127 127),(R (R u95 Z1604 95) u127 127)⟩,⟨Z2487,(R Z6980 u52 52),Z2487,Z2487⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4554,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z997,Z5141,Z997,Z997⟩,⟨(R u110 Z1955 110),Z5772,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7381 u52 52),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4804 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5245,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R Z2157 u46 46),Z6761,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3355,Z7672,Z3355,Z3355⟩⟩,⟨⟨(R Z514 u12 12),Z4906,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u95 Z1384 95),(R Z5376 u114 114),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u110 Z2326 110),Z6874,(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3645⟩,⟨⟨Z787,Z5008,Z787,Z787⟩,⟨(R u65 Z1695 65),Z5568,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2581 u52 52) u54 54),Z7065,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4744 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,Z5168,Z1032,Z1032⟩,⟨(R u71 Z2007 71),Z5814,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7490,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4824 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1217,Z5288,Z1217,Z1217⟩,⟨Z2209,Z6794,Z2209,Z2209⟩,⟨Z3427,Z7809,Z3427,Z3427⟩⟩,⟨⟨Z625,Z4927,Z625,Z625⟩,⟨(R u28 (R Z1417 u12 12) 28),Z5400,(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z6893,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3708⟩,⟨⟨(R u65 Z847 65),Z5034,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5610,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u115 Z2656 115),Z7147,(R u115 Z2656 115),(R u115 Z2656 115)⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4764 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1078,Z5200,Z1078,Z1078⟩,⟨(R u36 Z2047 36),(R Z5858 u114 114),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7554,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4856 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1234,(R Z5321 u114 114),Z1234,Z1234⟩,⟨Z2236,Z6815,Z2236,Z2236⟩,⟨Z3501,(R Z7849 u52 52),Z3501,Z3501⟩⟩,⟨⟨Z669,Z4948,Z669,Z669⟩,⟨(R u62 Z1515 62),Z5460,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2449,Z6926,Z2449,Z2449⟩,Z3761⟩,⟨⟨Z901,Z5066,Z901,Z901⟩,⟨(R u36 Z1833 36),(R Z5640 u114 114),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2735,Z7219,Z2735,Z2735⟩,(R (R Z4022 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32619 ok32619)
