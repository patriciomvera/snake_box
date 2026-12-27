import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s38487 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359079) (lf 8560262135479863541828) (lf 57349)) (node (lf 6375858207) (lf 954846691000483864) (lf 6375858207) (lf 6375858207)) (node (lf 7047159889) (lf 954875278302806092) (lf 7047159889) (lf 7047159889)) (node (lf 108203214755541699262988326) (lf 675614713043927048) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 221195) (lf 774704907143184412) (lf 221195) (lf 221195)) (node (lf 58827831894059) (lf 8486457122796149047324) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893198023) (lf 1035951066711900256) (lf 13893198023) (lf 13893198023)) (node (lf 132507192058063) (lf 8560262102494514708488) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10403094675) (lf 1035933474257109003) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 1035922479141044268) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 137998775877654) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958525) (lf 999880487445200916) (lf 958525) (lf 958525))) (node (node (lf 1677893641) (lf 136347495776267) (lf 1677893641) (lf 1677893641)) (node (lf 12953575611) (lf 9150449853951027707962) (lf 12953575611) (lf 12953575611)) (node (lf 1558295504352788506) (lf 1130517867088445482) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375405) (lf 8191264180520473935898) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204359) (lf 3506545) (lf 8560262138778398425162) (lf 1204359)) (node (lf 87046201075363972919787536) (lf 1116976278525526040) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 99740291233317385855918090) (lf 8855473095452583051340) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9076870068535266394278) (lf 738665108095631368) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112711552835717) (lf 85771235967004) (lf 112711552835717) (lf 112711552835717)) (node (lf 33538124898317) (lf 1008892085552283676) (lf 33538124898317) (lf 33538124898317)) (node (lf 132505178595533) (lf 138003608412254) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194345) (lf 7969660049559096819724) (lf 16175194345) (lf 16175194345))) (node (node (lf 83418980840616371656237060) (lf 1008922871206674443) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16577257623) (lf 7527136372163099492404) (lf 16577257623) (lf 16577257623)) (node (lf 9076798002144061571270) (lf 1130496975293464602) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227907) (lf 8560262109091584475156) (lf 3227907) (lf 3227907))) (node (node (lf 1269787) (lf 9150287705672744402968) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 1080966172667232314) (lf 13356277955) (lf 13356277955)) (node (lf 123710025162911) (lf 1130522266879852612) (lf 123710025162911) (lf 123710025162911)) (node (lf 3277119) (lf 7305658340891777351716) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630618117) (lf 3391869) (lf 4630618117) (lf 4630618117)) (node (lf 15235113123) (lf 7896017197248293535772) (lf 15235113123) (lf 15235113123)) (node (lf 12249124496039062568972) (lf 8486511196778003169364) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175145191) (lf 7231871349203642138632) (lf 16175145191) (lf 16175145191))) (node (node (lf 1433745) (lf 963869285364187188) (lf 1433745) (lf 1433745)) (node (lf 1433767) (lf 8486313016404165951532) (lf 1433767) (lf 1433767)) (node (lf 14430150867) (lf 1130525561388253192) (lf 14430150867) (lf 14430150867)) (node (lf 2056419) (lf 747674506507845644) (lf 2056419) (lf 2056419))) (node (node (lf 117110136283269) (lf 117656804737110) (lf 117110136283269) (lf 117110136283269)) (node (lf 991257) (lf 9150503893848021368884) (lf 991257) (lf 991257)) (node (lf 66526426882073) (lf 138001997414432) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293455) (lf 7305793441184017317910) (lf 3293455) (lf 3293455))) (node (node (lf 837755303000948874) (lf 810731501850624024) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 117111747289221) (lf 8486421113790339317824) (lf 117111747289221) (lf 117111747289221)) (node (lf 123710025179345) (lf 999913474338046032) (lf 123710025179345) (lf 123710025179345)) (node (lf 3342667) (lf 8560181054193896308774) (lf 3342667) (lf 3342667)))) (node (node (node (lf 581639) (lf 810731505138958360) (lf 581639) (lf 581639)) (node (lf 319525) (lf 7527136358968959959068) (lf 319525) (lf 319525)) (node (lf 990906280989720716) (lf 8855446079352376918102) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7315742797) (lf 7674728314962298044424) (lf 7315742797) (lf 7315742797))) (node (node (lf 2214731785) (lf 1116991671687872523) (lf 2214731785) (lf 2214731785)) (node (lf 105564794618000) (lf 918828888023990316) (lf 105564794618000) (lf 105564794618000)) (node (lf 117112149942421) (lf 1130517865075179532) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798679) (lf 675621310113693716) (lf 7986798679) (lf 7986798679))) (node (node (lf 14429659287) (lf 123152416636939) (lf 14429659287) (lf 14429659287)) (node (lf 1126002723126591642) (lf 98963160776756) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 136903762043033) (lf 1130525563267301412) (lf 136903762043033) (lf 136903762043033)) (node (lf 3391773) (lf 909811792090497050) (lf 3391773) (lf 3391773))) (node (node (lf 121506572181645) (lf 864774697379168280) (lf 121506572181645) (lf 121506572181645)) (node (lf 5436399685) (lf 9150548936441364922432) (lf 5436399685) (lf 5436399685)) (node (lf 15638225093) (lf 7305541231908302716936) (lf 15638225093) (lf 15638225093)) (node (lf 3473751) (lf 8560262121186212380714) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 155659) (lf 3391851) (lf 8191264204709729747014) (lf 155659)) (node (lf 12819095703) (lf 8265105198911463276568) (lf 12819095703) (lf 12819095703)) (node (lf 12101532535098593296452) (lf 8265105227498765598796) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 135805726957799) (lf 7674521149379438624776) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1269899) (lf 918820090991050759) (lf 1269899) (lf 1269899)) (node (lf 90068884532267569981440010) (lf 963856088204754972) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714439) (lf 1117015860944126048) (lf 16040714439) (lf 16040714439)) (node (lf 1080995317645164718) (lf 8781695088973470040072) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12013723795) (lf 1116998270033264704) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025196665124454420) (lf 9150593961442522431532) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441748167) (lf 1130507970141470742) (lf 119311441748167) (lf 119311441748167)) (node (lf 2048220) (lf 7453367392674450538516) (lf 2048220) (lf 2048220))) (node (node (lf 5972959257) (lf 6346382606463792283672) (lf 5972959257) (lf 5972959257)) (node (lf 12819325087) (lf 8265096210403906191418) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 1130531061228175402) (lf 14832804045) (lf 14832804045)) (node (lf 3424565) (lf 882796790993436704) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3506547) (lf 8560289163674697580624) (lf 1335435)) (node (lf 2885984291) (lf 7084324429206577840156) (lf 2885984291) (lf 2885984291)) (node (lf 927853687049044106) (lf 9150666036628746534988) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9076870067985174806694) (lf 936823494652723208) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046280383705464964) (lf 810742500255236140) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11611234445) (lf 8855473069064303984668) (lf 11611234445) (lf 11611234445)) (node (lf 132505178579089) (lf 1130485978969063432) (lf 132505178579089) (lf 132505178579089)) (node (lf 958563) (lf 7231799293808627335180) (lf 958563) (lf 958563))) (node (node (lf 99516339626131) (lf 1080980467862077524) (lf 99516339626131) (lf 99516339626131)) (node (lf 135251876954262) (lf 8265006135112823734324) (lf 135251876954262) (lf 135251876954262)) (node (lf 9076798002144061472918) (lf 1130514567479771162) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3350935) (lf 8191048005539336503318) (lf 3350935) (lf 3350935))) (node (node (lf 50031738724379) (lf 7527046284777389129752) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624729795) (lf 8855446063959214129210) (lf 13624729795) (lf 13624729795)) (node (lf 123160269275294) (lf 1130517868967493702) (lf 123160269275294) (lf 123160269275294)) (node (lf 3547567) (lf 7969759141945038684196) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3506557) (lf 11074084997) (lf 11074084997)) (node (lf 11611185315) (lf 810733701947621404) (lf 11611185315) (lf 11611185315)) (node (lf 114912724082829) (lf 1035944469642133588) (lf 114912724082829) (lf 114912724082829)) (node (lf 136355549880550) (lf 8191102041038283653128) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1695883) (lf 1008905281637974068) (lf 1695883) (lf 1695883)) (node (lf 12819226795) (lf 7084387488397454164012) (lf 12819226795) (lf 12819226795)) (node (lf 14430134419) (lf 1130485979237498892) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 972854491231813644) (lf 1859763) (lf 1859763))) (node (node (lf 7822230218758660702340) (lf 123154631229530) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 33539064422427) (lf 8486457135990288580660) (lf 33539064422427) (lf 33539064422427)) (node (lf 8120901717) (lf 138003205521440) (lf 8120901717) (lf 8120901717)) (node (lf 3211543) (lf 7969885235038023893014) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236557) (lf 8855247886883911794712) (lf 18143888236557) (lf 18143888236557)) (node (lf 1630279) (lf 7896161332227578953792) (lf 1630279) (lf 1630279)) (node (lf 123709958095056) (lf 1130534362313244752) (lf 123709958095056) (lf 123709958095056)) (node (lf 3490125) (lf 8560226090190170095654) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1630343) (lf 963853892201398296) (lf 1630343) (lf 1630343)) (node (lf 860199) (lf 8486367050803601473564) (lf 860199) (lf 860199)) (node (lf 6376005711) (lf 1117010363385987158) (lf 6376005711) (lf 6376005711)) (node (lf 7315497005) (lf 7674737322161552801800) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187981) (lf 1008908577555300359) (lf 1187981) (lf 1187981)) (node (lf 131954281644176) (lf 9150503889449974857772) (lf 131954281644176) (lf 131954281644176)) (node (lf 121510330671253) (lf 1130488178797658132) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 6125012668180596998164) (lf 16577781975) (lf 16577781975))) (node (node (lf 1253401) (lf 1117015860944044043) (lf 1253401) (lf 1253401)) (node (lf 4094124061) (lf 1008905279691817012) (lf 4094124061) (lf 4094124061)) (node (lf 136904298930329) (lf 1130507971215212582) (lf 136904298930329) (lf 136904298930329)) (node (lf 3178785) (lf 7231871359099246788634) (lf 3178785) (lf 3178785))) (node (node (lf 990878240020267148) (lf 8855301930079440338968) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5973352519) (lf 1080969471202115648) (lf 5973352519) (lf 5973352519)) (node (lf 15571108036) (lf 8559919828922833928200) (lf 15571108036) (lf 15571108036)) (node (lf 3440987) (lf 7674737351848366751806) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548899) (lf 3211631) (lf 8781587036667273412678) (lf 548899)) (node (lf 35736342732825) (lf 1008889885857890328) (lf 35736342732825) (lf 35736342732825)) (node (lf 1663051) (lf 1008918473160212556) (lf 1663051) (lf 1663051)) (node (lf 128108608413863) (lf 8781325793804024987656) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 42334217805837) (lf 85771235835932) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816082649251) (lf 8855401011470265925660) (lf 102816082649251) (lf 102816082649251)) (node (lf 6510223439) (lf 1117024657037197418) (lf 6510223439) (lf 6510223439)) (node (lf 1974385) (lf 6051198665889813790732) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 112159515033676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517749035156) (lf 9150666019036560490540) (lf 99517749035156) (lf 99517749035156)) (node (lf 135804250415303) (lf 1130517865746268182) (lf 135804250415303) (lf 135804250415303)) (node (lf 7449862207) (lf 8560181044298291658772) (lf 7449862207) (lf 7449862207))) (node (node (lf 119307280507017) (lf 7526974227183351070744) (lf 119307280507017) (lf 119307280507017)) (node (lf 1441187619047702560) (lf 9150539925943575281722) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1826911) (lf 1130514569895690302) (lf 1826911) (lf 1826911)) (node (lf 3309881) (lf 972885277557686304) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1597603) (lf 3424633) (lf 8781650096957661364312) (lf 1597603)) (node (lf 11208532131) (lf 8264916049926136627228) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 963886875604074580) (lf 1679437) (lf 1679437)) (node (lf 7584161895) (lf 6125057697579801018376) (lf 7584161895) (lf 7584161895))) (node (node (lf 647185) (lf 1116987274916986924) (lf 647185) (lf 647185)) (node (lf 1433647) (lf 9150666010240467468316) (lf 1433647) (lf 1433647)) (node (lf 1080978823360118928) (lf 1130494775062216712) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 974899) (lf 6051225687487578062860) (lf 974899) (lf 974899))) (node (node (lf 99516339658901) (lf 117656804606038) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362510361) (lf 9150449850652492824628) (lf 4362510361) (lf 4362510361)) (node (lf 5973401685) (lf 1130525562596212762) (lf 5973401685) (lf 5973401685)) (node (lf 3383707) (lf 936831191234117654) (lf 3383707) (lf 3383707))) (node (node (lf 85232590831888008332066826) (lf 774702705905336344) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235375299) (lf 9150620990736868098106) (lf 15235375299) (lf 15235375299)) (node (lf 53332690018385) (lf 1130534361642156102) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260743) (lf 8191327236412815376420) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221601413) (lf 3408255) (lf 13221601413) (lf 13221601413)) (node (lf 12148056197) (lf 7822257242551085383708) (lf 12148056197) (lf 12148056197)) (node (lf 121510062301381) (lf 1117009263874359380) (lf 121510062301381) (lf 121510062301381)) (node (lf 61030076604459) (lf 7674611221371986198536) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433759) (lf 98963160465415) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 8855274919476792344620) (lf 16040583343) (lf 16040583343)) (node (lf 12544308436063486623812) (lf 1130494775330652172) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 958549) (lf 7453250294686092181516) (lf 958549) (lf 958549))) (node (node (lf 10256524826167014998022) (lf 7114276875) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11584834534455804051482) (lf 963869282344288308) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6510288921) (lf 138004682096672) (lf 6510288921) (lf 6510288921)) (node (lf 3326231) (lf 8191327228716233981974) (lf 3326231) (lf 3326231))) (node (node (lf 18143888187405) (lf 837753099614896152) (lf 18143888187405) (lf 18143888187405)) (node (lf 127007486173379) (lf 954868681233039424) (lf 127007486173379) (lf 127007486173379)) (node (lf 7181492323) (lf 1130534363252768862) (lf 7181492323) (lf 7181492323)) (node (lf 3391829) (lf 8781623047872106397734) (lf 3391829) (lf 3391829)))) (node (node (node (lf 204809) (lf 1035911486239457304) (lf 204809) (lf 204809)) (node (lf 7046733833) (lf 8265060165114212745244) (lf 7046733833) (lf 7046733833)) (node (lf 7449731147) (lf 1080987063388209242) (lf 7449731147) (lf 7449731147)) (node (lf 7584211047) (lf 8781541966586139164680) (lf 7584211047) (lf 7584211047))) (node (node (lf 1712273) (lf 102263641948218) (lf 1712273) (lf 1712273)) (node (lf 12550840499) (lf 954857686116761644) (lf 12550840499) (lf 12550840499)) (node (lf 990909030104334484) (lf 1130507970007253012) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121032793) (lf 8781343814799604269076) (lf 8121032793) (lf 8121032793))) (node (node (lf 18143619768329) (lf 1080990363466727526) (lf 18143619768329) (lf 18143619768329)) (node (lf 4094074925) (lf 8855473082258443518004) (lf 4094074925) (lf 4094074925)) (node (lf 1117012018962530456) (lf 1130522264866586662) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3211559) (lf 8191120065332397817882) (lf 3211559) (lf 3211559))) (node (node (lf 2214846487) (lf 8265060162915189489688) (lf 2214846487) (lf 2214846487)) (node (lf 5973270537) (lf 8855446067257749012544) (lf 5973270537) (lf 5973270537)) (node (lf 15570862244) (lf 666607513789169672) (lf 15570862244) (lf 15570862244)) (node (lf 3277151) (lf 8191246189211708604484) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 8560289158177139441734) (lf 1204357)) (node (lf 87045020344130017658339344) (lf 8855446045267516456984) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 58829979639883) (lf 8486511192379956658252) (lf 58829979639883) (lf 58829979639883)) (node (lf 135805726941351) (lf 6272586614173472079880) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 95118293082253) (lf 1035913683047514123) (lf 95118293082253) (lf 95118293082253)) (node (lf 837764100167843978) (lf 85769021243420) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7584096337) (lf 137999716098084) (lf 7584096337) (lf 7584096337)) (node (lf 1657386792662171728) (lf 7231790286609372577804) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 46731190542357) (lf 963886877550231636) (lf 46731190542357) (lf 46731190542357)) (node (lf 12013854871) (lf 8264979113515059462196) (lf 12013854871) (lf 12013854871)) (node (lf 122609976631447) (lf 1130534358420930582) (lf 122609976631447) (lf 122609976631447)) (node (lf 210014103650366) (lf 8191291198819703324692) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 118757524684948) (lf 8264843990133075312664) (lf 118757524684948) (lf 118757524684948)) (node (lf 5033730115) (lf 9150548933142830039098) (lf 5033730115) (lf 5033730115)) (node (lf 6510338127) (lf 1130531062570352702) (lf 6510338127) (lf 6510338127)) (node (lf 3473723) (lf 999913472794427424) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409359877) (lf 3539321) (lf 1409359877) (lf 1409359877)) (node (lf 11476983971) (lf 6862999529118679597084) (lf 11476983971) (lf 11476983971)) (node (lf 42336231399437) (lf 1035944469373599828) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121098345) (lf 7969732104954111623176) (lf 8121098345) (lf 8121098345))) (node (node (lf 81605370723245044590002182) (lf 864790093830291508) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 7822230229749414133804) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 1130512367248523272) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 7305604284502109274124) (lf 2056439) (lf 2056439))) (node (node (lf 117110136316053) (lf 1008923973604081750) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120606745) (lf 8265060178308352278580) (lf 8120606745) (lf 8120606745)) (node (lf 66526963769431) (lf 137999849668640) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162383) (lf 6272640665065582018582) (lf 3162383) (lf 3162383))) (node (node (lf 102814874558611) (lf 7084360455804573614104) (lf 102814874558611) (lf 102814874558611)) (node (lf 117111747289283) (lf 7822338327135587500096) (lf 117111747289283) (lf 117111747289283)) (node (lf 1585320401457315920) (lf 1130531063375659082) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457353) (lf 7674728331454972461094) (lf 3457353) (lf 3457353)))) (node (node (node (lf 7231862348606289805445) (lf 102263909990407) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745419427) (lf 8486340029205837201436) (lf 11745419427) (lf 11745419427)) (node (lf 990906280989769924) (lf 1080981565830021206) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 13355938164705535279146) (lf 7305766411889671651336) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1187857) (lf 1080962874132037643) (lf 1187857) (lf 1187857)) (node (lf 12953428113) (lf 8265006130714777223212) (lf 12953428113) (lf 12953428113)) (node (lf 12544308436063486509076) (lf 1130511268005314572) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8121147495) (lf 8191264172823892541452) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256777031044682629126) (lf 136348770959450) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015911211163) (lf 8855401024664405458996) (lf 105015911211163) (lf 105015911211163)) (node (lf 136903762043093) (lf 1130511269615927332) (lf 136903762043093) (lf 136903762043093)) (node (lf 3277083) (lf 747682203089240090) (lf 3277083) (lf 3277083))) (node (node (lf 10478020867438799912972) (lf 9150422813661565763608) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1035941177349128326) (lf 8265105220901695832128) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1859779) (lf 5682227753418909384712) (lf 1859779) (lf 1859779)) (node (lf 3539285) (lf 7674737340853250474026) (lf 3539285) (lf 3539285)))) (node (node (node (lf 83572078723204) (lf 83572212711448) (lf 83572078723204) (lf 83572078723204)) (node (lf 32438747504683) (lf 9150503880653881835548) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027448523) (lf 1117019159478976602) (lf 14027448523) (lf 14027448523)) (node (lf 7449960527) (lf 8191291192222633558024) (lf 7449960527) (lf 7449960527))) (node (node (lf 1812127763) (lf 1116994971498381370) (lf 1812127763) (lf 1812127763)) (node (lf 1466531) (lf 8265105209906579554348) (lf 1466531) (lf 1466531)) (node (lf 52232775720983) (lf 1130517865612050452) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712122584) (lf 891794094777696276) (lf 16712122584) (lf 16712122584))) (node (node (lf 48929945346057) (lf 1117019159478976523) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362592315) (lf 9150666023434607001652) (lf 4362592315) (lf 4362592315)) (node (lf 50033349713947) (lf 1130507971483648042) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522857) (lf 8781532969282489057306) (lf 3522857) (lf 3522857))) (node (node (lf 4228112411) (lf 7896161310237346398232) (lf 4228112411) (lf 4228112411)) (node (lf 5436383241) (lf 1080969471202246720) (lf 5436383241) (lf 5436383241)) (node (lf 57731273252903) (lf 7969660047360073564168) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440993) (lf 8191291225207982391364) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 155653) (lf 3424615) (lf 8560289157077627813956) (lf 155653)) (node (lf 10671579287) (lf 8855392002071987912728) (lf 10671579287) (lf 10671579287)) (node (lf 5973352457) (lf 8855392030659290234956) (lf 5973352457) (lf 5973352457)) (node (lf 108203214782563847118569510) (lf 6124994647185017716744) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 352267) (lf 810733703893778460) (lf 352267) (lf 352267)) (node (lf 90067113590792198824411146) (lf 954848890023739420) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 8855473106447699329120) (lf 14966972619) (lf 14966972619)) (node (lf 132507192058031) (lf 8781623031379431981064) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013707411) (lf 1080969471201902599) (lf 12013707411) (lf 12013707411)) (node (lf 3557187605) (lf 94565114265644) (lf 3557187605) (lf 3557187605)) (node (lf 103367511405016791359471638) (lf 1130493676490096662) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 892989) (lf 1071938082556870676) (lf 892989) (lf 892989))) (node (node (lf 5972893717) (lf 136348770959466) (lf 5972893717) (lf 5972893717)) (node (lf 12953575599) (lf 918836584605384762) (lf 12953575599) (lf 12953575599)) (node (lf 15101305045) (lf 972870985852846122) (lf 15101305045) (lf 15101305045)) (node (lf 3440941) (lf 8191327230915257237530) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335431) (lf 3359091) (lf 8191327260602071187536) (lf 1335431)) (node (lf 87046201075363972785569808) (lf 9150666008041444212760) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 99740291233317385788735498) (lf 9150621000632472748108) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8781695141208057757862) (lf 747672307484590088) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 112711552966797) (lf 1080949679992307723) (lf 112711552966797) (lf 112711552966797)) (node (lf 11068532865973856059428) (lf 8855446047466539712540) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 132506252353743) (lf 138004682154094) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194321) (lf 8191020978444014092300) (lf 16175194321) (lf 16175194321))) (node (node (lf 86321931657363) (lf 1008922874092453972) (lf 86321931657363) (lf 86321931657363)) (node (lf 104465551376534) (lf 7822284277342989189172) (lf 104465551376534) (lf 104465551376534)) (node (lf 8191327264458147414166) (lf 1130507970409906202) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3252619) (lf 8781623037976501747732) (lf 3252619) (lf 3252619))) (node (node (lf 50029859676187) (lf 6641602569237720039448) (lf 50029859676187) (lf 50029859676187)) (node (lf 13624713411) (lf 1116994970223067194) (lf 13624713411) (lf 13624713411)) (node (lf 123160269340878) (lf 1130525565414785092) (lf 123160269340878) (lf 123160269340878)) (node (lf 3309887) (lf 7674593222366639472676) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (node (lf 8338730055520019054755) (lf 810733700873879580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249124497688531337228) (lf 1008922871877861460) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16712016103) (lf 7305658325498614562824) (lf 16712016103) (lf 16712016103))) (node (node (lf 1695889) (lf 963869285632622644) (lf 1695889) (lf 1695889)) (node (lf 1564847) (lf 810742498040643628) (lf 1564847) (lf 1564847)) (node (lf 14295916739) (lf 1130531058946473992) (lf 14295916739) (lf 14295916739)) (node (lf 2056403) (lf 882782497342226444) (lf 2056403) (lf 2056403))) (node (node (lf 6641530511650192507012) (lf 1080981567373705302) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1405189058732654616) (lf 7896161325630509187124) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 6510288981) (lf 138002265882656) (lf 6510288981) (lf 6510288981)) (node (lf 3326223) (lf 7453367393773962166294) (lf 3326223) (lf 3326223))) (node (node (lf 837756402512576650) (lf 8264952076524132401176) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13758931077) (lf 918839884214009920) (lf 13758931077) (lf 13758931077)) (node (lf 123709890961617) (lf 1130525566220091472) (lf 123709890961617) (lf 123709890961617)) (node (lf 3375437) (lf 8781541983078813581350) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1122439) (lf 837753102903230488) (lf 1122439) (lf 1122439)) (node (lf 2617548809) (lf 7822284264148849655836) (lf 2617548809) (lf 2617548809)) (node (lf 1695823) (lf 9150593984532266614870) (lf 1695823) (lf 1695823)) (node (lf 7315742765) (lf 7969876220142187741192) (lf 7315742765) (lf 7315742765))) (node (node (lf 5435957257) (lf 1116991672963498036) (lf 5435957257) (lf 5435957257)) (node (lf 131954281660588) (lf 8265060173910305767468) (lf 131954281660588) (lf 131954281660588)) (node (lf 121510599237829) (lf 1130525561656688652) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130791) (lf 7674521155976508391444) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642899) (lf 1080987064931844192) (lf 14429642899) (lf 14429642899)) (node (lf 4362575931) (lf 1080962874132348980) (lf 4362575931) (lf 4362575931)) (node (lf 136904298930389) (lf 1130531060825522212) (lf 136904298930389) (lf 136904298930389)) (node (lf 3440925) (lf 936833390257373210) (lf 3440925) (lf 3440925))) (node (node (lf 86321998758028) (lf 8265006119719660945432) (lf 86321998758028) (lf 86321998758028)) (node (lf 5973270597) (lf 1008911876090445888) (lf 5973270597) (lf 5973270597)) (node (lf 15638225061) (lf 7453115184498247565320) (lf 15638225061) (lf 15638225061)) (node (lf 3490135) (lf 7305793463174249873470) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286731) (lf 3441003) (lf 7969930297422576746566) (lf 286731)) (node (lf 14966579351) (lf 8486466127796380549144) (lf 14966579351) (lf 14966579351)) (node (lf 12101532535097922191368) (lf 8486466156383682871372) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 131407277777095) (lf 7969669054559328321544) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1400971) (lf 954848891969896476) (lf 1400971) (lf 1400971)) (node (lf 96218878664867) (lf 8265105201110486532124) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040845519) (lf 9150666047623862812768) (lf 16040845519) (lf 16040845519)) (node (lf 131957436039342) (lf 5534689831825006821388) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 14161207443) (lf 112159514902604) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 9150620983040286703660) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748119) (lf 1130511268676403222) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986864223) (lf 7674728321559367811092) (lf 7986864223) (lf 7986864223))) (node (node (lf 5972893705) (lf 6641530511643681980440) (lf 5972893705) (lf 5972893705)) (node (lf 864796144299262110) (lf 8486457139288823463994) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14832803997) (lf 1130534359763107882) (lf 14832803997) (lf 14832803997)) (node (lf 3522869) (lf 936839987327189024) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597579) (lf 3252619) (lf 8781650092559614853200) (lf 1597579)) (node (lf 2886000675) (lf 7822194192156302082076) (lf 2886000675) (lf 2886000675)) (node (lf 113263389532298) (lf 963886874530332756) (lf 113263389532298) (lf 113263389532298)) (node (lf 1908841) (lf 972852292208558088) (lf 1908841) (lf 1908841))) (node (node (lf 7527046286980976582794) (lf 837764098019508268) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 95119232770189) (lf 9150620974244193681436) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353681) (lf 1130488177992351752) (lf 132506252353681) (lf 132506252353681)) (node (lf 958547) (lf 7453160222693544607756) (lf 958547) (lf 958547))) (node (node (lf 117108525670547) (lf 1080980466318344203) (lf 117108525670547) (lf 117108525670547)) (node (lf 135252682260630) (lf 8486367063997741006900) (lf 135252682260630) (lf 135252682260630)) (node (lf 9076798001593970114710) (lf 1130517866014703642) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3449251) (lf 8781343815899115896854) (lf 3449251) (lf 3449251))) (node (node (lf 50031738740763) (lf 7822194189957278826520) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161600707) (lf 9150593969139103825978) (lf 14161600707) (lf 14161600707)) (node (lf 1008928926440472734) (lf 1130522267014070342) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3162439) (lf 7969903257133114802212) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221568645) (lf 3539325) (lf 13221568645) (lf 13221568645)) (node (lf 12148056227) (lf 8855247889082935050268) (lf 12148056227) (lf 12148056227)) (node (lf 121509793849541) (lf 8855473099850629562452) (lf 121509793849541) (lf 121509793849541)) (node (lf 61030211084387) (lf 8560036922513145774088) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 1302663) (lf 1008905279020367883) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 7896044227642150830124) (lf 16040452267) (lf 16040452267)) (node (lf 963886882651390098) (lf 1130488178260787212) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1728691) (lf 6272631652368769122316) (lf 1728691) (lf 1728691))) (node (node (lf 7822230220957683957892) (lf 126450683035659) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638576050203) (lf 954862084163272756) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973385241) (lf 122053643190304) (lf 5973385241) (lf 5973385241)) (node (lf 3227927) (lf 8191246163922941165590) (lf 3227927) (lf 3227927))) (node (node (lf 33537319477275) (lf 9150395792063801491480) (lf 33537319477275) (lf 33537319477275)) (node (lf 6912925767) (lf 954868680159297600) (lf 6912925767) (lf 6912925767)) (node (lf 123709958062288) (lf 1130525566756962392) (lf 123709958062288) (lf 123709958062288)) (node (lf 3178833) (lf 8781587019075087368230) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122313) (lf 83571944144920) (lf 1122313) (lf 1122313)) (node (lf 7046750217) (lf 864776897476165660) (lf 7046750217) (lf 7046750217)) (node (lf 7449747535) (lf 9150666042126304673878) (lf 7449747535) (lf 7449747535)) (node (lf 1957999) (lf 7969885227341442498568) (lf 1957999) (lf 1957999))) (node (node (lf 14026940557) (lf 1008908580441292858) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 7896161321232462676012) (lf 1466419) (lf 1466419)) (node (lf 990910679573217476) (lf 137998641659924) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2023655) (lf 7231817312605183361044) (lf 2023655) (lf 2023655))) (node (node (lf 18143619768341) (lf 1117015862219309152) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362575925) (lf 8855446060660679245876) (lf 4362575925) (lf 4362575925)) (node (lf 1117015867454570708) (lf 1130512369261789222) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3211553) (lf 7453232287984164061210) (lf 3211553) (lf 3211553))) (node (node (lf 120956816359564) (lf 9150449835259330035736) (lf 120956816359564) (lf 120956816359564)) (node (lf 7047094343) (lf 1116998268757950528) (lf 7047094343) (lf 7047094343)) (node (lf 15571108004) (lf 8781280757807751200776) (lf 15571108004) (lf 15571108004)) (node (lf 3473755) (lf 8560262132181328658494) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 8191327255104513048646) (lf 77978150488493595035746308)) (node (lf 53328528777241) (lf 83569997987864) (lf 53328528777241) (lf 53328528777241)) (node (lf 50033081294923) (lf 112157300310092) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407143526567) (lf 693629111553441800) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 80999653353768227677749252) (lf 1008892084880637959) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6862972516324592599178) (lf 9150548916650155622428) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6510223437) (lf 137997837049864) (lf 6510223437) (lf 6510223437)) (node (lf 62129856946257) (lf 6124985642184786214924) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1220629) (lf 1080976070084001868) (lf 1220629) (lf 1220629)) (node (lf 12148048020) (lf 7084387492795500675124) (lf 12148048020) (lf 12148048020)) (node (lf 119311441649815) (lf 1130522263792844822) (lf 119311441649815) (lf 119311441649815)) (node (lf 210014640652382) (lf 8781541973183208931348) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 119307280490633) (lf 7822122132363240767512) (lf 119307280490633) (lf 119307280490633)) (node (lf 1581246) (lf 963872580879171642) (lf 1581246) (lf 1581246)) (node (lf 53332690034775) (lf 1130517868430622782) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359035) (lf 999906875724562464) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 8781695132953935151192) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 774704904928591900) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921925) (lf 8855401042256591503444) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121032807) (lf 7231862342004387381256) (lf 8121032807) (lf 8121032807))) (node (node (lf 385035) (lf 837768495797583924) (lf 385035) (lf 385035)) (node (lf 3154468903) (lf 6862999537914772619308) (lf 3154468903) (lf 3154468903)) (node (lf 8855446076609906966672) (lf 1130496974085505032) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 811091) (lf 6125012663782550487052) (lf 811091) (lf 811091))) (node (node (lf 117108525703317) (lf 117657073041494) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120705077) (lf 7822338320538517733428) (lf 8120705077) (lf 8120705077)) (node (lf 66526426882133) (lf 1130531060154433562) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178765) (lf 972859988789952534) (lf 3178765) (lf 3178765))) (node (node (lf 85232590957989897477251082) (lf 8855211858086892765208) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8338874188302428700867) (lf 1080966172667363386) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018337) (lf 1130517869235929162) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342663) (lf 8781623046772594769956) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074183301) (lf 3441023) (lf 11074183301) (lf 11074183301)) (node (lf 810742502000967812) (lf 7896044218846057807900) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 114912724033677) (lf 9150666041026793046100) (lf 114912724033677) (lf 114912724033677)) (node (lf 58830516477995) (lf 8560054936911655288840) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695903) (lf 98965107064884) (lf 1695903) (lf 1695903)) (node (lf 12953444525) (lf 9150422824656682041388) (lf 12953444525) (lf 12953444525)) (node (lf 12544308436063486623764) (lf 1130496974353940492) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 958517) (lf 8191120057635816423436) (lf 958517) (lf 958517))) (node (node (lf 84023517438318590189256710) (lf 9329000538) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11584834534455803985946) (lf 8265105214304626065460) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 66526963769369) (lf 1130494776941264932) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162395) (lf 8560262110191096102934) (lf 3162395) (lf 3162395))) (node (node (lf 10478020867438799962132) (lf 8264979098121896673304) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 127008023044291) (lf 8855392024062220468288) (lf 127008023044291) (lf 127008023044291)) (node (lf 6913024067) (lf 1130534363923857512) (lf 6913024067) (lf 6913024067)) (node (lf 3424597) (lf 8560289140584953397286) (lf 3424597) (lf 3424597)))) (node (node (node (lf 684626317392527492) (lf 1035911484024225803) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 860169) (lf 8486421093999130017820) (lf 860169) (lf 860169)) (node (lf 6375989319) (lf 1117015860944044122) (lf 6375989319) (lf 6375989319)) (node (lf 7449960551) (lf 7674755336560062316552) (lf 7449960551) (lf 7449960551))) (node (node (lf 1204243) (lf 102261695397899) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 8855392013067104190508) (lf 12148170915) (lf 12148170915)) (node (lf 990910679573102740) (lf 1130511268542185492) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 13872496543863466164312) (lf 738671705165398036) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214797335) (lf 1080990361923141643) (lf 2214797335) (lf 2214797335)) (node (lf 4094074909) (lf 9150620987438333214772) (lf 4094074909) (lf 4094074909)) (node (lf 1117015867454570648) (lf 1130525563401519142) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3227943) (lf 7453367395972985421850) (lf 3227943) (lf 3227943))) (node (node (lf 4228128799) (lf 918817893981454360) (lf 4228128799) (lf 4228128799)) (node (lf 7047012361) (lf 9150593972437638709312) (lf 7047012361) (lf 7047012361)) (node (lf 1892455) (lf 7231790284410349322248) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 8560181070686570725444) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3441009) (lf 8781650087062056714310) (lf 1335429)) (node (lf 87046200935750735069642768) (lf 9150593950447406153752) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 58829979607107) (lf 1008918473831350348) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407143297191) (lf 7674539163777948139528) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112710479126669) (lf 1035913685531148316) (lf 112710479126669) (lf 112710479126669)) (node (lf 837765199679471754) (lf 1080949679992815644) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6510223377) (lf 138001460928574) (lf 6510223377) (lf 6510223377)) (node (lf 1657386792662138960) (lf 7305577262904345001996) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 46732801155093) (lf 963886877818667092) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819161239) (lf 837768493851426868) (lf 12819161239) (lf 12819161239)) (node (lf 118211661586583) (lf 137999044313114) (lf 118211661586583) (lf 118211661586583)) (node (lf 3187075) (lf 8560226080294565445652) (lf 3187075) (lf 3187075))) (node (node (lf 972861642219094152) (lf 8486204919017992585240) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 5033746499) (lf 1008908577555562554) (lf 5033746499) (lf 5033746499)) (node (lf 6376087639) (lf 1130534361105285182) (lf 6376087639) (lf 6376087639)) (node (lf 3506491) (lf 999917870841004064) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 12013854883) (lf 7084360458003596869660) (lf 12013854883) (lf 12013854883)) (node (lf 44535388872717) (lf 116555346821204) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121098345) (lf 8191093033839028895752) (lf 8121098345) (lf 8121098345))) (node (node (lf 1187979) (lf 954862086109429812) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 7896017206044386557996) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 1130514566271811592) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 7674539165976971395084) (lf 2023651) (lf 2023651))) (node (node (lf 99516339626117) (lf 1035945571099918422) (lf 99516339626117) (lf 99516339626117)) (node (lf 532505) (lf 8486421107193269551156) (lf 532505) (lf 532505)) (node (lf 53332287348761) (lf 138000118136864) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211535) (lf 7453232285785140805654) (lf 3211535) (lf 3211535))) (node (node (lf 6862900449933387776138) (lf 7527082313574408159256) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13758931139) (lf 7896125303430559924288) (lf 13758931139) (lf 13758931139)) (node (lf 1585320401457315872) (lf 1130534361910591562) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162443) (lf 7969876236634862157862) (lf 3162443) (lf 3162443)))) (node (node (node (lf 73735) (lf 702645113813434392) (lf 73735) (lf 73735)) (node (lf 15503515811) (lf 837755299711893532) (lf 15503515811) (lf 15503515811)) (node (lf 936861435992506508) (lf 1117010363385856086) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13355929156955920744490) (lf 7674701293364533772296) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1140957193) (lf 1080962875944468532) (lf 1140957193) (lf 1140957193)) (node (lf 16174817453) (lf 8486367059599694495788) (lf 16174817453) (lf 16174817453)) (node (lf 119311307530437) (lf 891789699885613068) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147479) (lf 8191327223218675843084) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268893331) (lf 1035951068658057312) (lf 10268893331) (lf 10268893331)) (node (lf 1126004372998078634) (lf 9150548929844295155764) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 119311441764505) (lf 1130512369127571492) (lf 119311441764505) (lf 119311441764505)) (node (lf 3293467) (lf 765696601867157530) (lf 3293467) (lf 3293467))) (node (node (lf 86322065875085) (lf 7527136356769936703512) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035945575395639430) (lf 8486466149786613104704) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1859747) (lf 630578716770140168) (lf 1859747) (lf 1859747)) (node (lf 3359063) (lf 8781541985277836836906) (lf 3359063) (lf 3359063)))) (node (node (node (lf 83572548509830) (lf 1080947482513244184) (lf 83572548509830) (lf 83572548509830)) (node (lf 58827026571307) (lf 7896161312436369653788) (lf 58827026571307) (lf 58827026571307)) (node (lf 14027448519) (lf 131948912394330) (lf 14027448519) (lf 14027448519)) (node (lf 7449960495) (lf 8560226073697495678984) (lf 7449960495) (lf 7449960495))) (node (node (lf 3422773267) (lf 963875882433953856) (lf 3422773267) (lf 3422773267)) (node (lf 1466515) (lf 8855401020266358947884) (lf 1466515) (lf 1466515)) (node (lf 48934106488855) (lf 1130525562193559572) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905708339416) (lf 909808493555613716) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 5972893719) (lf 1117019160754192486) (lf 5972893719) (lf 5972893719)) (node (lf 4228341807) (lf 864793389076840506) (lf 4228341807) (lf 4228341807)) (node (lf 1558297154224275530) (lf 1130511270018580522) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162411) (lf 7674737332057157451802) (lf 3162411) (lf 3162411))) (node (node (lf 6375596059) (lf 954846689926742040) (lf 6375596059) (lf 6375596059)) (node (lf 7047159877) (lf 1116998268758081600) (lf 7047159877) (lf 7047159877)) (node (lf 61029808136231) (lf 8191020976244990836744) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473761) (lf 8560226106682844512324) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 286725) (lf 3457383) (lf 8781650085962545086532) (lf 286725)) (node (lf 12819095707) (lf 9150539907251877609496) (lf 12819095707) (lf 12819095707)) (node (lf 7047094281) (lf 9150539935839179931724) (lf 7047094281) (lf 7047094281)) (node (lf 128108608643271) (lf 7231799291609604079624) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 614411) (lf 837755296490422283) (lf 614411) (lf 614411)) (node (lf 90068884478223274941366282) (lf 8855392004271011168284) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 9150621011627589025888) (lf 16040714443) (lf 16040714443)) (node (lf 131957436235982) (lf 8560289124092278980616) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 14161191059) (lf 1080969471201902603) (lf 14161191059) (lf 14161191059)) (node (lf 4094074901) (lf 1116987273641672748) (lf 4094074901) (lf 4094074901)) (node (lf 103367511432038939215052822) (lf 1130494776001740822) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 208914994790460) (lf 8191120062033862934548) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 2214797321) (lf 1117024658043895920) (lf 2214797321) (lf 2214797321)) (node (lf 12953575583) (lf 918836585679126586) (lf 12953575583) (lf 12953575583)) (node (lf 15101305037) (lf 1130522265135022122) (lf 15101305037) (lf 15101305037)) (node (lf 3457325) (lf 8781650062872800903194) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597575) (lf 3424627) (lf 8560262142076933308496) (lf 1597575)) (node (lf 1335331) (lf 6641602571436743295004) (lf 1335331) (lf 1335331)) (node (lf 113813212455107) (lf 1080976068272013388) (lf 113813212455107) (lf 113813212455107)) (node (lf 9076843046387410583718) (lf 882780298318970888) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 6346382602072256233604) (lf 1116978478555529244) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11068532865973856010252) (lf 9150593952646429409308) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 132506252353741) (lf 1130480481410842632) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175145169) (lf 8559955859918876213260) (lf 16175145169) (lf 16175145169))) (node (node (lf 99516071190675) (lf 1035944469373550603) (lf 99516071190675) (lf 99516071190675)) (node (lf 135252682358950) (lf 7896071253637961613364) (lf 135252682358950) (lf 135252682358950)) (node (lf 9076798002144061571222) (lf 1130511268944838682) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260675) (lf 8560289130689348747284) (lf 3260675) (lf 3260675))) (node (node (lf 32437539397651) (lf 6862963498122637312024) (lf 32437539397651) (lf 32437539397651)) (node (lf 14161584323) (lf 8486511182484352008250) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926440472734) (lf 1130534361507938372) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3350935) (lf 8191102056431446442020) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3441021) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 8264952078723155656732) (lf 1351717) (lf 1351717)) (node (lf 114912724082885) (lf 8855446078252865290324) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803303) (lf 7453232278088559411208) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1302667) (lf 98965106933812) (lf 1302667) (lf 1302667)) (node (lf 1958063) (lf 8855247897879028072492) (lf 1958063) (lf 1958063)) (node (lf 14295916691) (lf 1130534357481406472) (lf 14295916691) (lf 14295916691)) (node (lf 2056371) (lf 891789696731185164) (lf 2056371) (lf 2056371))) (node (node (lf 7822122132367603810436) (lf 1117010364392734806) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1531963) (lf 954862083089530932) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 138002668584992) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227925) (lf 7674728322658879438870) (lf 3227925) (lf 3227925))) (node (node (lf 1286173) (lf 8486313005409049673752) (lf 1286173) (lf 1286173)) (node (lf 14295801989) (lf 8855355995265201438784) (lf 14295801989) (lf 14295801989)) (node (lf 1013431976714764496) (lf 1044949470611832912) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3391821) (lf 8560199068592405823526) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1237127) (lf 864774700667502616) (lf 1237127) (lf 1237127)) (node (lf 7046750245) (lf 7896071240443822080028) (lf 7046750245) (lf 7046750245)) (node (lf 5436465227) (lf 9150621006130030886998) (lf 5436465227) (lf 5436465227)) (node (lf 7584194637) (lf 8191237149027105013768) (lf 7584194637) (lf 7584194637))) (node (node (lf 5436088337) (lf 954865384644313146) (lf 5436088337) (lf 5436088337)) (node (lf 131953073684624) (lf 918828889097732140) (lf 131953073684624) (lf 131953073684624)) (node (lf 121510599237781) (lf 1130534357749841932) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712130775) (lf 693635708623208468) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429708439) (lf 1117015860944044039) (lf 14429708439) (lf 14429708439)) (node (lf 4094124085) (lf 1116991671688183860) (lf 4094124085) (lf 4094124085)) (node (lf 123709622493337) (lf 1130534359360454692) (lf 123709622493337) (lf 123709622493337)) (node (lf 3490077) (lf 972862187813208090) (lf 3490077) (lf 3490077))) (node (node (lf 120956816408724) (lf 8486367048604578218008) (lf 120956816408724) (lf 120956816408724)) (node (lf 7047012421) (lf 1035933474257322048) (lf 7047012421) (lf 7047012421)) (node (lf 15235326117) (lf 7674476113383164837896) (lf 15235326117) (lf 15235326117)) (node (lf 3359067) (lf 7674728344649111994430) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286739) (lf 3457387) (lf 8191291226307494019142) (lf 286739)) (node (lf 14966841503) (lf 963853890255241240) (lf 14966841503) (lf 14966841503)) (node (lf 12101532535098593296392) (lf 8855401037858544992332) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 131407277777063) (lf 8191029983444245594120) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1663115) (lf 963856091224653852) (lf 1663115) (lf 1663115)) (node (lf 102816082665643) (lf 8486466129995403804700) (lf 102816082665643) (lf 102816082665643)) (node (lf 8781650092566125297862) (lf 1117019159479009382) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080995317645164718) (lf 5682263784414951669772) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12013756563) (lf 1035940071326973963) (lf 12013756563) (lf 12013756563)) (node (lf 12148162724) (lf 1080958476085968940) (lf 12148162724) (lf 12148162724)) (node (lf 122610110881991) (lf 1130512368188047382) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986864191) (lf 7674737328758622568468) (lf 7986864191) (lf 7986864191))) (node (node (lf 84122774184073) (lf 6862891440528599253016) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581121) (lf 954865382698156090) (lf 1581121) (lf 1581121)) (node (lf 14832738461) (lf 1130511271360757822) (lf 14832738461) (lf 14832738461)) (node (lf 3178809) (lf 891820483057057824) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1335443) (lf 3375481) (lf 8781695128555888640080) (lf 1335443)) (node (lf 3422904355) (lf 7895981168451274506268) (lf 3422904355) (lf 3422904355)) (node (lf 112163810721930) (lf 8265105231896812109908) (lf 112163810721930) (lf 112163810721930)) (node (lf 66528037642343) (lf 999873890375434248) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7527046286980775231620) (lf 1035922479140667403) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11611185293) (lf 1080949679992946716) (lf 11611185293) (lf 11611185293)) (node (lf 1080987069898670284) (lf 137997836353544) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 974947) (lf 7674521151578461880332) (lf 974947) (lf 974947))) (node (node (lf 117110136283283) (lf 1117009264881107028) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989973884518550) (lf 864790091615698996) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1777753) (lf 1130522264061280282) (lf 1777753) (lf 1777753)) (node (lf 3482023) (lf 747680004065984534) (lf 3482023) (lf 3482023))) (node (node (lf 50031738707987) (lf 7895981166252251250712) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235342531) (lf 1035930175990972474) (lf 15235342531) (lf 15235342531)) (node (lf 122609909481630) (lf 1130525565549002822) (lf 122609909481630) (lf 122609909481630)) (node (lf 3211591) (lf 7969930278730879074340) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000375941) (lf 3359103) (lf 10000375941) (lf 10000375941)) (node (lf 12148121765) (lf 9150395794262824747036) (lf 12148121765) (lf 12148121765)) (node (lf 112713566560397) (lf 9150621005030519259220) (lf 112713566560397) (lf 112713566560397)) (node (lf 59930564976683) (lf 8781397851398063046664) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1433735) (lf 1035926879402246196) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 8264979109117012951084) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 137998104789004) (lf 1744981) (lf 1744981)) (node (lf 1126035161941164210) (lf 7231871351402665394188) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 7822230220957885309060) (lf 126453166162010) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 32439015923739) (lf 8855392017465150701620) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426865689) (lf 138003608223776) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277079) (lf 7674755344256643710998) (lf 3277079) (lf 3277079))) (node (node (lf 15944730714125) (lf 7527109335172172431384) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768159698950) (lf 8265096213702441074752) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123709823844560) (lf 1130534362850115672) (lf 123709823844560) (lf 123709823844560)) (node (lf 3342673) (lf 8191327237512327004198) (lf 3342673) (lf 3342673)))) (node (node (node (lf 73733) (lf 1008889888475185176) (lf 73733) (lf 73733)) (node (lf 303113) (lf 8855301932278463594524) (lf 303113) (lf 303113)) (node (lf 5302214727) (lf 1035951066443415642) (lf 5302214727) (lf 5302214727)) (node (lf 62129856929895) (lf 8191246156226359771144) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187977) (lf 1035930175722176523) (lf 1187977) (lf 1187977)) (node (lf 3959857203) (lf 954857685043019820) (lf 3959857203) (lf 3959857203)) (node (lf 990910679573217428) (lf 1130493676355878932) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2023639) (lf 7305604288900155785236) (lf 2023639) (lf 2023639))) (node (node (lf 13745439023113) (lf 126450951569419) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575917) (lf 9150593965840568942644) (lf 4362575917) (lf 4362575917)) (node (lf 1008925627905638552) (lf 1130514568285077542) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3244321) (lf 7674593216869081333786) (lf 3244321) (lf 3244321))) (node (node (lf 1302559) (lf 7822338305145354944536) (lf 1302559) (lf 1302559)) (node (lf 5436399625) (lf 8486511185782886891584) (lf 5436399625) (lf 5436399625)) (node (lf 127558517031076) (lf 5534689829625983565832) (lf 127558517031076) (lf 127558517031076)) (node (lf 3490139) (lf 7674737355146901635140) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1106053) (lf 3342703) (lf 8560262136579375169606) (lf 1106053)) (node (lf 53330676293661) (lf 1116976278525394968) (lf 53330676293661) (lf 53330676293661)) (node (lf 50032947060803) (lf 1080976068271882316) (lf 50032947060803) (lf 50032947060803)) (node (lf 127008828350631) (lf 6051225685288554807304) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81000833945388945089052676) (lf 1008892084880637963) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 783720904639398026) (lf 1008892084881145884) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7583965261) (lf 137998105485324) (lf 7583965261) (lf 7583965261)) (node (lf 13577312605488510992464) (lf 6272559594774731063308) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 29139004465171) (lf 1117004866834595916) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819259559) (lf 7822257255745224917044) (lf 12819259559) (lf 12819259559)) (node (lf 135804250415255) (lf 1130525562327777302) (lf 135804250415255) (lf 135804250415255)) (node (lf 210014640652350) (lf 7674755343157132083220) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 84122707067016) (lf 7895909108658213191704) (lf 84122707067016) (lf 84122707067016)) (node (lf 1597507) (lf 8265105217603160948794) (lf 1597507) (lf 1597507)) (node (lf 6510338139) (lf 1130522266477199422) (lf 6510338139) (lf 6510338139)) (node (lf 3391803) (lf 972886377069330464) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1089541) (lf 3473785) (lf 8781695136252470034526) (lf 1089541)) (node (lf 12013838499) (lf 8855211860285916020764) (lf 12013838499) (lf 12013838499)) (node (lf 59928820162635) (lf 9150548947436481200212) (lf 59928820162635) (lf 59928820162635)) (node (lf 8121032807) (lf 7305649318299359805448) (lf 8121032807) (lf 8121032807))) (node (node (lf 385031) (lf 837768496066019380) (lf 385031) (lf 385031)) (node (lf 4228243499) (lf 7084360466799689891884) (lf 4228243499) (lf 4228243499)) (node (lf 1080987069898670224) (lf 1130507969201946632) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 679987) (lf 6272586616372495335436) (lf 679987) (lf 679987))) (node (node (lf 99516071190661) (lf 1008923973335646294) (lf 99516071190661) (lf 99516071190661)) (node (lf 434201) (lf 7896125296833490157620) (lf 434201) (lf 434201)) (node (lf 48934106603545) (lf 1130534358689366042) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195149) (lf 999881586956828694) (lf 3195149) (lf 3195149))) (node (node (lf 85232590957989897410068490) (lf 9150359763266782461976) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1613893) (lf 1116994970223198266) (lf 1613893) (lf 1613893)) (node (lf 53332689952801) (lf 1130522267282505802) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408201) (lf 8560054953404329705510) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13221666949) (lf 3473791) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 837755298638151708) (lf 1368103) (lf 1368103)) (node (lf 121510062301325) (lf 1035945568885227606) (lf 121510062301325) (lf 121510062301325)) (node (lf 13355938164705535475786) (lf 8781415865796572561416) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1695919) (lf 98963160465419) (lf 1695919) (lf 1695919)) (node (lf 16174669997) (lf 7822284272944942678060) (lf 16174669997) (lf 16174669997)) (node (lf 102762974708232082422267924) (lf 855760902866583564) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023543) (lf 7674728317161321299980) (lf 2023543) (lf 2023543))) (node (node (lf 10256777027746147745798) (lf 131948912263179) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11584825526706189451290) (lf 8486466143189543338036) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 8120901657) (lf 1130496975964553252) (lf 8120901657) (lf 8120901657)) (node (lf 3195163) (lf 8560289131788860375062) (lf 3195163) (lf 3195163))) (node (node (lf 10478020867438799962124) (lf 837753100688637976) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 127008023109831) (lf 9150539929242110165056) (lf 127008023109831) (lf 127008023109831)) (node (lf 6913024035) (lf 5460866824533992112136) (lf 6913024035) (lf 6913024035)) (node (lf 3473749) (lf 8781695105466144456742) (lf 3473749) (lf 3473749)))) (node (node (node (lf 684626317392527492) (lf 83571944275992) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1333122666856742920) (lf 918820093004709916) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 7449731143) (lf 126450951569498) (lf 7449731143) (lf 7449731143)) (node (lf 61030076833871) (lf 8560199052099731406856) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1543675923) (lf 102263910383674) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 9150539918246993887276) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 1130512368053829652) (lf 1761367) (lf 1761367)) (node (lf 136905775456473) (lf 747678904554356756) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 48930482233367) (lf 1080990363735162982) (lf 48930482233367) (lf 48930482233367)) (node (lf 4094009373) (lf 1080962874132480052) (lf 4094009373) (lf 4094009373)) (node (lf 1117015867454554264) (lf 1130531060959739942) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3260711) (lf 7674728324857902694426) (lf 3260711) (lf 3260711))) (node (node (lf 6375612447) (lf 8855355973274968883224) (lf 6375612447) (lf 6375612447)) (node (lf 5973352517) (lf 8855473088855513284672) (lf 5973352517) (lf 5973352517)) (node (lf 61029942616135) (lf 7305577260705321746440) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375457) (lf 7969903274725300846660) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 8781695123058330501190) (lf 1597573)) (node (lf 87046201075363972919820312) (lf 9150620972045170425880) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 99739700883462732043010058) (lf 8855446073854818779212) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805189808295) (lf 8191047997842755108872) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 95118293049477) (lf 85769020735495) (lf 95118293049477) (lf 95118293049477)) (node (lf 1417261) (lf 1116978477548650524) (lf 1417261) (lf 1417261)) (node (lf 101553901350691461298487312) (lf 138001997799494) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1657386792527921232) (lf 7453151215494289850380) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 29139004465157) (lf 116554273030155) (lf 29139004465157) (lf 29139004465157)) (node (lf 16577454247) (lf 8855274923874838855732) (lf 16577454247) (lf 16577454247)) (node (lf 135804653068487) (lf 1130493676758532122) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195139) (lf 8781587009179482718228) (lf 3195139) (lf 3195139))) (node (node (lf 118757524684936) (lf 702645111867277336) (lf 118757524684936) (lf 118757524684936)) (node (lf 5570650179) (lf 1035930175722438714) (lf 5570650179) (lf 5570650179)) (node (lf 105784551419033653416149022) (lf 1130512371275055172) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522875) (lf 1044957166320730144) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 15235080355) (lf 7527082315773431414812) (lf 15235080355) (lf 15235080355)) (node (lf 12249124497688531386436) (lf 1080980466318393428) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 925801) (lf 8560027915313891016712) (lf 925801) (lf 925801))) (node (node (lf 1187975) (lf 954862082686615563) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 810742496966901804) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 1130517864806744072) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 7969687071156861091852) (lf 2023635) (lf 2023635))) (node (node (lf 117108525670533) (lf 1035945568885194763) (lf 117108525670533) (lf 117108525670533)) (node (lf 991297) (lf 918833287144243252) (lf 991297) (lf 991297)) (node (lf 8120901719) (lf 138001460477984) (lf 8120901719) (lf 8120901719)) (node (lf 3244303) (lf 7674593214670058078230) (lf 3244303) (lf 3244303))) (node (node (lf 711654513434574986) (lf 7822230218754297856024) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14295802051) (lf 918839883140268096) (lf 14295802051) (lf 14295802051)) (node (lf 1585320401054597152) (lf 972891876573773904) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195211) (lf 7674737338654227218470) (lf 3195211) (lf 3195211)))) (node (node (node (lf 188423) (lf 702645114081869848) (lf 188423) (lf 188423)) (node (lf 15503581351) (lf 8855274910680699322396) (lf 15503581351) (lf 15503581351)) (node (lf 990906280989769868) (lf 8486511197877514797142) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13355938164155175485482) (lf 7305793433487435923464) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 2214731789) (lf 1116991671687872519) (lf 2214731789) (lf 2214731789)) (node (lf 16174653585) (lf 9150449846254446313516) (lf 16174653585) (lf 16174653585)) (node (lf 121510330785989) (lf 1130512367516958732) (lf 121510330785989) (lf 121510330785989)) (node (lf 974951) (lf 8560289126291302236172) (lf 974951) (lf 974951))) (node (node (lf 118207768879251) (lf 1035951066443415563) (lf 118207768879251) (lf 118207768879251)) (node (lf 1126004372998078618) (lf 1008905279020679220) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 136904298930391) (lf 1130514568150859812) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326235) (lf 882790193923620890) (lf 3326235) (lf 3326235))) (node (node (lf 121506572230805) (lf 7822284261949826400280) (lf 121506572230805) (lf 121506572230805)) (node (lf 1035945575865442438) (lf 963875880487796800) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15504007363) (lf 6124949611188743929864) (lf 15504007363) (lf 15504007363)) (node (lf 3408215) (lf 8191264189316566958122) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1138699) (lf 1116976279532273688) (lf 1138699) (lf 1138699)) (node (lf 58827831877675) (lf 954848888949997596) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966989007) (lf 136347495776346) (lf 14966989007) (lf 14966989007)) (node (lf 7449927727) (lf 8781587002582412951560) (lf 7449927727) (lf 7449927727))) (node (node (lf 5570256915) (lf 105562176700480) (lf 5570256915) (lf 5570256915)) (node (lf 12550824099) (lf 9150548925446248644652) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 1130534358286712852) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712007896) (lf 936830091722489876) (lf 16712007896) (lf 16712007896))) (node (node (lf 18143619751945) (lf 131950724382826) (lf 18143619751945) (lf 18143619751945)) (node (lf 4228341791) (lf 864793390150582330) (lf 4228341791) (lf 4228341791)) (node (lf 1558297154224275482) (lf 1130512369530224682) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195179) (lf 8191246166121964421146) (lf 3195179) (lf 3195179))) (node (node (lf 4228112407) (lf 8265096191712208519192) (lf 4228112407) (lf 4228112407)) (node (lf 5973254153) (lf 9150666030031676768320) (lf 5973254153) (lf 5973254153)) (node (lf 108203214782563847118798918) (lf 8781316786604770230280) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490145) (lf 8781587035567761784900) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 548871) (lf 3359083) (lf 7674755370644922777670) (lf 548871)) (node (lf 14966579355) (lf 963853889181499416) (lf 14966579355) (lf 14966579355)) (node (lf 7047159817) (lf 963882476483821644) (lf 7047159817) (lf 7047159817)) (node (lf 128108608643239) (lf 7305586267904576503816) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1155211) (lf 837755301926486044) (lf 1155211) (lf 1155211)) (node (lf 90068884532267570048622602) (lf 9150539909450900865052) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972615) (lf 1080987063388291168) (lf 14966972615) (lf 14966972615)) (node (lf 131957436235950) (lf 8781650052977196253192) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10403111059) (lf 1116998269764829248) (lf 10403111059) (lf 10403111059)) (node (lf 3557072917) (lf 1008900881645305900) (lf 3557072917) (lf 3557072917)) (node (lf 103367511432038389123694614) (lf 1130496975025029142) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056413) (lf 7305793440084505690132) (lf 2056413) (lf 2056413))) (node (node (lf 48930482233353) (lf 1117024658312331376) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819325103) (lf 9150503897146556252218) (lf 12819325103) (lf 12819325103)) (node (lf 15101304989) (lf 1130525563669954602) (lf 15101304989) (lf 15101304989)) (node (lf 3391797) (lf 747687700647411744) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204363) (lf 3473779) (lf 8781623070961850581072) (lf 1204363)) (node (lf 2617548835) (lf 6862963500321660567580) (lf 2617548835) (lf 2617548835)) (node (lf 927853687049044106) (lf 1117004865827848268) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9076870068535266164902) (lf 891787497707929608) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7526974222789667537028) (lf 1116978478823964700) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11611234469) (lf 1035913683316555804) (lf 11611234469) (lf 11611234469)) (node (lf 123709085556881) (lf 1130484879457419272) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507124957392) (lf 8781316788803793485836) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 117108257235091) (lf 116555346771979) (lf 117108257235091) (lf 117108257235091)) (node (lf 135252682358934) (lf 864790090541957172) (lf 135252682358934) (lf 135252682358934)) (node (lf 9076770979996205891734) (lf 1130512368456482842) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3318163) (lf 6125012669280108625942) (lf 3318163) (lf 3318163))) (node (node (lf 50029725442067) (lf 7084324427007554584600) (lf 50029725442067) (lf 50029725442067)) (node (lf 15235326147) (lf 1008908578226700346) (lf 15235326147) (lf 15235326147)) (node (lf 123160269340830) (lf 1130514570432561222) (lf 123160269340830) (lf 123160269340830)) (node (lf 3522881) (lf 8560036937906308562980) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000343173) (lf 3473789) (lf 10000343173) (lf 10000343173)) (node (lf 3557138469) (lf 8486313007608072929308) (lf 3557138469) (lf 3557138469)) (node (lf 121510062301387) (lf 9150593983432754987092) (lf 121510062301387) (lf 121510062301387)) (node (lf 16712081641) (lf 7674593206973476683784) (lf 16712081641) (lf 16712081641))) (node (node (lf 1433739) (lf 98962086723595) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 9150395803058917769260) (lf 11745452199) (lf 11745452199)) (node (lf 14430134467) (lf 1130484879725854732) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 909804095509102604) (lf 1859795) (lf 1859795))) (node (node (lf 7822230220957885309074) (lf 1117010364661170262) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 34638710399003) (lf 8265096207105371308084) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332287332377) (lf 118755108257824) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162391) (lf 7674737329858134196246) (lf 3162391) (lf 3162391))) (node (node (lf 18143888236565) (lf 810731502924365848) (lf 18143888236565) (lf 18143888236565)) (node (lf 954875284410613892) (lf 9150503900445091135552) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123709958095064) (lf 1130531063778312272) (lf 123709958095064) (lf 123709958095064)) (node (lf 3457357) (lf 8191291208715307974694) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1368199) (lf 954846692946640920) (lf 1368199) (lf 1368199)) (node (lf 319497) (lf 8265006121918684200988) (lf 319497) (lf 319497)) (node (lf 5436465223) (lf 1080981565830152278) (lf 5436465223) (lf 5436465223)) (node (lf 7584194605) (lf 8560172030501967134728) (lf 7584194605) (lf 7584194605))) (node (node (lf 9731940489) (lf 102263910252602) (lf 9731940489) (lf 9731940489)) (node (lf 131954281660560) (lf 8855355984270085161004) (lf 131954281660560) (lf 131954281660560)) (node (lf 119311307415701) (lf 1130485979774369812) (lf 119311307415701) (lf 119311307415701)) (node (lf 2040055) (lf 6051225691885624573972) (lf 2040055) (lf 2040055))) (node (node (lf 7895918115861830975622) (lf 1117015861950873696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094124077) (lf 8486511179185817124916) (lf 4094124077) (lf 4094124077)) (node (lf 136903762026649) (lf 1130496976098770982) (lf 136903762026649) (lf 136903762026649)) (node (lf 3522845) (lf 1071941381091754010) (lf 3522845) (lf 3522845))) (node (node (lf 120956816408716) (lf 864774698452910104) (lf 120956816408716) (lf 120956816408716)) (node (lf 4765294601) (lf 105560230543424) (lf 4765294601) (lf 4765294601)) (node (lf 15637979301) (lf 7969624018563054534664) (lf 15637979301) (lf 15637979301)) (node (lf 3391835) (lf 7969876249829001691198) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548883) (lf 3506539) (lf 8560226107782356140102) (lf 548883)) (node (lf 999903581552459926) (lf 9150548914451132366872) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12101532535098593280008) (lf 9150548943038434689100) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 135805324288199) (lf 8559964864919107715080) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1155085) (lf 85767946993675) (lf 1155085) (lf 1155085)) (node (lf 102815948431523) (lf 963856089278496796) (lf 102815948431523) (lf 102815948431523)) (node (lf 1712209) (lf 9150666050922397696102) (lf 1712209) (lf 1712209)) (node (lf 131407076245678) (lf 666609712812425228) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14161240211) (lf 1035940073810214988) (lf 14161240211) (lf 14161240211)) (node (lf 12148162708) (lf 1116987273641803820) (lf 12148162708) (lf 12148162708)) (node (lf 122610110881943) (lf 1130514567211335702) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986733119) (lf 7969885233938512265236) (lf 7986733119) (lf 7986733119))) (node (node (lf 119307280507029) (lf 7084252369413516525592) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362592289) (lf 8855392020763685584954) (lf 4362592289) (lf 4362592289)) (node (lf 1008927826794610844) (lf 1130512370872401982) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3227961) (lf 936856480001851424) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1597587) (lf 3408249) (lf 8560289168072744091736) (lf 1597587)) (node (lf 6644129827) (lf 774704903854850076) (lf 6644129827) (lf 6644129827)) (node (lf 113263322349706) (lf 8486466160781729382484) (lf 113263322349706) (lf 113263322349706)) (node (lf 7584161895) (lf 1044909887320227848) (lf 7584161895) (lf 7584161895))) (node (node (lf 253969) (lf 1116987274648551468) (lf 253969) (lf 253969)) (node (lf 95119165653132) (lf 1116978477548781596) (lf 95119165653132) (lf 95119165653132)) (node (lf 1008921229322190992) (lf 1130493675550572552) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974931) (lf 693631310576697356) (lf 974931) (lf 974931))) (node (node (lf 86321931657349) (lf 1117009265149542484) (lf 86321931657349) (lf 86321931657349)) (node (lf 532533) (lf 8855301945472603127860) (lf 532533) (lf 532533)) (node (lf 53332287348821) (lf 999883787524096026) (lf 53332287348821) (lf 53332287348821)) (node (lf 3514795) (lf 891795194289324054) (lf 3514795) (lf 3514795))) (node (node (lf 85231410240267290920763402) (lf 774702704831594520) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161633475) (lf 8855473085556978401338) (lf 14161633475) (lf 14161633475)) (node (lf 1843297) (lf 1130531063107223622) (lf 1843297) (lf 1843297)) (node (lf 3227975) (lf 8191291207615796346916) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (node (lf 11611185285) (lf 7084387479601361141788) (lf 11611185285) (lf 11611185285)) (node (lf 121509793849485) (lf 1080980466318524500) (lf 121509793849485) (lf 121509793849485)) (node (lf 61030076801067) (lf 7305676339897124077576) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1695879) (lf 1035926877187244043) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 837764095804915756) (lf 16040452263) (lf 16040452263)) (node (lf 48933972254741) (lf 1130493675819008012) (lf 48933972254741) (lf 48933972254741)) (node (lf 991349) (lf 7674593209172499939340) (lf 991349) (lf 991349))) (node (node (lf 1237015) (lf 7114276871) (lf 1237015) (lf 1237015)) (node (lf 11584834534455804051498) (lf 9150539922645040398388) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 8120967257) (lf 138004279394336) (lf 8120967257) (lf 8120967257)) (node (lf 3293463) (lf 8191291199919214952470) (lf 3293463) (lf 3293463))) (node (node (lf 33537051025429) (lf 7822257240352062128152) (lf 33537051025429) (lf 33537051025429)) (node (lf 118211393151171) (lf 8486457142587358347328) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859683) (lf 1130531064717836382) (lf 1859683) (lf 1859683)) (node (lf 3375445) (lf 8560262118987189125158) (lf 3375445) (lf 3375445)))) (node (node (node (lf 139273) (lf 1008889888743620632) (lf 139273) (lf 139273)) (node (lf 860197) (lf 9150449837458353291292) (lf 860197) (lf 860197)) (node (lf 6375989323) (lf 123152416637018) (lf 6375989323) (lf 6375989323)) (node (lf 7584211051) (lf 8560181037701221892104) (lf 7584211051) (lf 7584211051))) (node (node (lf 14026940553) (lf 102261695397895) (lf 14026940553) (lf 14026940553)) (node (lf 1482931) (lf 8265096202707324796972) (lf 1482931) (lf 1482931)) (node (lf 972894631594852500) (lf 1130496974890811412) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2039929) (lf 7969687075554907602964) (lf 2039929) (lf 2039929))) (node (node (lf 1677910037) (lf 126453166194790) (lf 1677910037) (lf 1677910037)) (node (lf 4362575901) (lf 1035926877456089140) (lf 4362575901) (lf 4362575901)) (node (lf 9150593986187843240088) (lf 1130517866820010022) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3326241) (lf 7231889373497756303386) (lf 3326241) (lf 3326241))) (node (node (lf 2214846491) (lf 7896125281440327368728) (lf 2214846491) (lf 2214846491)) (node (lf 7047159879) (lf 1008911876761583680) (lf 7047159879) (lf 7047159879)) (node (lf 15168209060) (lf 5682263782215928414216) (lf 15168209060) (lf 15168209060)) (node (lf 3539291) (lf 7969885260326791331908) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 8781623065464292442182) (lf 1138821)) (node (lf 53330676293657) (lf 1008889886529028120) (lf 53330676293657) (lf 53330676293657)) (node (lf 58829979623499) (lf 1117004865827717196) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805726941383) (lf 6125012661583527231496) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81000834017446539126980612) (lf 1008892087766876188) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 837765199746654346) (lf 1035913683048022044) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 62128917192781) (lf 137999045009434) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792662171752) (lf 7010429357724455305228) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 29139004497941) (lf 1117004867103031372) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819259543) (lf 837768492777685044) (lf 12819259543) (lf 12819259543)) (node (lf 122609976631495) (lf 1130531059885998102) (lf 122609976631495) (lf 122609976631495)) (node (lf 210014640521278) (lf 7969930269934786052116) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 972861642219094152) (lf 702645110793535512) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4765294659) (lf 963872581952913466) (lf 4765294659) (lf 4765294659)) (node (lf 6510338135) (lf 1130525565012131902) (lf 6510338135) (lf 6510338135)) (node (lf 3440955) (lf 972891874627551264) (lf 3440955) (lf 3440955)))) (node (node (node (lf 872488965) (lf 3506553) (lf 872488965) (lf 872488965)) (node (lf 15235063971) (lf 9150359765465805717532) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921869) (lf 1008922871206723668) (lf 44535388921869) (lf 44535388921869)) (node (lf 860263) (lf 7674584199774221926408) (lf 860263) (lf 860263))) (node (node (lf 647215) (lf 864790093561856052) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 7527082324569524437036) (lf 7449468971) (lf 7449468971)) (node (lf 1080987069898653840) (lf 1130511267736879112) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 13651122103079349665842) (lf 7231817308207136849932) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 117108257235077) (lf 1008923970718318603) (lf 117108257235077) (lf 117108257235077)) (node (lf 991285) (lf 918833286070501428) (lf 991285) (lf 991285)) (node (lf 6510288983) (lf 137999715434528) (lf 6510288983) (lf 6510288983)) (node (lf 3244301) (lf 1071939182068498454) (lf 3244301) (lf 3244301))) (node (node (lf 102815008792731) (lf 6862999526919656341528) (lf 102815008792731) (lf 102815008792731)) (node (lf 5704884293) (lf 9150666026733141884986) (lf 5704884293) (lf 5704884293)) (node (lf 53332287299617) (lf 1130525565817438282) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424585) (lf 7305793449980110340134) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221798021) (lf 3506559) (lf 13221798021) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 8264979100320919928860) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121509793800333) (lf 117654858448982) (lf 121509793800333) (lf 121509793800333)) (node (lf 13355938164705535475754) (lf 7231979435594699227144) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 7600842271574581133446) (lf 98965375500340) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16174817455) (lf 7896071249239915102252) (lf 16174817455) (lf 16174817455)) (node (lf 12544308434414017740820) (lf 1130507969470382092) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 991351) (lf 7969876222341210996748) (lf 991351) (lf 991351))) (node (node (lf 10256777031044749778950) (lf 136348502523994) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 105015911276699) (lf 963869283418030132) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709622509781) (lf 1130507971080994852) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244315) (lf 738675003700281370) (lf 3244315) (lf 3244315))) (node (node (lf 10478020865789331144716) (lf 8855274908481676066840) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 963883583311200390) (lf 963875879414054976) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1892579) (lf 5534653800828964536328) (lf 1892579) (lf 1892579)) (node (lf 3490133) (lf 7674728333653995716650) (lf 3490133) (lf 3490133)))) (node (node (node (lf 79174032212100) (lf 83569997447179) (lf 79174032212100) (lf 79174032212100)) (node (lf 1400875) (lf 8855355975473992138780) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 1080990361923141722) (lf 7449862223) (lf 7449862223)) (node (lf 61030076833839) (lf 7969930263337716285448) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1812111379) (lf 1116994971229945914) (lf 1812111379) (lf 1812111379)) (node (lf 1532083) (lf 963864884297777196) (lf 1532083) (lf 1532083)) (node (lf 52232775721031) (lf 1130514567077117972) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712122600) (lf 882786895388737556) (lf 16712122600) (lf 16712122600))) (node (node (lf 1677910025) (lf 1117019160485757030) (lf 1677910025) (lf 1677910025)) (node (lf 1564735) (lf 1116991671688314932) (lf 1564735) (lf 1564735)) (node (lf 52232909840411) (lf 1130534359494672422) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309863) (lf 8191237158922709663770) (lf 3309863) (lf 3309863))) (node (node (lf 2080595991) (lf 9150503878454858579992) (lf 2080595991) (lf 2080595991)) (node (lf 7047094341) (lf 9150620994035402981440) (lf 7047094341) (lf 7047094341)) (node (lf 61029942616103) (lf 7674512142180183867400) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408225) (lf 7969930296323065118788) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 8191291228506517274698) (lf 1138823)) (node (lf 87046201075363972919820304) (lf 1080947480969691160) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 99740291179273090748661770) (lf 9150593979034708475980) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870068535266394310) (lf 8781343808202534502408) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 112710479093893) (lf 85769020735499) (lf 112710479093893) (lf 112710479093893)) (node (lf 24741897609229) (lf 8486511165991677591580) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085573325) (lf 138002668888144) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192074449) (lf 7674512144379207122956) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 46732801187861) (lf 1008922873824018516) (lf 46732801187861) (lf 46732801187861)) (node (lf 16577454231) (lf 9150422829054728552500) (lf 16577454231) (lf 16577454231)) (node (lf 122609976533143) (lf 1130494776270176282) (lf 122609976533143) (lf 122609976533143)) (node (lf 3219847) (lf 8191327227616722354196) (lf 3219847) (lf 3219847))) (node (node (lf 118757524668552) (lf 8855139800492854706200) (lf 118757524668552) (lf 118757524668552)) (node (lf 6644392003) (lf 102261695660090) (lf 6644392003) (lf 6644392003)) (node (lf 123710025162959) (lf 1130517868833275972) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162431) (lf 1071984262045827104) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1409392645) (lf 3375485) (lf 1409392645) (lf 1409392645)) (node (lf 12013887651) (lf 7822230220953321111580) (lf 12013887651) (lf 12013887651)) (node (lf 12249124497688531386380) (lf 1117009263874228308) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 991337) (lf 6272640657369000624136) (lf 991337) (lf 991337))) (node (node (lf 1302673) (lf 954862086377865268) (lf 1302673) (lf 1302673)) (node (lf 1433771) (lf 8264952087519248678956) (lf 1433771) (lf 1433771)) (node (lf 6107619411) (lf 1130522262853320712) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 738667307118886924) (lf 2023603) (lf 2023603))) (node (node (lf 117110136348821) (lf 1035945571368353878) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120705049) (lf 8855355988668131672116) (lf 8120705049) (lf 8120705049)) (node (lf 5973401625) (lf 138001863180320) (lf 5973401625) (lf 5973401625)) (node (lf 3260687) (lf 8781397859094644441110) (lf 3260687) (lf 3260687))) (node (node (lf 837756402579759242) (lf 7896017195049270280216) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 14295867589) (lf 8265060184905422045248) (lf 14295867589) (lf 14295867589)) (node (lf 123710025212121) (lf 1130522267685158992) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260747) (lf 8191246172719034187814) (lf 3260747) (lf 3260747)))) (node (node (node (lf 319495) (lf 810731504870522904) (lf 319495) (lf 319495)) (node (lf 1035923583015338118) (lf 9150422815860589019164) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 990904631520952460) (lf 1008923971389489238) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584194667) (lf 7453367386077380771848) (lf 7584194667) (lf 7584194667))) (node (node (lf 5435957261) (lf 1116991672695062580) (lf 5435957261) (lf 5435957261)) (node (lf 16174817425) (lf 7822338316140471222316) (lf 16174817425) (lf 16174817425)) (node (lf 121510330785941) (lf 1130514566540247052) (lf 121510330785941) (lf 121510330785941)) (node (lf 974935) (lf 8781650055176219508748) (lf 974935) (lf 974935))) (node (node (lf 10671562903) (lf 1035951068926492768) (lf 10671562903) (lf 10671562903)) (node (lf 1126004372998013082) (lf 1035926877187555380) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123709622509721) (lf 1130517866685792292) (lf 123709622509721) (lf 123709622509721)) (node (lf 3375389) (lf 891797393312579610) (lf 3375389) (lf 3375389))) (node (node (lf 121506572230797) (lf 7896071238244798824472) (lf 121506572230797) (lf 121506572230797)) (node (lf 8486466157489704943750) (lf 8855401031261475225664) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15504007331) (lf 7231754255613330292744) (lf 15504007331) (lf 15504007331)) (node (lf 3424599) (lf 8191327239711350259754) (lf 3424599) (lf 3424599)))) (node (node (node (lf 106507) (lf 1116976279800709144) (lf 106507) (lf 106507)) (node (lf 32438747488291) (lf 8265096193911231774748) (lf 32438747488291) (lf 32438747488291)) (node (lf 16040730831) (lf 1117024657037197402) (lf 16040730831) (lf 16040730831)) (node (lf 110620845065368920025317422) (lf 8191327221019652587528) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10134659219) (lf 1035933476472012864) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 1008900880974168108) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151174) (lf 1130488178931875862) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056379) (lf 972858889278324756) (lf 2056379) (lf 2056379))) (node (node (lf 2214797333) (lf 136348502524010) (lf 2214797333) (lf 2214797333)) (node (lf 11732417495893935505438) (lf 8855301948771138011194) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1558297154224209946) (lf 1130514568553513002) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244331) (lf 8781541976481743814682) (lf 3244331) (lf 3244331))) (node (node (lf 6375596055) (lf 8486457120597125791768) (lf 6375596055) (lf 6375596055)) (node (lf 7046995977) (lf 8265096220299510841420) (lf 7046995977) (lf 7046995977)) (node (lf 108203214782563847118798886) (lf 5682272789415183171592) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3514795) (lf 8191327254005001420868) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p38487 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bfc39180b904f209ec0d78b9f0ea6165438d90a38ed2086a391c0f900ba1c8a565cd51214644bc56550a39aa244a40b4817f030a33f4662804721452b2e565831b1aee44dc0768267198944de88f8d8b0de2221c565831b1aee0acc02f8d51222a44a40419137058644f2443c7070dfe021c04481e7114209f4443513d8dfe0e2c06b838d08c644ee10c9139817244368868768a26f2b2c6a891290e0e03740708ce5198a021c0229111014a079489ac18d00e92b2e6a8911522521bfc36286b91a3201740b98329059a0e2c1c68acb02a21d1c38d8769225e086406c80dd01c23394899ccc52263011403b512f838a44b469a910b039203a4672512d8dfe44ae04481bea217442c0e4808719c944a636286b900ca019c194512781f202e4391c7390e761cf438d871f0e461da43aa874b043606c42c98152a24b081487f51238e9a204c3ba5121831a01e288fc6ff222f022c88b511d81ca3722844c44908552b2e07980f915951dde04690888e4f1c9c3bb511b859a0ca288cc8511013210c40451118dfe444288bc2c9052d44560f686ff03de07c469a8d1922270224888c1070385443641d8738a21707140e381c919fa3394883c04d01492c2e239846f135f36c48508dba8de31bc4662806322151bc637886b90dee1bc4321826704da35dc6b2881d80ce0b34118825e8e5b1a5c395c72d10391bc64d786f1161e18ac1bb910d198a44443208b0b0ba21b7488388030e56214c38a51078c56441c2fe5111961e1c1c1bb8b110cbe1a5c16182e5102e03c43988dc9109a126438c8b09221f16442e4510d915e442e88590748de318ac378852d06ee43ea885c6c10092012c2f75109809601da883c3ed0d4a3722882c0e700e943ee36b87151ba7412c81c49af8d8217ac2f480571ba626bc8348273198926be6e98dc9080a41dc66246f18d82373437885eb0bd2374c02b8401080e37248348cc48de31bc487d89af161d440e00e8aeb8062094a4d7c62b0de237344d78b110c822c2c36e85d115d6214c39588030bfa0fc41f483e3198a37246d29101809641a2575c3770e2926be3788b050c560ddc36186b90cbe26bc34a88170e62201c42687190e2a16442cd86ad15fa195429285770412058c565d0ff1a6926be4578dcd091e0fa41fa8403092a12646d88da5198a2ba458490a10096420c07380769353213439888170d2d1bc63788209135237341a089af02b643fc69a87070dfe1b0c29e854915ee2b2c57581a909da04cc51649af8a7a26b24d4cdcd0d861ae40b08163220236c429089a91b760234241842f07460f8c6d249a99b9a26bc1a089b1082e15241f189a913560efc6d25101a1fe34d46e690a10a3e36ec6e88577135f15544d750ff8dfe43f604481c28de31bc487e4af9890e16b2378cdcd0d861ae418d82cd1a321bc46e990ff2202149c6d885a309f6374457c859515ed44060338611220200c412f51018d861ae41ec83db090e149287fcdcd0de2374c68c817b0d8a1b0c35c90ff0a4e36c427d89ad066e152455d90cf15d543fe03386c10c2243fc12f82310bdd43fe1d0870720d60f6424385c4a1fb1b1435c8328a1f71ae437c50f98dfe0b4434780d3071543de376816105f20c9a857c54f093218e485750f58b1213aa879c5590df108ee11d823d0d991cbe3978836a1e3084c2dd50ef82c20ca204dc09b08c143b636c8633207143ae0d481d2a1d31b5c38b478790861e1a873c13121c5439637083cb09fd438e177830ea1c31b9c37c50d7a1ae16ea86fc2370065437637285610df1436e178830ea1b316e486bc7d110861fda86ac13303c9434e260855b0b1604cc27650d185e2433e09c830ea19b19c41e59010a19714dc1e59016904b209435b47638ec61f4e41987d2a1931914863c6e30ded43163e787e5909e1f92861c7e5109e20b2860c4ff217f1f3c3edc84f0fb51e264198788a17b0b7c16b80d6a177163404d81e6a1730b2414950b7858e0a5285ac589077e1162859c7130d2a42c6426884f102d42be81c90ad8b7212de41888330ff112b625680c3096d42ae368853109761342854c019005e0f1a853c35d06c24296045823305920a52851c0ed00e501e60318078a143023424083a9085d427e07f8142a13b427473b83eb1cd5427684d8e7b07de39a21b0c6ff06c11e7e41d879ea13710041f48e6ea13301a41ec86e907ad425e3d8909590261d32849c3d90c0a183c366509185e20c32847c0c9019e00ca11bc235046e1b32846c06909020f5a845c08d19824226241842ea10f1a9c162848b01ad421608284caa107161422e50818d761b1c292507f8dc61bea83ec465093941ee07f8144a0f31614230507780c641d60768076a0e7018c03b4529858a1a32291c5290d7a148a838c7070b9941be23e84b5017e16a2836ccbb0aee3302213c08d0746109a835c47b0b4f01a41d083d88b47169c06985a2a0d3018c0778076a0cf018c0778074884f111423c8426a0cb11ec1eb506384a2092c01950618d86417e2c68708a0bb105c330905b8af6416638287e520af213c41f50558546414e3828785103e211a828c6c3209f1614384504d882e1602825c82d2093213c4265047821e06f2822c4c3098a00ca821c6670d3941062c9903f897e15ea81ec53d0a9e2f6281dcbe10a6e2fca81cc6cf0de540de24a8499183d) (ReplayFast.packedGroup 6 0x43fc08081eaa39b187c23d86a6a3971bfc15791c9857e0a6a8d4c6ff239121de43b827900d641d688886c50d7206548cc83268f2b210c3ca504b80b603840f8821902a233a689b876c82fb43fc080911102f921de13c91110d8a1ae4193919910ee05f68d48ce702fa340243bc6c50d7209e4888832722520b0c1949125005a097c8cc830f138e0cdc51086f38c861bda13cc6f319d209e427cc063008e41d213cc6b90d8632ac02d84f9071a412c1c283832252346c136826704e603840c28d1d1a3e34cc118831b04be33fc8bd86110c1a349c69a847504f2067443b8d310a5613f40ab8c570e8e20ec3b48595044121de8e5855f0b5211f443b51cb8b46170443bc3ed1a5509e643b8a1310f209e469082b701721ce439e883b10561da43a5822102ae16bc2ca916f89ea168c698504b872613e24eac6c50d720c9227cc4f90dfe01c44ea82c30716032c05f820905ce1b1435c832904da09cc68e8d3304621a9412f8d2b0c2234b61f68d2693ab1bcc67486c50d72348c4ea818f064d275637f89d489f31b1435c8d2d09f2348c8b7904b05ce0b0419244f99a5a1c1c35c86ff0d860b0c68d838b0412083467f8d310a4a171c27c516f9a5a1c1c37f80f11a56346c2e685b7174e0de45f7504b880e100c69986a51a55279e36b88758b2a42ba379c707022621d4379833713ce07941838d1d209615842b485a31a62325c8cb8a990b2a2a8264bc087192d412e38381e513062abc8cb8c9781d20ab48b749e782261c1c35c86c309da1be4628811f03ca2aba379c1130d8a0c3c43a87070d86279c5bb86f309da34b42a48b4a8de7279c5bb833d165a325c5b091cb0a5a1b5c1c983770c7e43a482586f2a39716542cd8b690abe2d5a4f3cb610d721be42b0856916ae168c2cd8d308e531ca43e649d593aa0de44f351c984720b1c14d51c7a38e045c08d8a82a38f280408f899c90eb044c8e386b923920cd419b830710ea288468e86f7232232ac1338d1f058208c4321825ea393271c0bf8d1aa38f1b1418751c58e0a20bc42188409a9335246808187195135260bc81751959344e6898d4902e232fa27cc4f90b66317a8e1c37707254706351868a8e5f1cbc3eb44b7896e16ea8dfc57d237b21443f3c8430fcd46ee89b877e906320cc41847418e8202e28dcc7e30ffe215a3e8c8430fa146de098830ea36b10bc6c851b3853635e28d8c6df0b2e1c5a8d7cd9108e2366a888c203222146ae04486ff235546b604486ff006e00e466b8cf1235704040ed81c0a35305c40b68cea907f20fc38251a785a211fc34f868a909b213c42690e8a34b34843288d28a34741b465551a1892e105c6d9519f81f245fa8cec47f01ad466e0238078a30311cc2379180a2cf039c8b3519982024492883c0bf018a441a8cbd1972332331c0e38ccaa33307440e48ce8a32f33ac68d81cd199946566a181f11a1d45ee8bd8cff03de34028c9c1ed1a7607bc0f88d212222341a3bdc83b0ef546460248078a31f35fc8508d7ca31b10ac2248431231700dc04a5189845617ec12b518790561dca8c2cd0719de32cc8acc16d02a101f637f807d0102020c68f8d67040a45628bed17d230701740a851819ada42846b5517f80ba02e48998158a2fb03cc07c917c8f27213c3c9517da24a347a224c08d214210ac66e84491b5145ee0f881f71a3545e641e8734a0af1adc3829057104545de8b98716a2eb1b3c87491738e0a415c42647318e62213438b51719b5245546e14845908a1c128b7c04f014945b641e877ca25f44bc3b95155890e45528b5c1ef039202e404a91698e7220ec3995167810e011405251658dfe19bc5d651638e0e011402381e8a11311e4844516188e211d46d3472981721ca43a1515f8e7a02e28aec05f00c235aa844c087211101d60b48074a2b70e6c27e83cca2b343fc1649157805a0a6a8aac51f0b59454e328839b0aee108a888c089222145468508daca29f1d2c0a8514d81e603e48928d20a29703e489f5149809241a28a3c04920e545160248076a287023423c80d6a28344cc05c513fa24e02e289bc82b0e9544ce3a5912f90561cf2893c73f212a0542890d1211a6207fc67f512183ee07ec68a51158ca2343a6acc08101063482565c3bb0bd11efe3398ac08eb320ec3a3475380ba449a391cd59195e0f9c6ad42798dfe08e414d40438452020c22984491b4a36ec02183990025000613c874900ce3594000872304da44ca3a4c75304f3000415682788e3f07dc0a8471b80c601ca000c2790e36022c0628001055d1c6e67282791aa2037403f8759055e00041068209040a374468c8d3503921c6c0b4817102d61efa38dc0f900ba44540a887470e921c6c38f87690eaa086c2ca81b0800309e46a882c319ca0a7437f838b071a2b2c00081c5039244b469a400181ba445403f82190ed21dac38d871f0e8e1cd40498001000600d401f803702a233f466291211a312b2e0b4817f030a1efe67e8cc500a601e23acc27905861bfc153829b04721d4e6bb82611ac91c8e13c86ff017e030416c838a8de3428422684491b6236941f08dc884f31bc488f8d8b0106354488a8acb017e03141068209040a374468c8d35161605cc88580f904f2037407080e519ca33146e48045015210c422484531b7636942bb8399036210743ac88130f7d09e607c805d0106)) (q (ReplayFast.packedGroup 6 0xd2c910847108ea45468a88db6a44348ec6c3822b0f6234c404081ed01a6031402d80b90e7620f43be82890ca2488291dc0d1018a1bfc14d92038466098c6b0406d8f62034c062806d10ee347c90191a5214210bc6939239874648de1f38d24a4071ec48d5cd4904c63472036c06d235634e41319202a46b098c66751aba46201b403e820923561c446b451ab88ee07b402d808101721ce441d873301a2031437f918b052e47cc6a4829d04c646ac667518b8e2235e2036c477246207b402d808101721cec41e87bd0efa1ce441d873300fa082406980c523164284215842f086248d41d1848f211248dc0368cdd03924632036c08100b601b41f3916b19b148de6a083e71a7d48d603e820908ee07b402d808101721cec41e877d0f7a462c85087111b2648b61f68d8ea317020423b86ff0e2235a48c58c9b1b2215dc3288b9f050a10842118349069a1c2c916522f8dfe48bc69e52338ca22e7a918c07d041248ac3d880d10dfe038406d80e31a3634f46a68d51199a35148f990891a7648be6a1834b0ca215dc5cf407d80fa099c682522d8cd20e741cf9056a4571b1435c820d04160cb28f8c0d301a247c2904c47108ea4822914c6511af148961068d3c80fb099c03e521782ee476a8c0c29d050535d635282e680fb34e40f6805b01c205c490b820d04ce35cc8c08d751aee01f48becd671a92354a03ec07d056e02e439e882b0e9645f26bac0d301a21a2c35082731ae9488e14e9106a42f053c907c6c50d720cb2905c34b06fd46ce07c808123fa06ba8c5c0d1018a1bfc112822b23651d1e0a787b1041e462c6c987471b1a0f9c1fe8d8f1b2a14342e085a2a3170fb4201920f1b1e14346ca47478f62348c07c8081029e083c0b880e103da034c05f805b2416054c3a3883b0e661da490b821b0b5e12bc21884532316335a90bc0bf018a071c0e48cf119ae013422980a6a417034c06584f50b4617046ca84fb2416363a907c0d301960fb41fc8d8f1b1a482e1d083d6a3fb1d5c3aa882b107a1d2c3b58153235b086c27a85af0b45354e1368d52a35700dc0e48092926f362c6a48d648f631b1435c9111040a0cb490582072222034c06880c523ca488c49b92170f6124de38386b90d86020c03f80851a76334c6bf918f2142422427e852b0b9236042da89368f63488c8f2920b040e081488881ed00b61ec46bc8d3b01c205c48d680b90e7a46ac4158003229d46b68f28d3b01a6034438386b90dfe1b0c15e8d8b0d1e1a2c351861b0b9236042958d7d0b6a13f41bd8b94a357482c8f28d3b02e2038491181ed017e0344062805b0dfe1ce439e883b10561ccc3b4874b02a247f4079838d0382071417091ab053a024a3d8d20b02ee483c905820503da016c3d88003235a054415a91408f63483c911920b040a07b406980d10196031402d86ff244a0704016802f01e610bc0a8874d10261cfc3d880b9056a0adc12f8d911b3617cc30d915b1b1d483e06d920ea44b0714911920b034221dc1038205222207b406980d100b61c1c35c86ff0d86489490791ab01720ad415b82811a7a366c347868b0d46186c2e48d930a56363c913c5b509fa2e528d5d20b03da016c39c873d107620ac3b4874b02a2055c07a91ab0b2e086a8d5cccd235633aa907c1a110ee034c06880e101c635146669089241e350a912c1c5040a489414e8393037d489606d9223241608140f680d30196016c04987370e6a20ac41e874b0e76055c05c84f509fa0ad415b8d8f1b36186c1ee5223a3ca482c103820503da016c6cb8d4d1b0e038404182b5244602e439c873d107620ac3b4874b071e47f2911c20701a6031490f92219b6e42842178dad07460f9c6d1521f81a6034423684711b5a374490ec61b0d1d486e3288db6a43335d420286a31add485e237847708d211cc585868f0c3648446d38daf1b5210ac22283ff1b39485615e8d8aa41f19448e08d508e47034c062806b1aba428421783a30e4509c630d92111ab609c46d74d0b87460f9c685520ba222081c68a82051a12482c68280d10196483c681823104be1c4468c860d0c36345c1f98d0ca4270e34173520fa222081c68a82051a12482c68282711a2e483c908c0d301a21834347520f8e223462906c4771615482e88882050d8a1ae412a832c9a9f353c3508d50a413350c8508d40a40f1c446c5520590261e82901cd3b1a9234da900c6a505c947f60f680c500b61bfc0b88151043203cc8fe510d8172443411051ff853a0b828fec1c5038119d60f8912d0dfe02240e181010e0e07ac07480f3038a0acc115808302a21d1c3a6883b10261da439f8775043602e412b85af0dfe02240e1802108c619d406b85a9058a2c2c6e851fba3b644dc3ab51f98d421a1a8fbc2c50d1d35261198d48a3eb0194105850f02cd1d6e0fc80810eb51ece3d287b2a3e7021c37f82a9052d47c6350868a8eb70dfc0d787a30fe61d6a8f7d169017147b602782ab23d708cc12951e9858a1a9a8f3c1ed225a45ea8f2c08b2351478e07482e09a931bfc04582a70531344e6a48d12a3c3014c8efc23104a533b61a581ae807300dc01c8ced192e331a8eec0bf05c1476e07c8150a3b30d2c14151d7897e164c2be51d58dfe08148e9c2c30715474637f836b06c62c6a8e6c6810d821ae48e641bf81121c1c37f82c105c202fc07481bf239f) (q (ReplayFast.packedGroup 6 0x34041068d15030a086c2d785b507e6344425a86a51a2d48be0d291530072492492287b100da47946ac81ed00b606b467980b923e2488e10692139af20adc6cd51f180da47943d880d3018a083c00082b71b0e15dc6bf842f0746492a679c03903da1ce439e883b10561da43a58cf30b2208348d6d22523e205c48d6924e99e71cf4415874b22a600e40f6805b19e64864685d15301a6031468a85771a1e342c21751538072492492287b100da47946ac81ed00b6053c10491f11af2366c15b80b90e7620f43de91b522a636428dac03901a6031421783e7074636320d2c1a9034a358666c820d248a33640008209079201b48f286b90d8614ac69f8d57856e341c6c384fd0cf6315a69fccd9041201b40e2803924921ec48f28d5903da016c05c873d10561d2c67981c91a06493c27e8ce3192e09b46b04d039992325c1368d0299e707b402d92411a0213f49214cd9838a00e492492450f6201b48f28d5903da016c6bc8d9b1a7a0adc0e381c9017233c466b873b192e441c41e8d57053a1c743be91b4807300e422247238f6201b48f28d5905060a1c1148d650ca21c8a222d2450f62034c0629255247210ba01ccd3f00721ec403691e51ab249240f6805b248a349405c873f10261e8439d883d0efa1d5405f80d1069606bc0068283053a496201cc7b100da47946ac924903da016c9228d2501721cec41e877d0eaa02fc06281c5007211148cb8cd906960f9c0da800d01ee0a0c679829d00a2029266ccd3b038e33ba222c039038a11143d8806d23ca356492481ed00b6491469280b90e7e204c3d0873b107a1df43aa80bf018a34fc1a59213036a48bc0068cd905060a7405283ed19c134fe222806d1a6f4794675c3ed1b0100e60e284450f6201b48f28d59249207b402d92451a4a02e439f88130f421cec41e877d0352484c9178ceb000a00ec01c8d55199e488c1414ceb888a1c1c67585c90416496c69f81c71a6e339a92dc4450e0e33ac2e4820b00da47943d88d59248a349492481ed00b602e439d883d0efa06a439f88130f42484c91781c524ba34dc69fc3ed1a8934de3d8806d23ca356492481ed00b6491469280b924621cf2675c06d23ca1ec46ac92451a4a49240f6805b01721cec41e877d03521cf4415873f10261e842229213245e069c0e2874b1a7e082c2d184f51a6e496c6808ceb24bf05b40a9525b838e493c6734d378f6201b48f28d5903da49749278ccd1a76496c69b525d9a0e3324681925ba20e46061149180a49f016c0b88152a45f072469d8d3704520a7c1414d3fa48a49243d8806d23ca35640f6805b1a4a02e439f88130f4211140d49213034e071439d883d0efa1c741bb80d30196031438386c3041e34fc0e381c924b603fc66c924f245e497427583b9085e00cc22e8225220e004c14e839b050635fa92ec0ff0d8a0c340a5525b99fa1c4467d524f8d8a03fc0c78cd9061a050a917c0d3017e031421580a719be15dc6714cd980aa01341f38cd89a7f01b48f2924506ee034c0628d511a7635341f3922f1a7e0e8c217521380da47946928377079207b405f80d101961c1c36286c10d7208c412f861f06fe0e341738645064e082c0b2815f0b9215cc1f883ed1b7d11163d8806d23ca356492481ed00b6491469280b90e7a20ac3a58445249e362a222d245088a49543d8806d23ca356492481ed00b6349405c873b107a1df41a5921305060a7492d5213a48a111492a834b0f6201b48f28d59249207b402d8d2501721cfc40987a1079202fc06880cb044a479469286c10d72097c30f86a524260dfa92dd245088a49541a587b100da47946ac924903da016c69280b90e7e204c3d080bf01a24966170838d06fd495e117822d0cd2415a92ac06d23ca1ec4929c87724a3469469a44238ca2108a926c7b100da479469081ed00b64932927c06d23ca34ec3d88d2103da016c3888d87249b082c90ad2191a0d349615a9214888b01b48f280d3018a10ac222908908623494925c3e71af5349692487b100da47946ac805b056a0f9c6928cd9006e45ac69f5249a48a0f2403691e50f6207b402d847508e6119c8b08d351b1600046e88dc92112366c1058ce50696354468c81c9236705c48d95247874617a2922c0d301a21a2c351806d242209cc1f68dc6a48705dc0a95241a44a353291fc37520ad106e15a834b001e00440da841b051148f68508db6a36b01b48f28d790f62356406980c500b600ec1148013050a0e5432891b4a46305c407c882b229d48ae0b8904aa43305c48ed5161a2c236c42368dbaa3e3365c1058d089ac71ce405c407da1123642036c07d01a60344036868b23e2486203ec07d00da48ac13591f11b9d01f603e826304d61ec403692310cd6034c068868b1ac6353a918d1f11a65358e036922b01a60344345868f0e0e1b0435c86ff23e21a8c3128d630b92371c8508d490b6a36e46c485771ad30d2c5cd407d80da01f410491f104d63662036c07d041201b4585cb0b05760af46b44b0b9aee0ae46cd406da46201f4104922b01a2031437f806d1aee35446cd8dd11616362c14d823304c63592585c7b11a6a02040f6805b161602e439d883d0efa1d5406980bf018a0d2c1158283053a442c0d985771b7642842178db124770e8c910c3e71b4901b6918807d041248ac3d8806d1ae6365c698923b1b0e) (ReplayFast.packedGroup 6 0xe41068cfb0f6247946ac81ed00b633cc66480b8888b09c4007820b041a010c01c87b100da47946ac81ed01a6016c37f84450e461d1c8508d61235e03e41a58b9f036a19e43ab92311aa11d1e6d88d4122c211ac0e484488e470714222827101a2034c0368039001e083467d820b00861ec48f28d5903da02fc02d80b90e7620f43aa877d0f7a442c39190a119b203e40da834b0e8e34f266ccd091a1e106c21147239b1e0d2c66c444584e20344069806d0072003c1068cfb04164794679872284e30344069806d001e4874138877e801f010c01c87b100da47946ac81ed01a6034402d8445001e33ec1048001056e34ec683914d02e233c48fd81b099e301b48f2800f088a0344069803919f6000415b8d3b038a441a007c44500da00e468b80430f6247946ac81ed00b602e439d883d0eaa1ef467882090002340c0d8800f01f2343468390a12359340e3d8806d23ca35640f6805b01721cec41e87bd0086454c8c090a11a06003c07c91ad8846343a681d1812142454c3d8806d23ca35640f6805b01721cf4415874b0e7620f43de80431a0634046a181770846054c27a91ac9a0742840e287b100da47946ac81ed00b602e439e882b0e961cec41e87bd00860724681924f09ea46b42118cdf192e09b46ae51ad81a6032c1ca83d6a303071401c8d410392337464b826d1ab5454e0e2806d23ca34ec883c1c919a6325c1368d5499e31cec41e87bd0efa1d546ac81ed19e206cc0d8800f220e0d2c6c78d9b2142108c6c84cf183da02fc06281c5220e442c8a98d8f1a7a42840e381c91b2233c466b8651009a108421880a6a2a71bfc1a58cd9173e428488ac7112435442e6a88d9b22160d2c14e81b5001a0a0a883cd7919db481c6c34ca18e8602e2107c34b0ca215dc2bc841b050e0a2420f8ca10e1a0dd492b40b79a2a15dc6874043807201b40f680d301a2083c106820b008633ec6768d3f0efe428490e91af069635846ab80b69ac334642388d0e9aaf016c8d9477f8416083401c87b100da47946ac81ed00b63504686877f01f205c48fe4d3fa3ca35f490e8cf299f733ec15a82b71b1e48746cd4cfba3ca35e46be921d1a4933b6021820f0416083401c87b100da47946ac81ed01a6034402d80b90e7620f43aa877d0efe428490e8cc919da06bc00680f90512445468c4ced841e010c664873d10561d2c39c883b0ed208342c881ed035a0d2c8d64cc98e7a20ac3a5806d23ca493469d477f9a1a35f46c780f919d9010e107820b199209c402180b7a4123542021c06d23ca00e467980b7034e06a40e287b11ab207b406980bf0196016c0e381c9008611ac23884491a1e33dc66f8da7192e441c6ae829d007608a4141877f10561c843a58013249e0e5427a83d68087072405b81a703521bfc4d7910b19ca119420c8413053a0ab46e48b85050e3594021877f10561c82679d18f08e2362a664c20f041a01b48f282711992339e69292129993083c10582710352071401c87b100da47946ac81ed017e031402d80b90e761cf441e882b0eaa1df43de874b0e4633648508cc91aa248946a1841b0ca2107c143843101220a740558ccc999306a40e2820b0f6201b48f28d5903da016c0e381c92432339c6648c9724b933660e28d41038e072467a8cdd192e441c8c08d5a8e471ec403691e51ab207b402d80b90e7a20ac3a592151a7509c60e2803900da034c068868f243a35040e48cdd192e09c2107c0390f6201b48f28d5903da016c0d28d1719b2083c2228001056e02e439e882b0e961c8c3a9cd1524323532391c72300da479401c81a50f623364107844500020adc68b8d5903da15dc67990a11a861d4c6874cf380721ec403691e51ab207b46a08d0d0ea705c43a947238f6201b48f28d590072345c0f6805b034a3364107844500020adc05c873b107a1df40e281a90e4633ec6d64723835207143d8806d23ca356401c8d1703da016c0d28cd9041e111400082b701721cf4415874b0e7620f43be857719e642846a181c7039233dc66f8c97220e0a743914cf3834e07b46a08d0d0b36493a66cc06d0072345c8f281a50f6235640f6805b0412086c1a582b5017233cc39d883d0eaa1df422281af001a0a2466c8dad1ba2428490d4cd98072336268bc0d301a2342c9068dad243e48f2685c68b243a1a8c6d684691b5133ce0e2806d23ca00e40d2820904360ad41a587b11ab207b402d80b90e7620f43be844519e636b46e88cfb9a9a42840e381c91b6e33ec6718651220e0a741434cf3843633662bb8711135d111601c806d01a603443459211243a1a8c6d784051b51086e6c78d97214215dc6c841a5a31e15dc6c34039888a00e4922806d23ca1bfc0d28cd9173e086c1068d791b3646d43288d908437069437f8cd9173e454c924924507921ec403691e51ab207b402d86c10d72083c68b8001017219cc337821b173a2e846b0861f01f21a941f68d1099b306948a9803903da016c66c8cf3041a48948d98d0899e7454c92492450f6201b48f28d5903da016c67991f1017133ce66c8cf301f2342a66cd153248a069c66c820d23e234fa0d2c1a522a600e492492450f6201b48f28d5903da016c917821b0172488c68bc3c90d721b0c295820f1aae000210dd15300721ec403691e51ab207b406980bf0e721cec41d883d0ed21d540d880f91a12)))) (q (q (ReplayFast.packedGroup 6 0x122c2d685a90de31c1c36086b9058a1a2c34786a30d421894021c50d0b9900e6021827f007110566e882b708ea020402d80b90e7a20ac3a582671ae60c6c3a9427fa14236b41f383ed1b46109c6e14039808600e40708d4c841f17ec5d640b7857e47ca01cc039008637446db84710102068402d820f1b2e09fc6c382b704ce35cc18d8d4d030a44848a580b684ff1bfc04591a905921c8a107c03900863744238808100b607e415e80b90e7620f43aa877d0f7a09fc8f28d870ca20d2c1078289001a06ba13fc03900863744238808103f2016c15e80b90e7620f43be8d7304fe361c328834b04560a2213fc04300723744238808103f2016c15e80b901161cec41e871d0e7220ec39980430102016c37f82bf23e60a5c14d8ce3053a089401b81ad9a06024c20a806d834e004a021c039001e06b4378827f0086038406d80e300da0b345cb40438072483404081fb008606b4378827f1aae0adc02d80b90e7a20ac3a5873910761da400782c1034a354c6c98b970636441e0c291db1a2109fe160827e9b37030c17346f1807206b43788d9b011a035421783a30586086c1f38d8c9b37023406a842f0746428438892211b611bc60d6800f0de203840718b97834a3512378c039241a02040fd80430de2355c15b805b01721cf441587730e7220ec3b481ad2142003c0d28b971aa7428400786ff0b2a0fb46c7838b071a3504678c18504412e5e5cb8da8834b02340d24b97856e016c8c48d6e8de300e40d6827f8e2242846d8808d001e0fb46e481a588f203c4678842e808706b48508039241a07ec040800f0d721bfc361827f1aae1bc48f281a51af20b341c5804306360e34683852b1a7603e427e922b22fe06a433d8b968de334dc15f8d37007209fc6ab81ad011a1bfc021829b04661bc415d8d528de3023437f829b006210b42188233052e0a7490681fb0102016c05c873910761ccc68191f30de13586337867122ca06a45534d578002366a69bc2671acd09fe13f82bf0072481a13fc1ad008609fc8f281a51a6e109c9254043811a003c37f80d901b6038c021829b0046035c23c91f319c109fe01c8377161606b490681fb0102016c05c873910761ccc388827e9a0700dc04b46f1a46a334213fc08d01021bfc6c5829705360a740188233085a359421886f10076025c67241ad8aee06b46818577007209c20d6c0390aee36ec0d68d7f056e48340fd808100b609fc05c8d1781c2350a13fc0390aee07ec02d827e835b15dc0d64d038586364213fc73d10561d2c0f682711b220c6c05b92191a8509c63888dba835b1bfc0d64039858a1cdc16280391b8609c413f473583de353213fc68f00720fb46d6921d0c1635cc1358dce84e300e46e1848907da36b201cc2c50e6e003c38387350072023413f40398e6a1a2c01c82710aee003c38386ff1b2236cc1c58cc90b92350c2da88ea999344a485e4735807209c42bb87070d721bfc3618489090a369c664852b016e13f42ca85c9172909c639b800f0e0e09c4046848504ff10ac21780250e6909c613882b50aee07ec040805b1b66038c23480b90e7a20ac3b9827f0d1e17cc1f68da7243a35b411582568e6b035c222c3a301d2118213fcdb309120fb46d342718aee09c43d88445231d09c637f8d7f035b022c8d48270807306a40d6827f0072340c16887351b2d340e68a800f0dfe1cd46cb838b071a48ac6a64039858a00e2678c02501ad00e601c873788fe470201cc0390e0e1cdc0468485085610bc1d18461011e33c4168806d07da086a678c737011a12142158707085e0e8c230802519e11cde01c857704fe06b40d4800f0dfe02dc6c882d107160e349158d4284ff09fc39a8d970636099c6b947358dfe0d2c6c3808b23520b2c391c29b240635ca13fc6ff00ca00e413f821b05a2003c1c585771992023424280d705be1a2a13fc0390aee06b40d481ab0102016c1e484730e46340c247847f1a2e01b46c880db006e0234215842f08620e5404a87370e6a20ac41e87210e76004c13f80b89a2f11fc36086b905a2469c347831b0c49340e2bb80390e0e33240468485085610bc1d18461011e340c16883ed00d9340e2bb8cc9011a12142158707085e0e8c230806519e3003c66c4cc99b220c6c0f6472380ca003c664847f0e4635fc6bc808d08560b4434584a901ad3326032800f0e0e3324046848508561ec42178d7907460b442308cd981d2035a664cd7f011646a40f6c2671ad900e62bb86ff069600e40d2808b23520b2c14d823303da1ec637f877f81160b2c14d8031090a10ba0f6c1ed1ad900e61a58473079215dc040805b088a123c23f87231afe34ec021808d0856038401b843122d60ac401c868a8e4711fc36086b9011646a4165868b0d1e1a7c31244458aee1c1c37f8445011a1214215842f00620e8c230808f07da010c165829a888b1bfc6bf808b23520b2c138c29b1ada08cc0f6c2631ab906c6345921d0d4636a203ecdd109fa3462036cd971b26335c2bb807c8087361c6698d810aee42246bf40398d463602007c06f00da1ec406980d10072003c69390a1243a4952007c04300721ec403691e51ab207b406980d100b61bfc007820d041633ec13884450efe428439181b10eaa20f439d80b91ac246bc1a58b9f1aae19e46a841b1836206cc07c834b1a111c8e06880d300da) (q (ReplayFast.packedGroup 6 0x6840f7917b063634f25cbc39b0582019c27a800f00b61c1c39d873d107a20ac3de87af083e0f3421883e70be6097c00d80290062106407885cd1b3e155c1e347aba3ca16a42d686b90d8636046bc84138b820c6c2934395858206b634586a30d420fcc6e341a38792326401e80390102003c02d822d1aae11d41f68d5b035a1ebc415873d017207bc0d18d431a7a083e1618b96834700f41e48c99045a355c23a8081001e0fb46ad805b007206b43d7882b0e7a02e40d181ab03de1eac41d873303421c1c37f8411041e104c0478037012a105c0f38a5a835b003c2d481ad072a0e6c2bc8da1811a10ba6adc2b1056e0aec6b38d6f011603c4681d12901ad06b623a800f0b5a13d42d4805b079a0fc42fd81ac8e3b1a44338871c993300f401c84871932363c2458d5708c6020402d8d4103de06146ad91e5063635f46818d0c9ab700e42438c991a0b099c6b54c99807a00e423e83ed1b26122c6ab84630102016c6a281ef030a32648f2831b1b023444681c2b7229532661f6803908fa32561338d6e8e8f1c743388bb28e3b1bfc8b28bae889311f42438da88833019c890420f87921b0435c86ff045a18a46a18d511a72194410744139a7602dc666422f99c202dc6c0422d8d821ae46ad403d80de00f2036c7550efa1ef4116403d8072003c036834b045e120c2d4803d0826069c0468039090610bc00785a9004a354c04684830856428420881a10e0e1b0435c86ff135e18a423584491b52023c252874703ce358452e4413807a00e4007822f090616a423a8413034e0234241842f004a003c6a94413811a00e4241923b085d00f601c800f045e120c2d4808d085e0e8c03682b503f2020402d80b90e7a20ac3a58413007a34140d3c08d085e0e8c012842b0582069406b80e920f100f6117808d0072120c21783a32142003c2d483950b5a13d403682b5010207e402d80b90e7220ec2098d9d007a1cec41e871d0e6608ac64c80131a1a069c287918d080636aa209c3ed07e20f9c6d085c11b3d08be036834b03f200e4040800f00b608bc23185ad09ea32542098da700d245542868d0f1b6a03e40bc81530e9620ac3ab81af0832350c0e48cdf010e0b0466748f1859e487220cc377241d104e01c806d045e325400784630b520d2c37f847108ca104c20c8b8511e223d46818daf1b92129c890c2c101ad36be16781b09a071bfc47a88f1001e118c1bb86c50d72354c68191609aa71b0435c82c50d161a3c6678d52992b0f24236846722c236cc39bc2c50e6d08be03682b503f200e4040800f00b602e439d873d107a20ac3aa877d0f7a1d2c1178c95045a369c8aa84871a1e16b407c84f50a1a054c0bc8db4992b08bc03682b5010207e402d80b90e7a20ac3a58039001e1c342d684f51ae2368c64a8c991b4e45546874d71801e1c342d684f500b636c46b8850d01f2054c0bc8dcc9b470b040d8921d0d161a842028dae992b00e4007870d0b5a13d403682b5010207e402d80b90e7a20ac3a5873b107a1df41a58d0504560a2420b8c991ae20b1464a4d719b62455468c4c9983f202048cf4c958e1a016c05c873910761f2c1bb800f0d8a1ae464a8c991b62340e8aa832c99331a2c35186a104d6371a64ac00f0e1a16a42d785ad20fa1a44201868b1b9a14346d8470d890e122c6d8422f80da0ad404081f900b602e439d883d0f7a1df43aa8039001e340c116822f0b5215e61f883ed1b6a17046d9422f80da0ad404081f900b602e439d883d0eaa1df43de8d03045a00e423e8da2845b0d2c15a81f901021bfc2bc841b0ca2107c14488f5050e10c4334800d045208bc116829d0e1a06bc0e283750122415c64a8c99009e02b2681cd03058235c46dd87371b470fb46d94d7180da0ad404081f900b602e439e882b0f5e1cec41e877d0eaa00e420d83ed19e5340e1e480390d821ae46818dbb0916356e162868b0d1e354e35086249a0701b415a808103f2016c05c873d10561ebc39d883d0efa1d5401c800f08360fb43918cf30b520b146e485c107e23732679c00f00b61c8c2d685a909ea0f341f885f30d1e37242e08dcc8e4711f42458dc880db00e40368483011a10bc01886ff2392120c2088d03231d01b601c800f0e46368c036847522c233cc034808b057e333a036cda3057a07e401c8081001e016c05c873d10561d2c03691e519d635f48aa84871a0e16b407c84f50a1a054c0bc8d8499d747946758d03801e16a41f883ed1a0533ae23e8cea80db368c15e81f9007201b46a94d05801e016c6b59155090e34142d680f909ea14340a981791ae106b66b885c11add01b6045808100b602e401c800f0dfe0afc6a480b7052e0a6c14e8023044a01b466781ad1b4d333e38384870b5a16a406b850d01e217320d6c73b107a1c7439c883b0e66020402d8d5b19ba00ec0d6406d8102016c05c873b107a1c7439c883b0e66333c01d82631ada33441cd806c999f1cec41e871d0e7220ec399808100b63574667839b006e01b603680929aa70af404081f900b602e439e882b0f5e003c6bf8d67224235f48aa84871aa6341a890c00f00b60e6c2fd83cd07da13d46c0910b88fa16b26d1c0390e4624da6a9c5ad01f213d48bf49379b16022c8d48d7704c624da391c48b0e464794167921d0d1e35f430683f31b111c8e00787229a0736042e08d848e47) (ReplayFast.packedGroup 6 0x20ac3de87af01fa0a0c13f85a9034e33ac2bc839b084633ca141cb97058200f402181ad00ce00e400786ff086a06ce1a588e70e22035c0788dc8808700f45cb91e50102016c02180fb19ce02e439d883d0f7a00f407d8b9723ca00e40408d6b04fe11f42418723084636ca07dc48b08fe370a021c03d172e0b048f280390102003c02d804319ce02e439d883d0f7a03ec07ecd791b26355c0d284231b2103ee040805b01721cec41e877d0eaa00f401c86ff086a0d2c5cf83e7036a06cc388870f1b4a003407e80fb19463724213828304e20dd4331865320ad10d638889368087020437f848508fe36cc6c98c9f1a26360201ecb971ade010c2478b9723ca02040078707007a0c6c1f684351b4600043a985ad0b5213d489047538102016c6c38753056e450221ac3ed007a2e5c00782c10dfe0c6c1c5838d06ee010c24791e500721c1c2c884350b92355c478868b1a8233242da8948807b010c5cb82c100ce00e4040800f00b60fb467d80b90e7a20ac3a5803d1b4605e46ab8d971b1e42846678c9b9b3e36420bcc2c123ca019c01c800f0dfe061c2d685a91ae2069c0bc834b173e239c3288ccf1b4d05e627a805b1afa147c2868d071b0a03e40bc8152830f1bfc6d68d871ba242841a592331b6d00f6040805b00862e5c16083ed19f602e439d883d0f7a479401c86ff193a00f464d8d791aae363c85081871b2132760218da3172d09fe01c80811ba2361c13f84231b6d00f62c887110079242e21b890a80872e5c16091e50102003c02d86ff00860ddc1c58d5b071a0c6c1f68c9d000210d46d782b701721cf4415874b0ea6121c674cd0d243235023a9c05b0ea510d6040805b19d20adc05c87390e7a20ec41587690e96485c21a4ce980b636ac69d8d0724621db264ec05b091612246d68d0d1a8205dc2da91db0e1733a411044238736108a20ac4151b0d10d66788d00873f31bc2cb8c56873b1bfc5cd85971725010e1f6804303f234142438d8e80870fb45cb91e5193a339c01c808100b61bfc05c873b107a1ef40218c9b1af2363c6ab90a1090e36446cb81878ca2061c5cf8421073a0e7c1a683490e1610d482b4043972e479464e8ce70102016c05c83ed091e00e437f80430e2236bc1a58b9f0ca219bc3398ba1173a1a9c3088dad0906369a6d7cd87090e35f26b7c1f91ab535ae8f28ceb1b0d32765cb91e50072020402d86ff091612142448d0507da363c64e8d7d1b5a369c689c34b056a2e7c05c864d0ca61c3c39d883d0eaa1df40d981b5001a03f407d923f050534160fc81fb1b2d325624787070b6a172464a4cd19a7a0ad469d4c958dfe2e6c637828106f635e25cbc00f0d8a1ae44ea8329192a118c5cb8cd1045a45546894cd185860004906847508e245c40d2916122aa36da5cbc463091e119c5cb841a992b2754161800f225200e464a8cd104ce35bc07881a51b3a035c6b680010116254c3288d6699a3325437f89d50586003c1c580390e0e123c5cb85c904ce34e46b985b518de2524664868b18e219bc0004c959a0a32540f7873508fa351264acd05192a099c6b7847b1ad5325668289d5192a0004161800f04ce35bc0d28d6d0736334415b917c9a0b03244ea82c3001e44a41f68d0503de1cd46678d409a0b0fb424789d5192a000435c86c50dfe0b0c007838b06520e3401c808100b61c1c1338d6b1a7245540c285c91ae616d463782210cf644e2668c9d51a720b0c0078185192a000406180c9225200e4040805b017244f439d81c9107a33443de80b70846359a64ac47f192a12241f68d048e6b07ec39a4dab9a7633c62da8cf09b3f022c91489529b3b0b148e04d6988c6003c2d491611b52109c2e08d9d07fa36aa689c463045a0b1434590a10d46370c2378db29a0703c44314ce59b861c446e44cdd8be617e434386a11b8d326641e87bc90c7022c15f80d68de30234215441b88d211948a844138dfe022c14b81a385ba035a0c3c423083a35e421b80b719ad010e39d883d0efa1d540fc8081135e24dc20d873b107a1ef43aa81f908c6030c0648039010226bc49b841d069610c421984370366369467281c500a2029a01ec48f0e0e172401c86ff1ba2354449b85b51ad100e60078039007a010c06c80e101b6038c69e8ccd0586021c6a2847d1a05010e0c38daf034600e40078c990b5216b40d0806b0e0e1bfc209831b008617040788d13033a1064043886303ce06a442e40438e0e010c6d444139932068c0c38daf058206c400780390b52069c01e91af0825061e37881a30072003c64c85a90b5a068438386c50d722e5c16185c101e244a419480d70a3e05840438d411b5633740f3818703922172378c6f10cd6068c01e8d8f1b3e42848d746f18072003c64c85a90b5a00f43788d569b5f00f464c8039001e16b42d481a31b5e368c6ab846b23ca123c27a80810e0e0b046da831b1ab644862e6850d1afa343415b919e9b6b00f464c81a31b5e368c6ab846b082733ec2094daf891e00e40078c99172d367e5858412972f16a42d687070d8a1ae42e6850f0651104e0d18039001e32642d684f5007a020402d8d8f22aa14346848d9501f207dc0bc8395817244cc0a941a3879200e40078c990b5216b401e808100b61ae436181a3034e0fb41ca8d5722c21eac15b8d5b01722e5c6c884131b652e5e3288b969ab7))) (q (ReplayFast.packedGroup 6 0x11c43288cef1a0e05b40a8874d10261cfc05c80e11a75104e01c806f0dfe022400781c3020203cc888805b1b1637440d98083241a1d34409873f082a02e203ec1870072003c2098187001e01f42d685a9079203ec01c88770d721b0c0d891110506149c15f85c104fe10d41f685790ca2360221ac00f02fa444401c887700b634646c58d770cea354203ec1870072003c03e8413811a10bc01783a321fe48da03ec0fb07922c2c0c3803910ee003c8b0841305060afc6768083222a1bfc044800f038603cc888803900de346403e917f082b03846a84413807234d43888d3085071c1c37f8282835b00e49294187835a061c06a80fb23ca08bc0df439d810645fa1bdcd07245634ea0dfc03910ee003c6958d35034a46920c3c1ad030e0354064803910ee003c37f847d0e46120c6958db303861944016829b1b01061e07d81ad01aa003c0c381a519c9061e01c806f01f62c2c06a80c910ee003c37f81b12222070c01680f302020a6c0c380e119da35443288d42836300e443b8d351a3e46ac8d241ad81f600e41f681b100de06fc8f28d25035a08be888822e83db1c448a841bf80720fb40d8806f01f62c2c0df41b181aa033c064803910ee003c3868ccf090606c43288da6837f038c23180d50192003c02d86ff035a44440e1802d01e6040414d8187082242848c78d0d19ea020c0b6913e830f118c01c887700b6061c04180b90e7a20ac3a581b30ca2343c8ac8cf68367016c68c915919f9061e23180d50192016c0358187010a02e48999184835b038c23180d5019200e443b805b0dfe349c69a90a1234a34a46a480b7052e021468e8ccb053a02e401d843722d2025a07dc039001e1c1c37f82c50e6e06cc39b82c50072003c38386ff01f60e7407d81ad0e6e00e41bd83ed03da0b143458039001e019c4788419217a349c16e81be83db0b1407d868b0d4200e436286b9065a44440f6437b8e0e0224043808d199611744858d2881f706b439b827f0072003c35c86ff0d860324231848509161224037841307da34ac07d8db32222070c0428d110a5603cc27e8b9306f645fa209c039091601bc244846301921cdc13f82c5001e016c37f81b11a4e020c15a9111038602e468680f302021cf467a882b02da453a117c6c50d720c9a0d6c737058a00e400787070dfe06b40d9cd231b26022489681c3004204041178489245906b639b827f058a00e400787070dfe06cc0d6839d9a560a0e044912d03860084080822f845e035a0d6c73704fe06cc01c800f0e0e1bfc1f681ad11e2349c044912d03861064080822e835b0b1439b827f03661a2c3508039035a02240f6cd1f04d634ca0d6c73704fe06cc11690a100d20fb4162868b035a0ad40418039001e016c6a9806f083602e439c883b0f9607b435086910e6e09fc335803910ee105c83e84051b9e16d46a7427f81c2038c6a241b38072122c037848908c603240d682b501061cdc007805b0dfe02e439e882b0e9606cc1f68d2b01f644440e18d1101e6040427e925f19f106ce01c800f00b61bfc693911103863434079810122b233d20d6c737058a00e400787070dfe06b48f28d811a42022489681c3020206cc20c822f81d207aa0d9c0391a42022424483ed036103f601c800f0dfe348c6bc808901f906b6162800f035a08b43458069082634da0d6c22f058a00e40648485091612240d681b1030e01bc15c81b2845f036c071822e8367021423182c50072016c05c873d10561ebc1f68d2b01f63374888915b1a2106c601c800f0dfe349c07e8d7c835b00e400786ff1a3e03f46b341878072003c37f8d291afe03f68ab81c280df07f41008d15222234c2021c5fb18e900e60378038807b31ec3398c76807300e40078b9700ce4794160803d08c6010c0bc8d3f036248340c38d5708e203f407880d70cf2254a0c3d20d0072003c37f8187069635a44738cce82f3010c23182c1079211b423980fd034a36748b040fd9b8636cc0d385a88087118c233846b08ca106c4d785a911e2069c6d3403d972e35bc01e8b9705824794033803901020684007805b0e0e1bfc02180fd07160e3418d81ad036200040d982b701721cf4415874b02f203c40d280d7010e254c0f386511122350c0e48cde8367003c6c08d3b1a0e03c40b880f901ae412c04381c919a506b6040805b035a09fc15b80b90e7a20ac3a5817908f633a20bcc05b220e351207ec043007a2e5c16091e500ce00e4040800f00b603f40d88cfb01721cf4415874b073a05e40d98282873b364c6ab80f1034a326c06b41b38dfe06ca141d18b1b1503f622480fd04fe0a0c38881868507364c23d8d8e84ff03f46e4847b1b6106b66c0847b1af903f623f84891b51010e01e8b970582479401c8081001e0f240218377063603f413f8001050603e40d684150b5a1eac27a82b722fd09fe3458d9d0d4209cc6e340fd80862e5c18d803d23ca00e4040805b01fa000414181ad082a11f42418d811b660adc13f41ad87921ae436185910a5606b2141c043172e003c160831b007a479401c808100b6344468381a5056e343c13fc0b90846326439d41ad810203e427e8c570cf645fa07ec3c901021c1c35c86c3091611fc07d85c90a563604688839d01f213f462b828122fd010e01e8b970582479401c8081001e016c02181ad19ce02e439d873d107a) (q (ReplayFast.packedGroup 6 0x1a9c1388287090e01dc308801d07b10a1e37f91610172018447786511b6109c61a580ed0582019c39d873f107a204c3be87a103da0b8414e828723b208a403b80490ca235920f6c1f9071a482a0d7d1e50582019c6c081af1afa05f435381c30c22097a0d7c0ed23ca019c1f0842a82fb03b4160839305cd00e60fc91e519ce0b04033800f0d821bfc6628cb3195a11c4328834b11ea2e7c477806d107a1cec3d688110172036403580dd036632941058ca9007232e40be86910d4a19fc2f9906b0bd105f600791e519660d2c32882c10dfe2ecc38e86110d820b9415685ea807311c4007839b00721a44352867f0bea330a01cc6ff11de003c5d98671079a13ec83785c1197d001603e89d505821cdc24584150d161a8401c89d5058201f4245868b0d42105439b80051b66369c1f58db8800b2754160807d09161a2c35084150e6e19ac8f28d5902fa03b41c982e1085e0d2c0f68005035e11146a241af8e6e03b4033913106f500161a582b5053a09c40fc80b90e7620f43aa877d050e47640068005045206d420b8097086a06bc222cd4107d6353a21acd5f055a33820f6c41509161bfc02e806110b234341058418835f0d2c15a827103f21a440f680b90e721cec41d883d0f961d543be828723b200340da81af082e085483e442fa3ca11246c0442ba21235ea211c37b1a8a037c666437b81ca0374670427188da11946d441ed856a07e405c873f10261e84905417d801e32f465c83eb198501f64ea91e51ab2019c0078d0503da32d46c88d791a7a365c076846f0aee01f46ab8ce70ca2253c0be8d8f08461ef441e873b017203748988cd680fb365c237800f196a03b469e91e500ce1cdc20a8d9300fa363c64a85b500c20e6c05c873b0e7e20f440987bd0fe210742ce843309fa13dc6c68d091b2a012c0c8807283db27548f281ed1b6e35fc1a58271001e32ec0768db71a86019c38386b90dfe1b0c39b84150b9236cc2da8b9b0b362e54290852b032201cc023804522c6465c52b41ed93aa47940f68393085635346c3834b071e0dea215d20706961c441bd838f1aa107b668289d5058247946ac86b90dfe1cdc0f680ed082a10ac217843507260b84173829d0d421bdc2bc844501ca34ec6a6834b0aee2e8c19e8b7a8af31bfc6a28dc31b0215dc1a5838f16f5111605c873b107a1df43aa84451b9e0fac6d644458aee1114224cd7d07d63622222c34b23b200340da4435856a33446c38d810aee3252217c2c108c611b4685442b8e0e172437f80611afa36b46d48d41069616d44744415891223c20f6c00f19660d2c0f64413841645521bdc6ff16f62df42bb82838ca2374213fc62f216509ee39f80b88437364c6c8870719ae11740f38437039229d2107c04520ed07b638385c9001e1bfc8d18cc1197a32b42da8b9a838703b40d641bf81e211ec06b41b381e206c623e80d6835b008c0d2c01b00ed025e8f7809682fb003c65a83c900d2086c03b8047008a458c8cb8a9882db34ec06e913119a505562da8c6e81fb494413c40fb9b6603946a1407d9b26039469e406b801e32b40728cbc8073364c6c783eb1b31003e37f800f00fa01ac0aa82cd07160e3418d803922f603ec2418282807303f403e8155001e1bfc166831b07160e348f28283007203ec245800081fb01f40aa831b22f601aa01cc06b007221dc8c98651232903ee37f8089001e070c079912d038a444403580fb245607fc6a640fb9a0207d468a40e3891608b2035c07d00d6038c0aa800f0dfe0b3418d838b071a479404680fb225a070c07e8283038a03cc242837b056e000207dc00f00d601f40aa82cd034a428401c80fa81c701f400780e101c6083a035c07d007221dc00786ff02aa4794166838b071a0c6c035827f1a2e05b4044912d03860714079873706f61944000406b80fa0554166831b23ca06c437f81ad0112003c0e180f3225a071403e919907160e3401c887700d61c1c141817d20ea0dec0f582b7050209ec00089d1134a1cdc24580a305b617244e689d72342274a0d6c6ff00fa003c1c5803910ee06b4690828104f61cdc0d9868b19920b6c45541b39a56346c67f87070d721bfc361848b091234c429585c9244e349a0d8c155036203f637f8089001e070c079912d038a01f4166831b07160e348f2806700b60a0c0be837b0186118c041913d017203f468041b180fa0554166831b23ca00e469481ad1ab233fc0bb800f00fa1bfc1c5838d0072016c39b8d1b1a56119405c87390e7a20ec41587690e9608840ab85af0b6a45ba0c3d111065105b607080391a35055601c86c50d720ca488882671a3d03f602d912681f734b4695407d807221dc00786ff01f601f46918d570112070c01780fd0ca23644850842f1b1e11e41f68d9281fb01f407e82bf1af101f607d800f0e0e061c03e91e505820a0c0df81ad091e0234215842f088a106203ec1870072003c37f807d02aa0234850842f1a4e00bc0e1415580fa03ec5858187007221dc007805b0dfe06c4044911103860a0c010802f01e6040415f81ed0b5a13d40d984150ca235b46d38d0f19ee08ac0b6841302a910568888d7f1a0e07f420a41b380b634646c58d771b6207f411581b308271d34409877504ae17cc1ec41ed857e00e4037841303da105637f8089001e070c08080f3222200e443b805b010a) (ReplayFast.packedGroup 6 0x1d963ff87e28eab1ffc3eb47538ffe1f223a6c7ff0ec91d2e40f880c8e93207c4024747903e1f1a3a1c81f0f711c3e427870e8e7f213c403473d909e200239dc7a510291ce63d287cc8e6b1fcc3c8470590961c12392c8490e091c8e42087048e43211c38246b790521ada38fc8270d6d1c3e41186b680271c94009470d8e42004a33dc34b03f20ad41bf467581f2017438f46538b1643522fac6e521e5167604590b68af3022c85c44f780d24192056c087015902a604380a888530234214442d811a10b212fc06704bd0a6e045829a8527022c149429581160a5214bc08b052d0a66045829886bb1bfc1ae43d980d20f6203dc06300f5029e04380a6814b021c05240ab810e02aa0b3c06502cd0d7e37f835e86b71bfc1ad44498112411a0dec089037906ee04481ba838302240e043db80d20f6a1eec06907b90f5e03483d6806b104401a40fb811603ea20dc467083501be0fc806e888b0ea48464435801e3312217c00f198110ae0078cbe882b003c65e43df801e32ea143c00f19710a0e0078cb68503003c6594271801e32c2117c00f195d08960078cac8437003c65441ed801e329a0d7c00f194906960078caa830f003c65a417d801e330a0b5c00f1925055640f878481c7038c0e481c71d39038e76381cd1df502e60228063220902de010802f07b101f603483de80e71fcc3d140358d8a1ae40c38034807b00f413c40438b2e2bda01ac00505860ddc38386c50d721bfc894832904120e2c02180ed006a022c6a480b7223e03ec18681e705b6006c03e807302d6465c0c886f9017209e453a8a5b153229245568aaf0aee19941b2917481731b1418680b9082e28f419b8a788173290c19b8a9c806b010c07686ff000a0b0c35c86c5065208241c5912906ee1c1c36080b903ce00d40aa915501c618a4000807d232e22840d9845d02f900f601e81a50352358455641a58dfe1d1a0bec59104f21c1c0f380ed0d8a1bfc03e830f232e296c54c8a4914ea35841b28aad05b628cc3349175155e43840c8807a82ab1c1c0f380ed225201f40aa9197114100f601e867118e9055613c87350e0e079c076820922520b0c04286c500fa0c3c8cb8a49153222742bb8d731a9a361c67182b3066a037489e40b9a25203b48984035800a1ae43628329041244a416187070d82079c01a915501c618a400080fd0ca2359c69d8cd31afa07242fd889b152e06cc20b845d14e500d638381e7008603b435c86c5065244a401a8d1b1a6203f4665873708ba34ac2e485b5086e055453840358e0e00140f3804301da1bfc16186b90d8a0ca4104838b225200d405c817d1a9902e638381e701da02e40bec5771122055603e9196817303246c3817d03da338a01ac0050e6a010c07686b90d8a0ca410491290586021406b8463006a34e46a68d3b199a017c15985770ca21d2439b8489084635146a080b9086e0e6c3a1841d00eb1e943e04035800a1cd402186b90d8a0ca41049129006a001435c86c5065208241619129008603b406b870703ce021437f80750ca21d2439b84890846457403e919714aa09f41408a2f227a0abc0b4919080fb011c89a40759ace09848a38d54806b0b0c07680d708c61cd40428577082e35cc6c38ce300be0acc0e480dd22d644f401a80748087003c65880431a9209846574043801e32c402f8cab000a32b40f786ff05861ae4362832904120e2c894808519660acc0d281af010e03a403e80d70002118c02181b3199e01ac65c80b9225e4622021c0050002003c65882c30d821ae48d18155037e32e4314804282ab003c6608cad0e0e32f42e48154835f00140078cad19560b0c38381e7194a06bc0e491a3114206cc65e845d086e29d20d2c00f196632ac65681ef0e0e06943288087019233140f38ca503db1a2c0e482db110e22020d7c00f195a09e438381e7194a072454c41a5801e32c465982b30ca201f4662416b8e0e41a422e415181ea05ac0a84005845e00120bec2831b0d05b60448207036503ee37f91c88163012483b407d810a017c00786ff058a1cdc65e806b08ca02e439e882b0ee601f412b822504560a6c659407d858a003c2f986870d1e1a842448cc30bf232e2002c00513aa479407e84151a4e1cdc03b8d2b07d634ca03bc2c10c1a47e2036c15b022100e623284711b9100164ea8067001e1b0435c82c100fa001401c8cb500ee00e46c889d523ca35e40028d570ca2003c65a80ed1a7a019c898821a8073001403e89d50582019c00786c10d7200e465d806d00ef01dc0be86a50c3e097c00d906880db01f401c816d001e32ec07689d5000a36ec8f28d7f03f2339c6ac8db301f611ac05c806d016105b602e80611a1e104c6d340b181da0b0439d873f107a204c3be87a123b207b48ff406da3ca35fc0078cbb00ce08a48a28d5c8073001403e89d5058247946ac80670d821ae401c80ed035e05b4036807702fa1a94138406d869602c407691e519ce0b0403386ff02fa1a441438651173e01b441e88110cfe17cc0d24287a23a35420b6c0ed23ca019c0b641af93aa47946ac807d000a00e41608067035e01dc07682c1050e0dee352817c80ef11f4076870700ee005c00e80450096333c832845f0b4212ba143c0670d821ae4138c61f034b069412f41af93aa47946ac807d000a00e407681f919ce019c0d7834b02fa))))) (q (q (q (ReplayFast.packedGroup 6 0x25ca44cc52d113123b63c98979129621cc4808081010a15742b1893d124a1b7c2cd89cd0ee6215c8e1871690e714b43c9897901020214439895d0aba158c49e89250dbe12ec2cd89cd0fd21dcc3d288570a021c5c0a7837706f223b437382f7064d21ce296879312f20204042859519521fa43f387d30f4a1fdc2dd85b9042e21cc2b38561124a24f425e90ab11331b7c1f084fe8f870ea41ec443f993e044c040808500fe25b44ae87c3172a24942c4858b121a22644a5849319521fac3f787470ece10fc38181d6995717342e3880d072525b665587c38f861c244b686c309d62492664c6b90e1132ae2c18b9512491f0e3e1896d077e24924b6c94b0102021466789cc8f870ed403f8085121a327c6648ccd08821f0c39f84e90f2625e404280830e121ae44b686fb0cb232aa666c79312f219946688972999324341da808500fe24946648ccd0881332604080850f861f946644ce58e421cac34e4ce381d602a2670c051089a337e1d183c699a3191c37e4c9f993e2494040808519a2332266ec6c90bdd335e3aa872499a3327c4928ccf8f2625e466883b5199e1fac3a58085010619644b64cd18fd21f4c3c98cd712f12e563c9897919a225745ca85850fd224343e983b719ad3346040808519a2332266bd0ab127a334e37286f899a3252c3f387f70fd21f4c2a1879312f212f42ca84d10b720ed424c8ccf92e6191c2f486bb0df5327e040808500fe252c64f85890b0624344ae849319521fac3a38ccd087d327e64f84ec9957191c4b94c9f8d7a1e4c37c897897270bc41b04b7d89761f4426846598cbe19623c9c793195620bc3f38c9f12ba2e54667890d0e1202040428b9312960efc5be4ccf995620bc3f38c9f12ba2e543d08793010a01fc6668441076a1c245c9c081010a1b0c2788b92999b19844b64ccb814607aa664c9cd129532fe1df84f099571b5c655895d0a9e32fa662c16119871bb42954cc18dda0c9a655c6d7195632fe31f9038997b17ac360870899771c843a5865a995f1b1c2f585e900ae0e941e34cab8f2614b42a4853d124a24f42c18c9d898213b23c0c73f0f0122b61df85ee8f27044c040808500fe327c4ae894b115a1c0c3c981d7113232644768c9d0f361dcc4e68caa99331bfc64ac5870e11324e37688cf82c20c9a3c9c75f0f2622b438180810106252c04287e50b021ad41aa88ed0dfe327c4ae8b950e1122b66578c95115a324c44c837306d2233c64c88ec992732bc64f895d0b0e324c467836511da32e637f8708995f252c08986cf0102021403f883f0e4a1f943a689cd03ae32bc4924c9586ea0dc464a8898995732ac49246598cde196264ec08101060d4c1bb8379193932de3a68724996b1f442cb8cb38fee16e2658c6ed02c2156c2924c9f8a9e327a657ccab1131327e64f894a995b176c0194cab827e04cc467833910e5327e04080850b2a15fc3b987e710ae1fdc64f85ba995316542bf4ca7897a32963f48ca38fa6134a64fc6d70e2e0ddc1c78c9d8726240264dc2c9071532661269090992b233c649c131068221ca44dc5db11352e6e39f883e83470b540d14b97823e075a5cac081010a160c5c9c94b16fb27344924b7b8c8e1bda57bc7930ebd29ce41f82ed0f260d5251ed1c52071275e176835493ab08cc14a49d1a072134431583b50bd1273625e8580935f0214238879c934b006412947ff8b1a42ec06b808703cd1c7e3a4871e843308643ff809292a70144053494f8de236841d190788f7b017427e87bd212e056249bc03f00ba037449b81510eb21cca49bc1d10125242e2c381ea91e30b14351847f0d1123be1018107037523a608682f10375239e07688a1809641ca44ec6cd046e226e2ec8032910f0b9406a84b0910303b403d487782d201ea42cc85908d211cc8034859a03e119c804484f8b161c221d6c58d01510eae1d683ab0d99212e2c2845890930e9c1e3484788f60f62421c1491083162c0f3483d898213aa41dc2c305c120ce35d86f6905712241ec482985de0c32413c0f11ae92096032820901ad208e00b9072903f078438448158b121c22409c38b10230bdc1b0480d858608340d94807828a0534081830c8fff45e43b5434f8ffe0d3a402c3a107ad200e18f83170d99200621d80948027425400947ff8f2620fa3fec3a1078d1fce27e81588fe31e74851445381d6114c05443a7874e0e9436647eda2e61c4a3f1c7250fbf1dd42dc47d78ea61c923e6c4bd076e13423e5c1710ce90cae0b386ed06490c8e19186bf0655025e03f80968f9303748b547c780d2424a3e2c069199d1f0603091888f7b11bc8ad47bb8c5642723dcc6ff214d1ede81e903a82a307c40a841bf80d206fa3d7c00f23451eb6201909a8f57003c836428581060a120dac0810369024e03f8092883f021420f43cd80c20f3212bc05f04ad056602e815882a701740a9415780ba055a20ec085083910860428420812b01fc04a43098da60c2226ac6d109a9136636884d889af1b4426b44d38da2134a144c0830511134636884d08f5320cc41247a79066200a3d2c8330fbd1e8e41987b68e47210c39147a190861f123b0c8430ec11c36415870c8f1f20ac3c7474590561d123cec83b1ac51e4641d87ba8f171ea43d347858f521e723bec7a90f151de63d487788ecf1ea43b347758ffe1ff23b9c7ff0fd9) (ReplayFast.packedGroup 6 0x7440e38dd890f7044c0ca48719e0e3e4c43889290ace21ec323894310e124a6438892912871bdc804908c9253191c321906f02263c1c7c9887110f615847a58943123e126449449439f2614b44388943093225c27a5cf9310e2191c783887b0ac20fe47a55093897643924b8c93512b612ec87290bf09a9250e4b18971128612ec87290bf172941be0328063032a3c1c438864710f53d2e43880cf019601a403183e10b5639b2783cf93019e032c034806700ca41bc37a83290d963d2c2d4852a9beb01a46fa83ed07f23c1a6fac06900c637ce6fa83e11be53cc603280631e613d2e0b48f4b0ada3e4a7a5cf9310e2033c06585590b563d2c032806307da0f847068e6502de139c6fd508d80d2018c8369019080a39b2837c87100c61bdc8048f4b20db0fb41f58e849e9701a403280631cda05dc7a550478dca1bda43dc86d093221ea7c9d04710e201a40318f931cfe0fb480950658976134282bc6e71b8d411e4388f93208e01a4031826707d239b2825c6e52069411e034806700c60fa42018e42a0770ddc196503580d201942608526a013033c06586e50b553f1e034806500c639fc70684fb1cd921c643890e09f27033c0658cd30b553da60bd8e0090e336ec4384f319dc23cc40bf8f4f82e637b2798c0651dc2018c77dce0102de37c2770c185030205dc7704ec984ae448c0ac4dbb819e032c2d448719b76018c2178871019e02f47648815095d3b2603280631df536ee43881690ada1b9437b80cf017a3b246dd45f79e6240642fb901a9e6317e42fd90349df73d3c0bb8e7890e321c445d852d1df6158443686dd0b721fd482487130ce2191c43d4efb917621c406580cf0b56191c2f980cf019a02f40348067096a1a347e3900d0bf640aa438c8bb1df6190c4384efb9176033c06580bd00ce018c2b085ab0c8e12d473c82671f8d3b2632384b49d8f33343fa4ead8e2e3aa63ef885691771b9c37b485b9176216a6e7d0d909a137261268cdd99ba0c326e3c06700ca0bbc1944dbb80ca018c6dd8e0902e638a26ddc18502ee3cc26dcc06900ce36de2eb86249b6b12ec87285b90fb61fd26d9c29b05ee0d726d7c04b00f136b600e8025005600c482284ee9b57423c1ec4da98c2234226d3c1f3071e44ea0dac577036936960fb80f902b103d60fe80f502de460a6d1c3b10d99367e081801b05e6050a6cec2b304ad1cee0fe81588cff1cec33f4d99878a014c2f74d97894e17226cac1e71216040487e47eb8e961faa42dc85b10ce047c42f48bb9176220c08d888a9177046408b88ba9b2701940b3802701ad3646033825f0052035a6c7c6d920713636334843c9b1713046c4c6ed0d99361e2c385c899d3197c2ca8ce90d661abc32a8d85a2321c4a6c0c00105a21a1a674c5950cbe33a46b94d7f8dae40e26bec3751af5337e2f585e900ae337a6bdc669012235e63908747088535de37685209aeb0bd409683109ae716542bd4d718c6225ea6b7c087011609341574d6d8ace1be26b5c0870112078a3c0c7db0a01195e2f485f10b9e091432b8781054535a624a86949acf359c75684331d51359e21b84391e8935962cb859b1291358e24b87e29ac333fc2dd4d5f8aba334a6a7c5851a9d357682487149ab71adc3aa84d09ab3163422e4d558d920c326a9c5830aae32726a8cef303923a420ebc7050ece075a6a7c08d010e129422e4d4d8a8e352625e84d29a8b12ec29a84d29a871df43ec4843810e009c00b80891086078a6a0c6470df534fe390872b0d291cb639687209a7b175c3664d3b9736195a69cd1730e2934de390872b0d3134ce32f8665122134c6454866311ad34b605883129a5712d422e4d258b2a15f2691c0870112161c0f3472f8e5e134a68ec0c9017612d2651cca31089346e66b84d09a3307347644d17858e08e412f4d1585823422689c05101511ab635686b309fd34460b084c109d6149429384870b4d343e33186730e4621443c8434f8cc609f41a7423f847e09043664d0da08214e42c98d0b8fce1fdc2dd4d098462097a259c5ab017e12ca683c3a509820f1a682c0f9072934067b584391ed126be4d785b10b6e3e4a4d7cfff0b6a3e42426c20506b206ea3c8c6dd0e291dee24483dc85270afc153823305251cce426882c884310dc2198e98883f1a5c0d5c72b106900460298148800f11c432882b701be10dc04a87330ef61e4420f8421000e00444d781ab051133fe3ba8724872b01741ca4cfb80ae00ca67cc5dd19ef1bac3664cf5818603043454cf381aa030c0d6c1ad04bd33c62868cef890e0f723e1c4810f8533b60f8914102ad33ae32b837704ee0d6a674c77310ae1fac3a5866f0caa1ab438942e981d202a2171c2e901820b8a673c381199f0bdc1ad4ccb8b1a332a64fcc9f0725333682487129957160c6554c9f901a17325cac4bb0a5e134a4aec4bb12b925e625d852f0b2e435c26949738b7625b63ba885692bb14bc8d884d312971f4c429493d8b0e171a492c5830e1124362c184ea92031b9c5bd414d820206ea0a3c14d0032051a476c66f0e2922661bb91b08f2704040de443f8f2610fa439c6c70bd11e4e4a5879312f202040428873120223b44ae8ca90ee6215c44c89250ab224f48e191b0913316542968085010232a43f387f70b721fa43d287d30f2625e425e84d1113224f4372849916f6)) (q (ReplayFast.packedGroup 6 0x197454b904115192f8e55590cb15252f667c88f9507c23e5a3dbc7b717de2fcc5f18bd91bce2fb25f7cbef1afe20bc3f388090cba2f948208bda97df2fdc8658be097cf0cbc5f78bfb17a23f9c5f342018c561a448e485ef0c821b1c36486bb1fb2487c2b58201168e2d248658b42840308045ae8b5316da2d9c2988de78b3646b2100c29d0a8647cc1bb820106ba06f400c8101020e41cc6f383e72211487e2958521243b05842ba521b897a35ca861cb2716462ca45988fe7897a35cc2a290c31afd3eee26884ff07c216e2100cfe71ffe3eec76b8f911fee080415c805f01ba48662da849ca42f00cc17f87bb89921b323d6c7bb0f59485625e90c5a18a2732909cd73218b43142685211989a432c61a5031866640c2907c59b18b940c66398c63190a14c42cd86732061469607f8328a32b0bfc1ae917d020e14ac8c5475f85fe464c8ca920f06ba1d7c8d2520f86ee26bc535475f83421d7a906c33d16d947ce2a191f316b6432c5b951f38dae40e487d882f0ce61f9c5aa904116bd46b633984f694d7469453591ad066647ca4d7c4c902c6330a3afc9af172e1d7c3f289cd066631f2535ca6b17dd34365b08b6916ee34345ab52039b4246161d183b122d70a9c2f744cf832e133c8b5920d230a266c4ca90cb238d45c60ca917122b2264c50289f9240627ea8c5c1952315483626790b8a31715cc3db915913ba263c8c589e2a417430c87652098fca1fd2903ca3f168e2d3c5a19203842a3432900c19516462ca48b589b8a3ff0d044e151b5a36a19728fec3cb0bf919762e886730cb9192e3258712a3f708cc2f751f98eaa20dc6bf51518eaa1b6c41b903894d729ac8a88bdca3e72abc8a88c68a3e3215438a51ef832a2db48b589caa3b70f0c8ecc24f0bdd46968d28bd0a3932cb48e2c33d16ed4706558811f18a546d63d4880aa3671b3c3688b4ea35f19c43c851ad99120ccc5f74a5786ca0dcc52b4ced80ba33b28d5c32f17dd46a62fc84f6a34f085467f51a5866631428d1c36506e6296a8d0c723105e35fa8cfca4b06d22c728cac33717f52e6e32c865f1735464e1b9836b14d5429e8538b1306d228ea8c7d18f06e60dac531518f947e0dbc591518d94920dbc596518b823e42e28c4c53718610b1e11c82c70535461608f82151dfd45f6080814aa2e305ec502853913f145ae2a39158a2ab19cc5d250cb8ce6432a875c36506e6294285cceff1e2e16d478f4a7386ca29ca77ec36506e60dac52749af86662aba0ebc6d106e6047c0eb45b78cb2292a267c52d1dfa16c42db89af099e3c0277ecefd1ff216cc7c750a786de0d8c51c50a396360da45244f1996f245ac5bb4efd899e3c642d98efc9b2b161c6ca508b8dba42e24b8d12912e112ce23e84b29a23156c68847bd83fe1ef2837c48f22a937c61b490ea9a6b0fcc8374ce9a146429a0fdc66f19d106d60fd81b49003037c40047c181e24802232c2b70f810e6623283989a53081c3434d279aa636ea690c58d1be1054602e81509a3f003c84547b18102021469490a11a4e020c69091e51a3e1ec469a86c10d7245c28a6c6ff038200bc89580d31b420814002514586ca45f2825c20722993f6630391449faf15648254e519fb23f5c1f38e50a3031acc2c0517d8102020c4eb51718bf618a421f516f892e16e28b5cb9b0cb145a617b8324a2cb1b2c194516381d602aa8b0c20d0b5136761158d9ca2b7014c0a54f6595e2199c6274ebd86e60dd45634d199d7a34647b24de79c56379c70589371bf145667708e0b02de37e26f6c58309d905ee770817b030637b28abc0f10b9545561f69114a11b1bac2eb861e8f7742343dd515381da0b9a84ec361054e1ee23d6d08d1cf61eb4740508da13a42328a8c11f12b92be628b8af8812f037c2358096a29f1b341d38dd38bbe00ca27bc6d71ba61c4a20ec3a109ed0e661cc8433083920ae305882a8b3b08e42ce514d821e43f2343c4830b511a1634280d50d0d451635d86c10d8e08ec8a0c2c104bd44f602880a4a27714d429d8541188d44e6025871aa26b44d448f8539123144d62a2853312690eb605e8015075a0292899c58d03d544c62c484f0a25f0f8473c512d897a134267fccff0b79449e2e085a4a243170c384511f84a617ba10cc0dd0431425e84b83cca23b132c3664ebd83a2071c75e4dbb80ca01a46dd8522a1af15cc2c590d6a22b44541fc83ff201d44567f684051fe54426884840307fa3fb2884cfef07f2402a196c6ed0659441e2c58c9ca137009400a8583213544162f490f38d8e13c286bc4c109e143567128e2907c2389a85fc3e11c1141be1f5906ea177008400a814b0aca050a394c5d70bd11276394849ca17319c42fe50b787de0fec72e50a7a14e3fbc2038ff2a14f0ff41ff9014a1470f9c1f983f1200142761f883ed07e64092688c6ed1a21426e2c283c6a12b39bc1f18e66806b00d41ef4e739ce610e46f24f8d9f1a0fb47c7508da11a100c2029014a11b402c203900ea0df0f9473050098bae17aa7c9c6c70d76149a3e4c6490bae17ba313c0810f91188e31386bb0c453d7e2c48c9c9e9707c47ac4ec59e963d7c0e68ec49e9707440e38eb8997f13042c48cbe9e0f1b5c3894df1814611826f7c1f71a0925c6065802120be06f24a1c14b032924a64948df11baa07246f749299252376c0e68e129253) (q (ReplayFast.packedGroup 6 0x428413b841114fe18ac35481a913ae1e5c3cd88310ee627342c0857f189e12e435784bf0b2a30c462186ab1b6640e438ec52d1aed1aae2ae86e50a411aa65d98b8d023e1aa45da8ca5174e161482786b90d8218a438e8cfd086a051c0c985c68d53334c5d686710d6a2e9c2c2904f1b2e1b0421a91db20e50d4e100809700de1dfc8508c7b06a60cdc63e435399a631d433883351426438486e856918ae31bc1e58597203509062e886dd2369061e2e886dd0ce61e9c32e4097840209dc208806f012e2c545a28a3f16962d340d4865f030e1aa4355865b0fd616020c3c83f19761f948c04097840201bc16390a104ee104436883531e3248ec0c38aa3246e422c04b85850bae17bc119829b0596332431441878da248ec78c8b1b16c248840d485850e12453413c4097897a1b441da8097149609045264097897a1b4404b81870483197c42287d30a9213420c3c4bd163a06a42a490c4812f1b4458f8b790352197c82c89cc80df0afc16390a108620a7414d801b005a00c41208233029636842f780c301a61284242844b089a41cc16d8709071607b420a843522ba2c2c0c381af00de00fc04b4a7f86aa0a6c06a8da10762491a1a9c6d1058e428413b841106a629fc91d8aa321161b8c3218db6a1171b445cd8b71163a19740d4880f0ee62732551cb9b16c529fe323835513cf0afc14d4355848208cc2f5435396362d8452489e703521fbc3c2835306aa1b9c1bb82eb0649279e58d8b61149206a44e64701a3961c2226ac29b00623682100c27708221bfc10084d513ce1c048278a9b06e629fc5414a9b968a48945a547018dfe2a6c55183370e013e5625e854524360c143f447018dfe2a8c918904f0e0130ee523836f165527468d68a428e031c0432c86d7101620c43e98c3b0bae3e5425e854913a13e565ae8545189318e46bf4c3b8cb2202c4188c3b03f647c45b34c3b96ba2d7c2a2923e95472a8c1b98aaf2116413c5524aa396ee3e548278b6c95371bfc61d8c4906e62a6c25e8549060a1fa490d904f15453126827923498772de41b98ab093cf0a3410084d5051e1bfc13b841124661b4c91e8c491b662e6c61d89e7209e310a6d9cb9b18a131267c890a10822314c624904f1889312636b8c3d189e09dc62485950a9e4904417882d0fce4124654871703420ddc6d952419afe18ac846523da466080426a8337247921d643a8aa0a47f18b46c7523d8da61bfc13b8411247a2e6c63e8aaf097a047c92084d30f9e1f9490d923ea483150c91fd04f191148f637f841118fe2ac408f86b5209e322a8f8c6dd0ce619746c2874b06ee47c26c2c4bd0ba21b7432e880b101e1ea43b982eb1b0a2732919c20109aa09dc20891b324662d2c5cd8b4ca477292c5cd8a48a467104413b820109aa46cc78c86ff2466413c91b52398c7240e291bcb9b246b2dac5b185450b2a486c25e87e90fce20c43e987f71afe13441fb85b8a467104413b91b31e321bfc918d04f244148be418862b1afd48b6338862d21f5489e19392238406041c0de52218dae2d845ba91bd90ea2da278ccb7916ee197c78c41cf897a202c40787d30ee6073a866c37306d629ba865ca4d06de2cc27c8c4850d1529fe7c88a7e860b1f4c18284d2a11707ec54e4ca5a43612f42a28ca4839f27340e784d29f2b07ec5b24f1d86ee36160d0835c99a7190c2eb910897c7190c3944a9f893233fa3dbc52d19a5135637f870908961614901848508f2030c10090a104ee104491587b709aa1b4c54f8be319031b4c62481fb17360dcc53e4c499856312c61e86dd0cba16546c24a9fa45609dc54f862b10652a7e3698c491bce320432c8b9b1016203c3a583730ee6215454f8a95139a1e442e886dd097a06841bb87a905d60d72640cde718e2320c55184bd0ba21b7432e811f0f4f202c3e987a709ae134c1f185fc989317fc32f86590cde32022ffc5ff1552488454d45ff823e17fc35ad21b097a1fa43e992228bff047c1b98c770a86174436e86730cba202c3c487d30f4e134c2ff86b504c20c2254bc5d11975135613b88330c5613549134833906617a226ac6d1152e31245b38b6b148a2d742e8865d0cbe2e6c25e880b101e20243e987a70ee6206484585810d2a0fa40e783e109a9312654b8c490cbe1964640c8091032126434a4c4996c648845b847b7a37a285c6278c4318761edc6244a179e3a32045508c6f190e19c408f8a1721ba317c6fec59b2195285e0a3807b142e01c46fe4f1d9e3a165490d84bd0fd21dcc3e988571f2a48a4553811f24453e567ca92229e3b31ec54c8c75023e126433890cd1e3a315c86e8146a37b2da45ba8b4b16c22dbc2ca921b237a48a2915c643218d48a636e86710e25489e5a29225969a07ec5a352238a86134a910d21b0fd619727cbcf97189d47ce07882e6a35b0dbc59351098dc6187a865c3cb20353e5e3388c489f2b2ab408f8c4e9f2329f40fd8a8497c731145f18a7e9bcf19bc3398c82985719bc3398c4a97df16542cb8c2a97c70dcc5cd4a978cde19cc5b847b78ce2165424c902a8403428413b841108620b6c90180c301a6118c250848519721614227844b0d4e0a9c3158647040217bc32086c70d76487c2b58be70f6e2a5c8188c47186e310461686730b362f6629e84f6952f2a5c2a1854f24212a5e5ec821517c635fc41787e71012) (ReplayFast.packedGroup 6 0x198c41f873f118e31e435a8c848e3b2c2435a8b0489ab10b444a81c508971bc41c4c42d005e034c8c28388839f1bfc0e784d5038a01bc38e87091d7a111c225864711e62f8c04bd1e9012d1c7637f81cf09aa071403788450da24284208883f0e7e225465c8da1088e1214479871c908b198c56388950c8e1c246d08447090a1a9a38ec8d9118e2dca26ac42d175a0714378842d005e121406986d1214210445cb86f1090a11e426a88f321951356378842d112a12148508411107e135439f8b3a89ab10b401780310de2121423c80d308220e2413b84d511e61c745b941cf838a073c5d7806f082221141ba8ba8908b073c5d781c500de2ecc36888451062225465c8da1088e12145cd86a6976710443318ba9912a32e46d08585088e12145d48abf0d4e1fa42a2922e975f10b45d6c2db11292ea655e921b157d073e0e281cf00de2e8644a89d1919636820e7c4112142071437880d3090a10b40178b971742274446c8c3b118e15240e74ba1885a0e8c1d886d1108a20c42f48b9b8c5615246bf4b3b918e236459d4b978da2198459b88d9167647c413b8388971f0bdc67383810dce16741924b8d8b2e1c4a5bfc6e706492c5e2e8867323f92c2e2f885eb078632b257bc809118d24763318721123a18ac32091a115552aa610b8cfe954f1dd43b287550dbe12ec2cb8fba95470bdc54bc6eb06512a0e2b086e50df529fe323904694e71b4468d4a6b8e7e231a50bcce7070225524ebc335134d26063398b7292c3129435349558b3a45a24a8c48f125719ac3534927809e02b2490c3af1b4524763a588c691e7191c35348d98c82423244ac031003a2252465c0d501860b82463c5d10ce6195245ec6630cc22ada451c37506de2ad244fc2f707020d7244ac3b10746447a447c3c70bdd221602780a690230cdc5f9479b8ce62caa3ccccc3243a35da3bfc6bb0bd11d7e7788f0303923a9a38ec5d70c8217ac2f4824f0746423c21445ff8bae19042f544d58cc22a5a267ccd709b1113e374861e860b1bfc17b8cf883af165c6b04097890a1a3a037c06f03ae01bc16d8cb90b0a111c225844f055e093c667837704920c14850808d0822068c2ff84250d4e00cc320864705fe02c41b0917d020e13542b58097231629ac2679171188230dc4eb8c2c812f025c900833d23dd17fe04684850345135685089ae871306f440841d785ee061e1c4835a812f2d149038b2280df025c037820109aa1c7487e87b120bd01be04b81d709aa44ac3d8904f03ae29fc037877f2142025c3cc82c704ee104445e875f0f36061c2ff479b8da6020445188850cbe29ca3ccc08100fe0d4c46a889f124e23cc5cb8af722891d7e1b983651109075e0eb843f8b0a32e20ebc1d7088e32e20ebc1d72142025c4b08cb8868f0ebc087908f1b41075e2088097068e0d6465c88bd051a3e44225844f0f36428413b875f12a2231c1ac82770822075c21f85d722d5075e369808100fe075a3afc8bd0da6020403f922b087e232c3cc81d78ebe197c33681d71dbe22542ca888e919722f450b8926918f24ac49081fb123922f646388d5119607ec46c4799990224823afcd8512a90d1e1a3917d0f360d64850809700fe09dc20882db1972112c90180d3090a06f422486a7020e0a9c32086470bde41cc21f86bb243e15ac3cc91950ebe133c8b88920899f15ac26790308f33231c8d9879923e222f24b0c08100fe113c2258eb91d760f8475b495192c2254444f89271302047c652479b817e1e6a52cc47909692956374862894a708547cd4a138b1232e24ebc6731bf91e663cc8b2c939b166c2bd48758dbe166c8bb480f9b4211e4230480ba32646323cdc1bd018600bc6d0479996d2292410a8d0c868f006400e81bd01a6368204bc0970b1a028c1a384d50e3a43f40f3479786ca2dfa38ec02d005e0a6c06a8da089ab034406984d48d530cbc5fd465d8fce32ca32cc32f17f9171625285c88b6f0ccc19c89dc860b00941824581898e00ca1a3c201012d0c160678da08403163465c4097a14209dc2088201058e1dfc04b8353068e43ac1b9836514aa0c142e785d114b2334c3148a5f0d723e548278a56860b12f41b283730e06196c405880f0ee615ec90d859b14ae294c828871d06090d1e1a9877f04ee10442c0806f233e29fc31585c5147e28e42db866f03f6203c5228773209e27341a38d568b8b1c0c13b841106d22c5432c866f03f620240e78b19103214b42c285c5091e1a522c0cb1706d2290a1a9d1a32145025e100877f058e428413b8411012e1b4c03783530bfe29fc0c38b9b0da62a1452e84bd05da090455485d70dd618a20c3c6d3173618ac35481870352275c3cb87990f3620c43a58773139a160462984b9097e35fc32e8c330a5a312c3d3c6e90a41061e5db8b8f023e32945d481870bae18a4355c6b9209d061e31581868d5318ac66981870352275c3cc879b0e961dcc4e6865d1895061e5c78baf097a047c0c345ff8efe428413b841114fe17fc35486d317351aa619b8c7e8bff18ac3698cd317361b4c5d08c3d18ee17fc176824118e212e425d86ab18b10d4e100809700de1dfc16390a108220d4c3548aad14fe1e9c5578875209e1ae436086290c9121d636b88748f4f2a0c6698aa70ce237f454790dd028e471c4ce86b50a962a842ae8f228d5301bc369877f058e)))) (q (q (ReplayFast.packedGroup 6 0xdb45634f658a964312579cf650cbe198c579514ba14214828a2c49906e2339289dc6d318fa2c1463c83711a1d447e36485db175944662a78bcca1d731cc25e8c46a18f431c5b68543169d431e2a78549168d05ee0bd9158a18b286c2a18a04a02f32246318c85079619cc80b50ad8ad6311c9088c509a57021c04680bb019234aa1afc4bb14e5007e044801f06bd428e85685430a9e428a75cc02d09963ae2861d0ad0a86153c502913b186942b686185492159430e616853d188d42b62988c62a14714dc61a508b82ce0c8a820c58b0266159c27686bd1ad940c62ca8b608cbb475c2c9865ca0372adc1b68b20a01b2af41b68b268aff16e4904857ea00b154429b89be96a3165c2ca8b509ffb2b0c1b68b2c8cb7105c32d4ff9857e3f9e07482e49f7718e45ba4f958cde13da78ec66916790d7e1ae835f01160bf278cc5550a7a28223ebc0c30b490bfe3eb8c7285fb0bf417f80329e07022404381e89dbf176c121480f901e117a75dc2bf05290e261b583889d731bfc17e85db0d991f5e3698c8b183e2c2420b8371092a1f5c6c64ea9882e07ea63ac58b18e937f631590c695cf164c32e904095cb2b9433086630cbe2b9a6d9c05d2295368e1e48cd29553154455447df8a6e1f7a675c4930a9e16e23c8c5d10ce633ac3c84cd799ae198c32f8b109b0b3614330866315d136165878669184d35ce32186fa9aaf165c29c8ea91e0d346e09981ea98272c0c3348c129a1b165c5eb4cffa3861c5267ec38122d132a62ed85d71b552e6e23f84b48e97189431086b389120f5a32dc83f0fca1c843a58595195235cc0d086b30d5e196c8bb82771735273625f89cc92ab0bdc4aa4c758ace31d2667c54f199d335e6488667161d333e31c91a0984b1ee42f74b0d8dfe00cc17e914e95cb2b946128669161933361c0839299770e8c2164cad8dba19c42cb8ccc95cb19943338ae49957068444f4ca586e24682640c52d09dd31ee02680a498ef3fe480683e71cf131d609984f29133412444c4c6f867226c20e9c21303a52ea637f8ba8977f0dc456d438986e22b62037c06f0712284e2c58cb88713284c3788389177d312e1b88a3692ab25541ad4c3d86d60dc456e4c338dd6177c3664bfd809a2f9e07480a497cb166c2ca8c62977f284c44a842c97431b1c35e8ba0977b2cac1b68ac097672afc1b68b28975b0d841ae82c905292ea617b8d8a9743096c3144a3d8d9e28f25cdc37706bd284e509806e967710041fd83ef1fd924762b28caa91e7175c32085e8918f1ba4366444b918e32121d8c6eb229d01be037844b076224744798c50923b112c037833716951c7678e90e887631c74216889500de112c21683b1075e2d2c16d8bd106662604628444b889623cc38e891d0895260637f82f70dce1b32225c06f0822112c65c8baf05b6161459d8aa1066e30fc57a8c4713023132535ca6b05292a865a28ab9168e2d244c0c6630b2a228a225c06f08222a842258bcb179a16544c0871d16762b545e786631145260685084110de22ee4242866111b2228c5e7444b954201bc4c0844b08222cec1998c3f188e31342ca871d1146198c57a4b3ba142175c32088d90bd212141dd8da08897428420886f1085a121444a88d908960ccc61f8c47180a31342ca866111452bde8568d7e93032604550c44b174126060378b45168e4284208859515421c7444a8ab91b42198c24289809543428420886f116661214330898191b22d24451c8c722322e5a325c4bb18b510fe4518a2506da28ea0e7c36b06e60dc4514409b8b1a026a037c1cf00de23ca0e7c43f0c96073c2088981112a368421684a1090a08043538aa115322abc3158fe694d7176c8fd49518e2625442dc49818c96104438e86f108f2121435382db0c562f9c8e4464b8c962604479c8951b4210b425088f29303192c037ccb900de2476378847911e71214479406f8b1a01ba325c64b087f112c44a843f0859112e65c85870b0a112a26ac47909a9192e0e786d10822260444a8da1085a12842428cb90d4e16343158a6b0c9628dc55283710a862472325c6d115ee192c51883710a92247257bc6d1152a28bc2a28371123929ae5218a4d1fce29124c0c2db0da24284208898115ee2cec5f9836b0e3a1bc460f84850cc2236441f8a6b19092cee36890a108221c74378842d08f212141d188d9167612f490d85950ee6215c5cb8bf718460dac82e4b978ce61b743894b3b98f2305c33983b709263ff257bcb3b2142104438e86f1085a12141d888d919be18ac5cb86610a9235fc199882f15ee2fb25cbc333177d2cee85084110a8a192c38e86f1085a12141d888d919be18ac6bf882f10122cec3308333118e2f9259dc3331779260685084110e3a1bc4216848507620e8c46c8cdf0c56430c59d8b6516da2d044c08595076e401259dd20d0a8a3f9c6bf8b3716be20bc3308af6908b12f4539471d840201ba35bc3b714e5192e25e86d70da2486c2ca8ca50e3a1dcc18188570c961ada38ec6d124363e5482c46b586da1c92223c32f17d5073e8508411039e111c44a8da1085a128424288d911e610fc38e811f066e1ad238ecb6116ee2da45b785432416486a35acc7d0d6a322226ac4a50de1111e0e2806f0895073e0e78373023e071436890a108221354037843f066e225465c8da1088e121446c88f30e3a) (q (ReplayFast.packedGroup 6 0xb84160803520bd49de37687ba9aab35542f5527585e60bd40194d75877a35d2934c2f924d1489603380cd2449114e0288452a4e72c242a18af4a4e3142c366526f82b6065a4d5c9ab1ec949b658485951609431615690c49fd740cc7f58711205d49a617d8032a4c3383c27e8e6ea3ab0b3c12f50f9a1f200128aac1db033d43160518cbb00a2028c930820f010e455486283bd23aa325489484351aea3ecc19b833d0f3535d609f8d74a3ab43148aa858b041e4754934813f1f6620442a7926b88561c228eac58b09ce4752934c58b23a943168aa80510146083c1e38031218a0b54933c25f24cb00d4384523d8b2e316a508cbef14214316051858703c20c4c7d98337067a48ea7b2cf65218a15446235155a2aa162c09991d58e1200148ea81e4a2ab0b5402880a3041e0f1c018825f006a3254384805101460f1c1d283a1041e07840cf81950ad6143c8c94d759aea0c4417980328f371e6c5964ba7a2aa2e9a5d8cbb50ce62ec2408c8112479498e0838194a4c31a842f586c10bb2213c1e3525f8dda132417d86cca4bb12fc2cd90e4a4b7162c8228033025613b292cd0c70666446261bcc3717e5495e863832f2231494e9298bd49ab3028c6ac524f82c20c8a921c6cb0649464e2ba8cc50ad5446688c8bd50a862fca88cc549223130de9279242942330b42cd8c369413464c508859b14113ff62a18ffca4ab01541e3814905de0e9a7d9cfb3065e0cd44f55253865e2d3a928cb9117462e1c61e8baaa49f2fac2ca8bf2a4971b9c925524d8206041436646e38c861b8c312524b85f60c92924c58d08bd491e87e81e2a48b18d44ad5243978e2fac61e8bd4a483165491fcc3f2442305a408c32f102148f65b6833d165148862499220a4772ca45938b2119562c8a912c06501960e2c1915221876e150c7fb4f45a44a48827a0cf450a963d0291bd083129e10943bb49ab8a9215544d552358a92155450052338a9215544fc49ad8a7a15544d64c318a9214f461852318a7a2f22917c62b0df948962a5853114194886618853f14013d1661a853f14093d062988a0e9c0b3d1470283ed1e81487e37f8c9503b9319636e8c649f672cc419d89ca8d531aa45bb4fab8d7e1be27d4cfa91f5619447d9521d87420f6a81dc6df2075486e3758620a42b12f425d8bd6883f19bc20f8d7ea3fb19b48fe5213818642f280dd01b107d1c4e36f91f10e2548462c88d86a37f1b7c2cd84bf237e1c4a906c0c30b59482e2b486f8894f12f425f8c34893f129c24f80d68eb7162c27640f781ee1d6a903c33f116d480e37486cd1ba717746e9503b8fb6412425f859b0a021c5c0a7903aa40314f45a951fb877213c28f8d1b90a011c7625e882f105a1f9c824871d0af947be86989c6a397053c19147818f0220b28e4c6ed21dd0f261e4861e9abb357440b4bb38dbe12fc2cd91bf0e2d273620b89cc87130e245d951c78b363022899c09f226546d60d081e492e725cc38b51ad80860dc45a851a3876a117a763cec70b7546562ca859718b1010e2ca8042a32716542cb8a069a1b1654686518d8aa216e23f5c4851242368232ac7eb0ca9462e01884caa30b14b42694ff58a4a149c24385a89daf0edc7fb8ff5086e3b5a21ec495087945c60f281e7009a052275cc0311d711ee63dc85e8a277257457e46b58cc61ad288fc4c720c541661a089da971f2cdc2dc49518fee21444a84b3389061bc217fc4c70d990a4623c86f083bb080459982ff05e2284c37f8709052207741874809989a19046294791901241243c84b33971e416254dcb33168a2d2c20b8a9aa1b340c459e8c3d16c1416645d864705c5413608990e2865b4164196501b8fca15f2806c5310a9628227fec5370aa227e278ec13b04a20c4265ac543196a42aa3b9c5430ee532ce37b86fd0dca15b2655c595187b0edc249854321b244b24a8c6df0b2e2542612c59724512cde3ba88209553124c554473d8e7a205a56fc6710d2d0a46148836095430edc85548bd8bae17b23b9c4bd076e124c3b9912d082e1f448188cb28f73015c1294773876e124c268843d0e7f1d1c3ea457f897a105c2a183b72425112e22586690cc22bc2225cc010cc62b7a17fca1305fe431c17b8201089615fc8d9873f0ee633348064773a3661cfc3b987e91a4a068444f8ffd2036105c90d4773a3661cfc3e9912d199a0edc80d473f8cb60bdc37f87250e461dcc41787b90e7e2d923dcc65b1a4a21140d083b5223e309239fcb37076e43b4539917116bd196e45e8f1d158515fe59c8b5d16d2306c20b83b7108a48546558bb28897284c5998b4516962d1c20b859509262a6c55087b90afd0bfe100833705fd0cb625e857c85ff3334509865b1b0a1b4c17b8c3d05fe112c2ce832d05232eb400d803105220f1c535432d8e4a1dcc3aa82f703420d646928c1717d6124c1db8aa92156285462d81610659112e6c286d30e4a1dcc17b86ff06c20d6c0d083771a4a305c89d83b70a8633dc25c8a7285ff3614369883f0e7e1c943b98a13183e43ac6398c89082e0edc826844b05fe1ee60d086410f71196e6c286d3187e311c6288af5180a0dc432d5181803600c41e3517d8a321b328b8c4b919ed1ee688f87b90bd533de2eb8cf69827304c8b5c6610cc62b82692c4bd1a49306e60d86610cc62b8a60dcc1b0cd22c1a8aecc3d1662) (ReplayFast.packedGroup 6 0x431204fcc65103e3614678834f013e1ac240fcd7f21f620b482490e90b2a2d7c6098ca516011dce9398c89175605768758c1f190a31cc13e82ed02b91ad61b8836515991ac65a78b410ee62d920f0c5ff0b1a17ac2f885d921520b5c1e381e10d1d127600d8031111d11be2c685eb0be21a9c2ec90a901e212bc1e381e181a60154923409f974631f41b2881e8073021c04f803908de07842c38c95093a1b14894804f049a46dc35a8d8720e215c42d0859f217911be2c5813f0e121b0c36284f11e3a0c441df824d05d107862378039013e083c0f0824b049a013c35887090d8a089414c91b7050215d42158f65135648d413e818913a615144e746b1810e16341d680a9017e484a0f0c03903c2127638486c5061907860f0831288df00e41788cb903c20c3a138cc47076e307a01cc09f00720b6c90f424188de21620aec417048100e601c815d013e162c38486c10bde0144456929482bb027c01c858b0e12083c07491ed0502020c0278691044a0b6c12980a9006208c4146843104e200d40d2805f056642246d08d1f03de10540358463243100e604f820f252217fc01c85870b1a0b6c1c9837701d2344c05485ef0be2006c00e86c91fb218ac35286a1053210b493691e302ba431c19b8f6482bb31940ae849d247e0d3e6c28cf10b2a49441b391770d621b741a78c8c893b32244128fa882bb43ec6bf882d209243a419b8b5f23fd00e694885ff013e083c34887090d8217bc2f5805119c200141ef80e9010a05742d782db0d6a02a488b82d70d4200d420a806b08620a0421a803904be0c6c15b828d043645ec02e849c82bb338400286b90d86083c0ae842b214600d418d83851fe9057667083df010a001436286c30ad615d40ae84f502d2449411282db034a079422991170d4207bc0c7806b050210d401c821b056e3412948c09f009e4a442c69294a523013c04f820f0e124a4416d82530d6a00c41188d870eee00d2948c09f009e4a4494ac0e905b602a2948c709009e083c0518253005a08c414692910856428c36291c922e14a46362926d8ad647242ba42c985920a6a862c367157d33c65748b0515ea49b461e48259612091c5b643878dae28f2142c65105090a36018802d21fa449406981b99b42001204fd0c5013e162c0dc813f03bf13c40edc6cb061d06e604f90c511e6021c678921f0132027417b81db0bde077c35d85d90bb6345c14681b91049076e17b809d0b16021c8f6824906c20d6c0ed838709e2342435e904500ca0ca2678c09f0b1643140438cf1244a4a4427886c70bde013c2788d5309e61af436584c5208a1594118929386520c941048166a52304cc8774cf1813e43bc099809f0b16431427884c503ca162c10781db21fa13c42798203098206542b9481f85da0d3a04fc09f0dfe33c4178881f061d316e38b91b117ca316a88fcd8924ee447a678c09f0dfe3254949921e83bf0d840ef8cb8813f4314479820f252a027c9488c950d8a3c7435a8415050633c41fa842a99e30a0c20a8d8719e24a6e1f08286a523027c94a820f252214b494d8fb325431524942529b8b0e17340cf812f0d694a4604f90c5252217bc3608c94a5234314479809f0b0e4a5402782530d6a00c42ed85e90c5617242e6859119c63ecc2af920d01521ddc22c520d817e4832451cd5b0cc6228c8d9c32f16e5356e1978ac699c70cf43cd4b0398ca2f1c5f58b3117022fdc5ea83b705da1b7425e8d5a96032c0c3398b0098cb1b4c8d94b998dbe319207bc2b501ed1ad62528ce2813f4314043929b013e495c35a8cdc813f4a6c94a90c5010e027c66e804f24f644a41d687088d6b438c9129290813f489494d9295218a23cc1078087173217bc2f886c90d76176c315829921de498c91d86b5013e097c166803302b60c9a931c1612392330489dc2cd04bd43be7d98bb1867a26e619b834113712e66912881125364a5486288f3041e021c027825323da49a401685db046217a431590ef0d6a1bb48e486cd0aea10aa35ac8110ad6168c35a8d0d0f363f7c56e92a10d511ad62b58811067a3ecc92984a70d6a0ddc1bc832324c62e645d8814f0e2543be35e84cb21de0c947d98377067a0cdc3cd8b5f21f51ad619e92530d521ad4089819e8d6b1b44269913b0eaa1ad207bc34b01ed4a9e168868ea54b1f6c84952a3890e0f62950c27d17014a7e27e8deea53b14b429190a28657439c177832a9b130bbc6c4529b80624a5400e90c50bb217bc129929b2232439c19e8f64a53700c400e82e904a6083c8738575253310ac82f432b86560c8a94ad0c5253232543609294a53343146e492928c970f9473544a7894e192a94bc4a70c9630fa94ac2ad0bdd4a4e051923a8f3713dc19b879aa47720449498c37a4760cdc61b5293867a15fe92986a9065e2d042bf8b6496bf40c42ca867316bd06e62c5908f025606e40f251e383c2067a862d0c50bfe1904156845323c54a460949062a4f7418c93a927a904b0c944128328a3d31bac93486cca3c747a48f152639756165c5cc415d8ad615d40ae812324c6044278cc54f1e314a3e5ad928d865e2f82945cd7f105e1f4494284d109764a2619e9287866e2c92942c337067a2c8a941cbd506f22e42940c32924ff042c366527d818202fc1c5527b82520c3a93cd01920da40a2862c20f218a014407480a9089a))) (q (ReplayFast.packedGroup 6 0x80416a85ff049e092432086eb1b7223cc1dd858d15fe1bfc17b8ae119ee00cc087810503d10b561008641013e00942ff824f11e600e41e38caf060a15e45754201807211bc2c682011596027c237820124ae1ac401c80250b1a0b541aa82af049202c444a8aff24910d561aa829a8d6300e4012858d0d4a1c248308d591a421f0c40088e7232610aa100c20108df027c877802500722c0c358846f0e0209240588d1524ca225692b90ef0f86200444a856b24d52c0e04f8c9924752bfe2c68aeb851a1c22566c05502912b2e2528c95051a41e24dcc2fb21f922563cc86cb24c5200669481e68f372f9491e8c728e03325448581e70f72048c4a580d30de20012237c2af08de1c041aa82348e030abc04585e1093a1c023a9c5db09391a0e05e80cf095d135626383b288df0abc2f782d50bb60a6a17fc6ed05fd0cae091806c846b0abc16a829a804b009404f823510022bfa11ac025046a00e419583bf08be22541df880e865700e404f8235004a0cac68d8fb28763165c3f1432b8656204464c8bb1026615942e381e3209613b2195c33d1372434c2a7863f114635fc24988370eea16e42cb9286804b08d404f8039065623cc23784d50d061d4c2ff88f300ae190485483c7195e00ac01282ef061e46dc566919b1eca10ac1d84683867a00e404f832b08de135447982350d061d4e1dd81dd0ea51a0e04f8039065611bc26a91190bfe23cc02b864121520f1c657802b004a439c17783b10aea129e03c842a88df17fc47980570bae1904253885902ba094c375825b0776008c0148329064a1894310874b02ca146c3418b0d07150cae11a809f007211bc26a832b15d62b2c3cd4aeba1ce3d924e8c25124f50cae01c809f08de13541958039013e11bc4e884d59932325436291291e3a0c3c18681290496148c00284d516be207c83c49d188de08d4873879ba1c615d48cd926a8ea74894414824b05de3c74575457f8d8a1c22237c235013e00e4632857f0a5a495c64c92a122ba3ecc92985cd0b8e1294255846f19c214c45f0446f82c216840ce846f20e515fe04f80390afe1d4c252908320f20eec4e847538afe326404f8c65046a43bc3cd915d24a61aa46c28b031ab62e7c652855f186e173420b848f0ea52c0e5fb85d116051e6e942833d0c7e1e6c4518d7f0b2220d42e48743091e1c241db800f081d33866ad8b9f0cd232963928755065e2a845ad4b9f865e2d023a9cc650cd21c943a983b71b192b8e247910e91470cdc590457f813e08d401c8811173e15fc0ee8c370d52494c8ae859515c6356c45186630822468c4224ae395ba198c5714c37888e2d922bfc09f173e20442bf8c36973f027c19e8bd7102216545cf4c5b84a6304e11891c897af0cdc5934ba7867a2f5a5cfc63f19c52bae0f581e702522baa5cec2ef19f10a8e13e82a297130d8c5594b838a9248c25afc8cb0de12c061db8b2095ff08d409f8f0316022bb457f4b0189e21b1c57684f10bde13148314aff878a49ec6ba4aed877a130c27847bb8dd21eea575c08900652b8e5fd8bd517ee2e045cb86d106ce45ca570c08901160d82566d1b70ae9207e046881e959704c40f549ab88fa16aa4d2c0bb018e0b82447c5d91595200605e80cd05c10a5e15f82968f731c248e781e6894f23cc3dc85fe86570cf488c42f58406059a11ac58d0b161c1c04f8039046a148c253880110760bd487181290656345447986eb24a90bd68db813105ea491a41dc0d123b9200641484a68f73015c57583c68d63027c2bcc5872475148e93e883a894f162c04f85870b1a48ea237c019025e491a11ac58703b9027e01c809f0b0e08d204fc039013e162c11a42998082200204fc039013e08d611a8708846708cc14c423583ce07ac8cc839282bb1b2411a87b8813f0b6c291858d02ba027c2378f651356152425383670d9e091491a844b04fa4152253c54f171111be04f90a30a5a05741a7c0b104e305840ce409f8a461634383815d0072027c1258251111e15d403c839306ee15e416b90e302260c2c094838508de09c46578cf704be2b346578cf707260e141bb8251078e0e841d3802b004a0c7c85e87ad0d46129a138c5750c82179c35289a5069e09c40388e62869f33c491f92410d620d3a237c24b06ee09442374acd8bd21aec2ec8ca90652423c0b385a91aed11be03c857508de32bc67b825f0c7e274e740877384ce3f3a237c62b0c82179c35086a51afe43ec416904921d211bc60d8773174d20961d087ac88df1654609846f104a0d9c1c349a58aea286c502922113ed223e8db813105ea223a4a5c20521f9027e291858d02ba21644a58011025e094c01885db078e23cc2f4862b07260ddc04f494b82ba21642918039111f078c87e82050725216601689a48a470b6c0ee44a788f611f42918b99215a129c80b84d31296316a412caed24422b820aec03902ba32e438486c10bde0a3689481e703d60224146810123320154002881f874600ca0aec82902b91dce3678d7f234220bc3e8836715de2b8c3e68afe8d631b446c1925104fa3142237cb83173e2e742498673204d078621685d9074617ba0aec58d00720b6c2ff839306ee07740ae862b03c211ba0aecc65013e431c0ae83370ee5057619b834f0a8630fa04fcc65013e306c3588c8917562c240ae8b6c8d6343ec8d08ba70d6a) (q (ReplayFast.packedGroup 6 0x3bb201fcee903923bd2001d0c5007e139c090809300050256168868a812705cc0c281891c15000e090803f221e0374862838d0b5e088c3b6876b226e45e404981030b06139c2e680f10b8e11f414f84b10862025400187090856479c10d828709f6054a14fc5cd0d4a1c24215828707de05f2103d1171341040e2c1803f09ce171c04782068127160c01f84e70b9a171c23e84e1011e01a41d0909920d610742d080931a461d140f340938126003c1d08583007e139c2e685c708fa4264270906b00aa443c2eb86cd249a01a4266814310ba49d2049c03f09ce443c09090c50126348c0ce885c8127160c01f84e70b8e173420e85a109ea41ac1d0847d213201a41c685af221e0374111876b22f21db489b812109c243143a2809301e6040c14f81f102a50a7e10d8d3c8127023c0f3841d074211f484c806900aa0374019829f03e2024a14fc3a100d20154019906b08fa426410d914f033a367a049c4f502a6000c07c809321d2147411b8e19053e38523a2c05502022c3487e42078256079c10390ff0e11133601f84e7024243140ce4121807e43142c184e70b9a24942138005063600d201fcf1b02fe0374862910f011e242c78d803f099a16bc1c69119219e088c4d0876d0e8a0cdc09051198ac6438278dd0c50b06432a788cf1b07da3c4288bc3371315443e2c181c5218a072438490e9a29a0692867c565033d433631f8a3ca19707b43844f4f82fe3b847a74eb58106020475a50c581da4312385c1f10e16460a862c5832272159488085cca15b270c2cb89bea13f0b0417342f5820e0bd2844c047213d0ea624083a900f941861778053061d412e7ec8d150bdd409e312926923913f1e12d82529f8749d40198125061d18962ee83d30c493d4625d853323f2134a609c2ef1826498a669c13f21c5259e40c86968e3f162423045fd8e3e17f249ad04509d5247e3a4885491db19bc36b839306ee26a447648b78eee452a441c057103d147628e8517047d06c60778063041a06c23f9c1ff0fe51e563e887b48aa7220c3ca855310da00e419b891f0a5a1cbc45b491f80ce019466948b78b2e01a403391b10e66214c31588310c4a43b446648838f2a0cdc46047958f2a24c44a247958072165c2a9879502d221c42b9479590da00e40338065110622dc089891f10e2237c191832906ee0bdc8d8895d11ee2144496879502660d4445281a912ad22de441806500c60652441c9350071154e06780cb0b5621b401c806500c6220c0cd8553116e259c49ac87d126a21c24b3c53b22b122de37c89448aa70194031819b116e21a42a99158916f0194031819b00ce14e48ac89351f8e099c7e6488380420054441814911670194031819c9107247c4388883118225140328063067206744344883923e21c406780cb0b5600e403280631f8e220c459819d10f922ce29d81771ea1220e19b8fc710e200e403288df0a723d4445988830266259a459c8c50072032c01081c5037a3e0c0d488b3113e294c45b4fbf8672481a4b1c06700ca0c8a464c1a923ad0d46176836506a121b64368337119121b601c86ed1182033c06585ab0b2e21b401c86ed1182165c06780cb0b56232429c806700ca018c4b18e4907e61ccc669c3770645259e0bb885e92c7258c37588cc92c717ec8d4495b87ce3fea48fc91f007124d62cb886891931bb4464486d80d2019c031886c919300e406780cb0b562324498c03910e2247e2cb859512612326034806700c625142cb86eb12ee0f2c436ce6d04ce3efa25bc54f096e43b2397c06700ca1a3636486bb065100e63468967120200e2346c0230d1a256c92286d9066e0d04464886d05de433c1879263123e044c49a913509761b8e39790388d1b0cdc30488c8807300e4464868d066e1b8c4b346098dd6371a01cc68d12c600e43048dc680731a342eb806900ce00e2371c5d700d2019c371468d92c6033c066868c92c7258c033806519a6259c19b8341119221b417790cf064647246e3913506ee1bac916895a99a701a4669887100d2019c032806312b619c48138e4d1e7e3f0c0bb84fd10da437449a502790e21644034806700ca018c13386e70652384473886cb09fa330c49a5017a1e617ba809c61b23a93f3e86690ca9b1b1b946c642418b22090221fc0a32491073e0e7843e9f671b9c9054db19b62000485080048caf198c32b4fa980ba44fa6f7c0811bdd3c7616c82d301ad36e602a90a9028936362ae86fa9b0701541e34d758aca37b26adc3690e451d8e25e811909a61d8c6f84d1f8aca171a682d1f70d4d33c62a4854f1885338e6718c910cca309a671c65f0cc230a2399c7331afd338615782d3053532961a083371379326606880d30d152f96043808d08bd192e6748e630c963a02423c7c3108e11625ccc1630a4e4a8c2924b5f82c60ca2581d02f20260fcc73f4affa4d249da575c15b0651113e1ea8681089d204e35e86bf0221007e044808b018a031c409801e959721fc484833111c5225619f833310c1039e07380a890df17641de85e890030e842f447018be217ac2ec83c68d63153c2aa886e8c331b2435d83268af31b5c5cc41e98c321b3204fc20d071500e63758624804b00e4012809f049a424418682f30469027e0f4858b013e00e468d90ee88df131487e42d584be0c8a100c5db049217aa0f4c0250072) (ReplayFast.packedGroup 6 0xf8474d41c38582070c12f43979a2a06c61368e9082af0b340778e8f03e2208c880907303623a6400d8ea3072e097c27e85f302ad17b62f68e971d1e05cc0f8826110463a4c47382cd01da41cc74c8e4f00360e5c12f85f31d7e3a7c0d88ea309fa055e84b81568bdb17b475f8e9e8bdb3b94006ce3106ee053c30c837b076a09142f6400b83fa0174004915f22fe461c0068256801300240058ec89e2b0ac41608e930456369612b91231b493c16753847508e23a6c8508e9c83e707c40f98e8b06363a5a781c10924fd3bee0768dd501e20fb474f4dfd81de451c6fe4ef3809237f2773d14720e63a4400e8ee11dcb09847494ee18c2233cc1ec4ed980c603b406b4ea986363aa47454ed3838a06ea15ac0f11d3e0fe474c427b871e07cc04182b504f6369c90281c50cf60dfc746834503753b161338e929a070acc6818e949d8309cc7ec8ea499f70e9c67d4ebf87c2239c74c4e4f88e6393c751406f80de120c8594ea982e619d2727c46d08ce3a7474f808d036138fe66387089c63440474c4e2b816237f61308e909be302640f54dcf9b9e398c1f68ff69b9f0f841f38e769b1b3d942a485550a9e27f26b8c30d21c6014c0a24b93972635c419c8331178d35c6590833f16812c4e65b836706da2c4a288c5110a121b320c5c18b1c5605dc799418b83163da26a6cbd514de047c5984d19a4d2330265bc36b06e20d945644be58b1a11625c9c9f713760ccc4ed442188423c2a21ccb931e2a10e474f4b93887610cc74e4a47847a12724b7c1610ad524e602a814a9267345c68a82ae92470dbc8d3491b92363e9c1398e30923709b41378e4a9213266c540811b148d231e08681ba917f3b847a78efa916b0fb41f08e6691570fdc80548a98ad215842d1401f8c7e007a44ac2151be1219626088c68f0704fc3c142a3854622d41b388a88f07162c781464d8c9a22fa3afc75f0a66151449c475f923614e449146559aca24ca326c5331185169625d853309a50d2608f875e8243346409042e18b120efc5f242a386ca0dc445542a184a617fa135c89510ca0ce445c40e3996e37c200fc90912b2242407188a7003e21fc3c1896b15c223e41358d6f1162438c4148113027e09144978d4d0faa05544c18663054509ae48488e31212007c19a887e81c724244c18909003e21fc3c1896b0426038c1708087011600a40448417122e0a847ad86511ece0d245c988f904fa22c415791911c26404c1358f588693071443f8027002e02244718143022e3b92150c87f12d6084c06281c501c6032401380170aee06a447c8b9311c6050c08b8f010b4a14347af91731dfd038e0e2808d010e009c00b80891ec206a407188f91726050a00fc783019203142d4801f05c203240158cb107ad073620b86610caa15ea00fc9090f06260c4b5892f0da2032406380c5011a021c0158017011602244ac85a90b2a12f46b8868b039a245c82e84171fba3e0476c8349054223e445882db003d073649784bd0b2a1b44046808912de229c0e68ae111f206a41b48f810c9a0cb20e6c8a7010e009c00b808b01123dc476981a9039a23e47828b93029535c64978959097a25ac2ca80c9018a16a43688ae111f235c40d488a7069225bc48b4349811a022c82e841706923f724b7c58d0a8625ba6b8c08d011602247b88f850ca23e024b7c08d010e11745f2848f076a373a484c2e10056009c00b80291bfa36aa3c1c2e1019200ac31587831b1a0f5a3c1c7831a9e245c48488b10116260c04680871a46229c0488959082e3b4413e88f9172625bc6a8c583197125be47188a7011a021c0138017125e052c08f8e9c92131e0c16d896f121125ee32f898292eb0244221494d8c560fcc88a45f99aa23b9a26fcebf1eae073477942e184e618ac45d84df129a17e448480bb018e0b844b7cd6f22b1195e0e68ec08bf3137c4bd89830052031c12f80c901160224315889f05b623e4458836704fa17e468286732202195a4a6c62b1176253226fc62b09be22ec3c1c63d130d137e3158823018e02ec00b808b0052022447985ff076a09144b782e104a622ec44f82ef130622c447c830f0cc609f4151811305021e0c3848cf70fa6137c25c84d7125d25be6b782db1bfa257e471832f121117e672785f91c7d25366b8898682073b14081490f92ea257c4b7894d1d52243a8b9c547125d456619788e2904702ec4114ae185ee2b82726ce3f0ca239328a5c4c10aae149a5c9c08b01122e4a879c589077e43cc456513f878a476289cc2af226b03a405351178bb60924456510f866e4a32867c045033d4316543811b1499430631483150d9942ce1d78da085470d9c1515099892a1a72835c589077e13aa57fcaff00653c6e31791fc9deb07dc0f78e009ddf16d410f4eed89823ba637681610a4d3b0e2ca8f068e2f1b7c8f887169d6f12ec36f91b10b2e14bc8f849358b0e06f2073c58b1269011602280e69d6706e41d18004996313046584e199aa6160c2ab8e1580aa13aa705d065097643026cfc161033534f6245809499431b4436989bc961b162c278490b8ce21b74859484b894a212a3a2c1d1038e3aca28ec6bd248513360f980e5194110c623d83dc87df1624279429f8da21c8a0a9c153039a071c76141539d6e07447ae410382063a6a01fc03f1d2504867508eef03923bfa081cef90392)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55a0bac1bf021e3a4c0048ea300de3a3405b8e9b00e63a2c02e803b01e600842fd817522be3ea48c3816904ae089c0b68e911d3e0fb48c88dd482eb00247518021004e00340428e9d090605d20dfc0091d46003406a85ac821f0b040df8dd500de3a34087802f00320084013802d198e097c8f48607104506fe0fc81be83ff07c474741f9816e17b20dfc0091d4606b405b8e9b00e63a2c0108027001a3a7c23e8e8f01ae07c40778dd502e206fc27a84fb224e3a820dfc0b71d3601cc745803b01e60e5404283e71d3a109c74c41ad8042009c00680d91e9e035c23e8e9e8013002474981ad059a01cc74581ff016e3a6c27e806f1d1a00ec07981bf22fe020c74a8359058d06fe01681be835b0024749802d035a0b040dfc2890be6097a0d6ce97016e3a6c07980731d1607fc27e803b22fe02d43888ea6801302dc74d81ad1d4e17ec0df80731d1607fc27e803b01e60a24004917e837f02dc74d80731d1603cc15f8e95037e1fca0d6c0b5035a3a3a05ac02f010a02d474e41ad858a07e40398e8b03fe02dc74d84fd007603cc0b98394816b12146d0406f816a3a9c0378e93004e003416282b1016a3a9c05b8e9b08fe06860d18e9e82eb483406b40b58342035405b8e9b00de3a4c2fd80731d16003415f8e9504563c5445e84f509f602d47518ea11e9e05d20d0c0b71d3601bc74985fb051202d605b8e9b08ea01cc74581f70076020402e87410e4e01bc74985fb01e63ea412b82271d2201c405a406f858201bc0d080b71d3601cc0108027001a06b416682b905f6044426482fd08c611cc06b920d1d450bf60398e8b03ee020401d80f302af055c7d442b98be60a2605b8e9b00e63a2c0798021004e003406c8f4f01ae3a7c23e84791d461ef474e41ad80e6068440982fb064d05d62d585c11d3d02de05b84871d4601cc745846303fe11ec74f8f4f01e600ec2408e9d010a3ea40b480c300321c6c0d640b782ea3a7c0108027001a02dc07886051e0905d601783d700e63a2c1448ea30a1a3a840ba84031ba905d628b81751d1d0a267a7802f07b217cc1eb84c909ea01cc745803b01e6331c0ff846922fe02040048e8d1d26043405940b780e63a2c079802f016e0b0416182bf1d263a5c74a83d707b213d42f9873b037f448c6ce40b780e63a2c01d80f3005e0084013800d198e035c0df8ed901b23a7c6ea8e8f02e207c47d480811d1a043408784050f8e3a92039c073016e0b1475340b780e60afc1608e951d260a243b880b70be6367205bc2890ee201cc1608e93057e3a5405b84651d3502de03980d5016d0a260838e8d00e60b0c74b82bf1d2a0d2c1608e930456035401d802f22da0a243288da11d390ac676c8f3283f30084013800d01b23d3c06b847f1d3d01ce03981b59d26042613082671d2202d60588dd480e7041c74680810216042401d8cc70642056c18d86cd1d2e07e40da8e9b00c201bc03a8ea7016a0b1c23a8e9505621d04039867b071e3a3a158c01901b21c6c7608dd4836b04240858cc706421b34016861504bd02ce30a861d0d9901be016825e807700ec0598ea7056e3a5416382bd1d2e0d64746802f004e008400c82fd068a03cc006831b022201bc74d8af921423a8c74e81b50eae44dc7548e8e80df00bc0138021003200ec0598ea7056e3a5416382fd057a3a5c1ac831b02220e042ce82a706220ac415c8e9d1b4201bc6cd42b9805e009c0108019007602cc75382b71d2a0b1c17e82bd1d2e0d6418d8111099200b48228e8b1d1a0ac4079800d08220ae475185a30366420c74f83e121523a6215cc57709fa1ef433b8c56816702cc23f848903d33a7c74d81a387da3afc6ea40b585f6041c18d835c816700ec1588027005a003476c8dd504be18341398ea480eb184c0f4403b85620084013802d001a3a4c15d82b31d4e3a5401d829503461a2a01dce9305663a54158802d05360aec75384851d3a122474d839b09163a8c0108d031d3e0acc74a82b91d2e02d405980f3005e0064013834505fa0d647468577036a1d5c3ae807507323a6484e8e91044e1c3401d88e71ba9340e15d8ea7001a11fc6814da585f22e8461948bd857613f42fd8da4905711ac23a84711d3e3a6c74e808d037d17b61f68e9a8a23331c1fc8e99074e0fb420284031d363a947508fd90c2214441ed41c381e241cc0e18ef31d25070e0789073003a45247488ee103863a6c2f68e8a8c0b0b148ce4285856e0a1228fc41904ca3a4a28bc517003a41da28bc48725460f5c2868ea10a2e3a4c3088ea508023a7c0779101228e22f228bc48707ae147c745851709ea4a8c0318cc71bfa3a7c4158f4f04ca3a94302860b1d4e0aec6f78e8d1de602248f4482b9bfa3a7c2358ea710563a94132c26501623a42772c7271b3938ae1c78220801b00347498ee51c5637527a7c0e51d1d3cce1338dd49dcb00347624ec9847e0a6a727c0d3017e12d243bc61104bd06b60bb8dd482af05cc747400d9c9e003474580bf02be1c6c0248e9104de070c752400d9c9e06b405f8ec90c1a18447538e9b10ee11d405f88a11d320f8474f91491d22055c0068e969d93096c41141ad817e03440d64e4f9baa06c47188ea51baa03446d48e9b07ce179c74c4e3184e63752411c0ed0582097c1bdd0730092012c45e41c38636070c1bd8e9e8387239c74c81c30c22) (ReplayFast.packedGroup 6 0x1c663cf8719138e15a4668471986762cb438c890116ed1e7e5bb86ad0e331e7c2c185870b0a2d2c59e8b610a920edc25e871914e60b6c32d479f8ee21e7a38cca4906ea1c64561479f84f21c223b8c6ef00491d762c18d1e8e331bbc38c4757a25a2d8213cca490dfe453413c8b1b03522d823a7cb610b361cee21787088e4f01c420645c58b0a171238cc2db0d511c4631f84f6836306c4805470d9586199c5ba88f316de196c46988d70be217a40ae88590d8e1b0435d889d00a644c45a585491b1e20dc3ba85f1009e17a435d86c116c20e742c28b690e1a123c2ca85b88e1b116c3f586a68d6f2b0c1b3837516360774524441f8cbe107a354c6a90d5b0cdc19e8b2c8d3f1a7c647867319211a7e3378671191919ee37485268cef3f0c09a90e28c5b0dd40489053054918766ae86948c2714f4919460b9ffa40344fe853f1859181642c915a8c03015427390a9029117b617683650611068637f82f70702068444f42cd864e0ca4166816c8b333eac186451f8ce2147a2c0c2ef223d15ee1c082f719250afe0b09103057e49a462d4577982620a21a2c05b0c410cb61a2832c8a8b143c17a451f93521c6228bc5370b261f8a288c54f0922166457b44fd8dc21ab430044fb89f628a41b18a2689f70db41b38a4e899f0dd41b48ad28527120c14944898da2133a21bce61086e397a240cd671e8511e61d583d688db006c016814488d324242348119023e2712234c9ff022e2d22233cda108b511960828580873b17a42ec880e81c70da40714399809a029a1cbc3ab07b50e562ca8ec686ff16ec904857a86f71654685857c869712642498c14868b09a448d432d9236099c1308e3c8643151451e41078702227c083832685fb0f0489842d1a0c220a2165c5dd07a6187a15fc0530092066a15cc2ef23910ad617785d7223e17fa158c6cf0e590a4e1d18da08513160c2e6427b8cca1ada132c4951a7d095e08c8ca2847700bc00e8142847308e408c811b149508e65428117169908ae08c811b1485089e19a8b5a82df05bc77181811c1105be0b781771bed07fe62a859718d907f68ca8c7083f30bdc4dc41f383e63cd40bb8e2c83e706140b98e0c83d30cdc4e441c38d7a1b2c19341bf85ae097a0dac3cb0c0506ce068825e8363373c1fc8e6a83472d3c19a8a0483431b9c45d90e116fe0c9c7ec927105e9062e69e800082eb2dbc3168b748127024c0c54171898241aa0abc55b1939043e0918cca821309f47f040b786ce2c62039c20d0b5501be368832c80b71b2435d8324801b113465d400ba142116a004c1571baa3b1400581571baa002405b8e968013055c6ea80090361002e006807302ae37540788e9f1d8a002c74d81571baa11ac753861b072d002e0ab846708ea11cc74f8ea700163a8a004c073018208c412f86eb017a02ec0ab8dd50012331c18a805a801b01cc05e80bb02ae37540048cc7001a04247498315063a09b4748823100b7016c0378e98801b3a5c0ba8e93001a043c74c800901063a5411c80851d3a01cc05e88831d22055c1368dd4821f01cc0ab8dd501e20fe474f400d801a01cc0788e9e80b708c467d400d80e603640ab8dd500b6043c74581fd22be44dc004800d072e3a3c37581710f96144474682f71da6369a0bac10f04aa0c8a087c1b502ea1e7c74781571baa0c6c0f98e97071e043c1a2837f016f0af405b410f82ae3754747831b1d2e043c74a8293036105d603980f11d3e3a3c0ba81a11d42143c75185b502123a4c3b480d902ae375418d818503e638ac74b41a180e6055c6ea80f108063a7a0bac07302ea3bec74d417580e6030c0ab8dd5100a0ad2039c1571baa05d4752807302123a4c308839680e706d40d1817503d201cc75381a102ae0034033841910c6339c044808d1d2a3a3474e865111ea0d2c74b831b032a22fc43c41a382ea3a940f486a50212427c74941a19d3605d475280d51c7e068c41381a0834706d40d982db02ea3a9449981a31d3e055c6ea8009001a096c1f38e9908a212b449a889f0bce33820d9c17501aa3a9417281571baa042474981b1035b190468a417582ae38c20b6c23b04bd055e0ab816d01860dec0b681571d4a09946798e9282db055c752801f001a03b428f415782ae070c74f415782ae3afc74d415781da3b9a087c18501c2016c004800d058209ec41580b79d4e09cc1368ea51d22183468a40739d4a01cc0e1860d1d8a375205ac4b10b0a12d2039c47f1d4a1a7c294406f80de0f9c74d406f858221dc75288231c6100ee078860480173754005803b001a0b140d9403b801200a400b802b011a007c74e8ea508da3a6c3058daa8017019c7624009801a009c010802f016e3a6c0378e8d0012118c23a847308da119c7538ea31d3a3a7c2148d29058a127a004c0091d46002c0d680b500de3a3405b8e9b00e63a2c01d80f300320084013800d02da3a7c74781f107da375476c80ed09061c6c74e8169010a0e52005c0b5021e3a4c05b8e9b00e63a2c01d817502ae3a9c2fd800b05863a5a0bac0b5021e3a4c05b8e9b00e63a2c07980af058a0afc0ac8ea71d2a1d3c2fd8ee482af02d40398e8b007603cc16882cb1d2e3a540fe839c816b002475180b71d3601cc745800d09ea13ec75080b51e9e06b474f80d5224d02d60398e8b03fe01cc74584f5007603cc0ba8ea7016a)) (q (ReplayFast.packedGroup 6 0x46f2007c64504f229240df858d09ea085c5ba817516d217d45a5800f076a1c245f18b6f0d0a2d8436e86710b2a18e46e8400f82ea2da410b8b750932163420687b5081e003c384440d8fa21d5a0dfcb3d081a2ddc28885910c6206fa288cb3d081a2ddc0ba8b69042e2dd424b8b610b2a12b461e90230ab22d2a206c17516d2085c5ba8497081a20dc3ba90310b71103610b851084f32d840ba8b690b2a085c5ba817516d209e45bb86d7215d09e610b8b750c3a05d45b490dd0c8a271c13c87f909321e8c206461d842e187486e8b770dae05d45b48b75247220b48248ec316c1187610b89c704f218745bb870d0c631b74318470d82ea2da4109839516c1191610b863d16e918763fc88310a2331245ba427982ea2da44e38213042e2dd424c85bc842f24045bb8b6102ea2da42ca854f042e19ac38842178a2218ac30e8b6f0dba191c5bb817516d2153c81c882f0fa2191436791a105b6196c10b83b5077e1d5c5a542178a2218ac0ba8b690c8a191c5bb86cf0a9e468416d865b05ae18745b786dd207220bc3f3821704f229245358ce716361c242c48b61169614560d48d248a2318745b786dd02ea2da432288d311ae0b6c35388bb05ae2ddc31a86b70fbe216428885e90e1a1b1c44d8321147a014c6408b4a8a230b6c3538ac311762ddc367861d05ae1adc3ef815d16de18d4288848f02ea2da410b8a490c8a234c46b83b51af62cf425083bf217a2d2c6788385196a3fac19183250a2a2d5a3efc5f122020cb235bc25f1a2a176c2f5461d91e617fc32085d70dd6015c16d91df0c41085e10b817520622da210bc21716ae1dc430e4217899a0e4c1bb821716ee19fe31f8732842f0e4c1bb84cd02ea2da48d88217117519160ba82db0d6d187653f8b768a0305d45b4854f0aa214045bb455d8ce21872288c5910dae06fa266c1750a6e2da20dfc175037e13d42d142178c56214c4188d7f042d12de0ba8b69093212dc42b8c250c6112de0ba87df16d106fe0ba8b6916ae06fc25b89c715062ddc2a784b7138e06fc31c8b5721ba2ddc266863f125613da266d0dd16ee05d45b4848f0c7e2bda25bc1bf16ae411c2ae41bf8c722d5c26681bf042f191c5bb41bf96de18ac0ba8b690a9e1ccc1bb84b7037e2cb41bc82170dda2c6c4e382f7119d06fe0ba8b690dde00945248213138e43dc0df924e899b18ac348817516d2234446a85f30c8a2ddc2a78d7f106e1dd439984f7057a2bdc28885bb0cfe133231ccb570c721fcc5bb42cf8bae36dc167861e8fe72dd40ba90af16d118e686e86388e3305d45b4862b0c862dbc24c92290ce242c434d463996ea05d45b489c70c722dbc91488570eea12648c646398dca190c31c850d20fd18e62eb86431b6e4424167c2cf0e9d15761a08b768a0343744e3424384b6090a0bac17516ee3ecc4e3855d21c2357c2b18501028e220445f455d82ea2ddc2ae8631a4562dba2aec58702ea2ddc31c85910e322dd491488530f4a18c424785cd0a5a158c2ae8b4b21262d5a318c71916ea18e42c8922910aa1cac33886310d351fae3688ca28a8b3ecc0b345018a0215140ba90e116ed15162c3817516ee18e42b4854523ea03fc0f24501949205d45bb8639041644645a5827916ae12ec0a785911f66271c0b381190a6a0bec0858d450f9e1f6c28086e119ee2dba3e5c9a9245105d63f586ef02ea14b43f986a882eb1bbc354863902ea2d5c2d0859f0dae1b3c2c888d311ae1ab452482790f96234c46b839306ee3c748bb837515851ab62c38c9e82eb05d45a585330d5a1fce31c85910e323eec262d1c30e6505d62b2863902ea067410582710b0618e488585cc82eb05d409b85650b0641a42e641758aca160c31c85910e322dd446988d71aa613cc6f6819f03322d5c1d284c50096082c01985ad15f2122c5d08b6f02ea19c45ec47818f0240e23ecc1a920351e7e2c385cc8e9f122c3454715897a35242be8113236918ee2eb88ac8c7318e43f98b768c7318ec29685630aba2d2c5ab84bb0e9e2cb431c87150f3e2cf41db8a73192a202a3cfcb2d16ae161438487158da21bfc8e88b1b16c20de443a46998e2a42c434c42578da2095a31cc74f165a18ec2ae8b570ac62d2c31c89c70f3e1c645ba87030cce19945618b3d0b0a32e458d8379100a417c5248211023235143ec878b0721201636091db16c2166c21790671b851d3e31d855d16ae14b431c89c70f3e1c645ba88050e9e199c33287cb15862cf436087071b2e476c5b0871b0b3610ba402c71916ea18f436f881b102e1e8c824840d19fd1d3e38c8b750c7618f42ae8b570ac62d2c2968639138e1e7c40287b50fa22a8459e85851b2e01ec3a74805881a1a523e5c71916ea1994384858516791036335867116de01c46d1840c8c7718e44e38719127a292431d87f316ee171c2c18b4b028e04642a587cb0c863c823f9c6390fd70d044e3463b8e3248bc7dd8b768c7318e459e863b11a6235c3f58b2d0b920e4c1c28383093d1fae7d9838d0d5118e631d875d0b8e18e45a5463b8f3e1c645ba85830b0e16145a58b3d0da218e433287eb165a43845bb83930c760e041a98ce48f9b15243e647eb9f6647123e5cb7516de1a143388f228f3f123c3cf8b3d0b0a17223e3c1191a922d823cfc719092a2dd231cc52d0e322dd42b4855f16ee2d5c31c91511541) (q (ReplayFast.packedGroup 6 0xcf4304897700ca019c1f791290e5e36244a283cb21b6044c36a852d21a213fc496486d86622c4c47d912900ce01941f7872f1b121824459833d00d20194031887d128a25dc29f83cb1cd605dc7a446338a9214f448c4331866218cc03180651626237c7df819d10bd18ce19788fa866301940338b1306460ddc47d852d244a2a8c17b83290daa1bb4436863306620ccc43e8977128a15941e5892d163213fe46087cf0fb613fc4ab48c189764612319c52d11be233446086330e66166c4624b1980ca018c43d4b1380ce01941f7872f13024892483c5631fae154a47dc8fb019a02f417348ff82e6389247dc8fb019a032c033806506520c8c47ec2f7071523ee47d86eb11fd23ee47e86ed11f523f6483863300ce019429e832306ee1ccc2cd88fc920f241c3738b7b120d2bfe32f866d0d2928d6299906492b728d41b98ac48eaf1d5c73d895b201d2be6058819495973ed41338e52958704e48714757a0de1d5c7374aad865e2afa554c3bf0b124412553c58b09e52a163328d688bf3176c11885ea89bf137c2fc4a83952a166c5454a778f36248c1998d0c94db0c1c49144df89be07440e38eb092472d444918b5c926f160c26548ab9eaa3e7476e89371e4911de6458549188911c6048800888d711ac23b8471203d0f961f288aa8433400480a83e1204902060408db2810b01040e4821881071bb42938f930d861b2c17f407f810601fc0428ed094d7411427842ff85fe2bfa239c08108e5299e17783268cef12fc5e5406f86d201ba1d7c08d0cee0ebc5ce44819ace1204755843b1e9929964688a4c94bb2e7c5e34a57955a198453b4a5181f21c2a527d1f301aa234a0c5c18b000929262709084839b174433681cc9453456c49c85ee944f3ecc53390dd14ca27245318a2714d243245368499196a0ed45f14a27944e24045364a279f66299c86e8a651392298c3da8857184927263738d6c938f2db42f68baa93730da41b28a4c93534984742495192a207bc0fb8f2c92a33d2c793492b9dea384c0f88dfe918f231c79b81ef1e55231e0fb81f11ecd0d5e1028357118d248e2cd8b5290c7218c840491b86ca289a2fbc5f71fa5242611c899f023e272247ac209072620ea46bc20303c523564a581e291a703c425a47958b0a129422e80e908b3117489e8458881314c48558795081123461978a6e8ec741ac36388ac8b670bec03645478426151c3b140e381c615442a58b4681c7270c2a189bc80df12f40d4806f194616cc071485390a620ba0abc4c102ae156c38687b7074213aa086c10d2256081464948cf989e198460148bd8932248a45ac65f0cc22cfa451c02f003a052a44ec1630221218e9518f928233031c9348118823742a449c41198dda446c68c4117822e046c4db4117822e046458a485589822432429c7d11a9120ce41990c50232045c5a74833940a268408f89ca8b7b0a7c3fb86d1076e124c2a184890b7a07446bc48318da21b4c591482b842a3582413cc010cbe300a411c65916f1206e40d8b2f066a27a240dc32f0676272216ac0c124fa0b5240bc33d1145046e40b8a510236263240bc11f022e273a409c86d20690c266a18308900b1afc36286cb1d911fce8cf836506e629723efca57148a295c1b48b18821b04340e044ff897e166c27f47c78932125460847b7824e04dc01947b58a622a9a083c2fb020d1e8e36f8b8c8eaf0fac45a428d8dfe0a32393c2a91ff10b2e37482ca8e330a7458947118b1247ea0c6c18d21111c362ad8eec8c4b1ba431246458b0a365a31cc07f1d6918c62608e188407080c889461da1fe04048a687072252022401781b903d60b0c66c4613a1524952239c473253d145e17d928084d709ac56545118c263d02280c5d91951133617c8c32883b111420e845c896f1b3c3698b64881f014c86f440d83e205cc11043f18b0a17321f7c6bd22c906c60d88dcf07e20fa41f18e60836306c41f783fd07ea39a21f7cfed080639720d8c1b11fdd09e635d86c90d820e5a0dfc48f08222f920bac15b0329003e0ba800f0d5105d60078b2d037e202c8e8817516d2417c59e884f16c232ac5a542178b2e3ab20dfc1bf169605d45b4821721b106fe1f78175042e12b42068b5716d22cf45ba84970cca06fc13c8dbd0a2e2d82206c21707de06fc2ac817516d22cf45ba84970cca003c59684ad1b7a469c55491ef14910fbe3738d4104f3159c13c421787de003c596840d16ea085c32381bf02ea2da42078a8316962d5c25b83b521561f444a844b78c8e20ca206c40d07dd103e1df8c74881b05d45b4905f0d722d842ca87190ded0fbe0df817516d2003c5968a49042a24045ba840d093216f43fd872b07de2b0c821862b11750fbe52481bf11a6235c20784b7077e41ac88b83ef0d8e366482244b782ea003c4e38b2d16d2292410a8b4b028e046477f440f82ea2da40078b2d037e085424c85bd0ff21e8c3fb87d1138e103c5ab85590f8e2d2a207c17516d212644e381bf09ea15b41df8be316de0f2c3178726881b103486e8b56881b24045ba800f165a05d45b48a49042a06fc45d864316de12642de8cad0fe909e60078b2d042f0cec4e341bf899a1edc5ab400f842e2dd40df8b7702ea2da40078b570b2e1b7c85741bf801e2d5c0ba8b690b2e085c25b8b74801f14040078b77042e2dd45b086d702ea) (ReplayFast.packedGroup 6 0xccc5aa4a6b871e16ea2a6c597042a25ca27dc4fb0a9a0da41ba8ac893a30bd4191498583320674023906885131594144497f832a2284278433994120ce44914977817e030c2d447d7817e1f5a4b8c05103d513b6366870709d9258e1d6885a90a32df4428495782be0c8a4a2c6cb063214aa4a0c32912770bbc0b380ff061d24560a089149263162449884ed09d60ee43db49318b12130c1d687b7078213ca198c2f706620d722a6c36f09f5150670a84ec8a6714cc4de8541168514ce299854d137d20ae1b7882a91bf0c9446f8328925b04040e0491d85ee0e04913889e923335c42368163010518b6334862c922b04b401949078976095a1a2c59b097e0c941948377029e1c5a162c6eb05860b141a248f785f62baa472c2ad1b29237e1c2816691b3056c01948c58a2e4a4a184c4bb023e0c2426948b38c6a1b32438c4c710e122be080814490ab155c42a43f1894a0fc2356cd230d5a24f2022c13303d6079402288a584060652219c58b03d500860108e73086610ec6f1489b9d0205dc7a944538266162c2b281eb0b9a114c55348998c6a0ca2445c2af01d20b9a441c13f03b50c462368310802b00545354083802a020a17fc01505fd0ebe00a83ae82af00540ab440f802a103a3dbc0150f6d046600a8118857f005415f46ad802a1ab215ac0150569119600a846490fb00546e94871802a480a436c015204d21ae00a914290d3005467d4867802a220a01dc0150075217e00a8d1890b700548f4481f802a226a409c015242d039e00a80e6901b005478e47ff802a3f0a3cec015103d1cbe00a89d08b0300542c04715802a496a341c01524e9127e00a849e8c6b00549344633802a2c2a304c015229d17ee00a891c8b8700543ff4569802a20322a9c015217913fe00a9086886f005483140d7802a035a019c01500650eb600a904486630bd4193430781d202aa10ec2b70f39072e17784788357028c15740cf805a462a065c3c51b3213c2033c3b921e9019612d921a80c703c420c403981fe059a011cf0302cd008621b8dde802b008c82b80650046357c03280232252008400a856900c6019c2b185c10292033c01c8c9510b5019e870802280c7018c373802280c7019401185690196019c0318021002a1be42b181491e62217c43481ab119a37ec1838e3a8357019401185690b3621aa067c0652252426c38440cb8046438482b86e7120e019427f80ca80cb008c82b887100ca154a065c0230dee179c37c8015019600840a4885b0072170c10e40cd87ce3ee2065c0230ad243744988022817b174478d40a78d3a06ac81c406f89761faa034c24d1aa901962c8886c807301a40318df51e1a3c2c1f38df680470874053803900ca0cc40338063002a008c05e82db115e032c34186a50b121634228897112ae0cb42f4892d114a094c364897f213a1b44187866311ee044c03740cb80d2019c06580cd04da099c13983f907da3edc7d085e71f810336053803900ca08740658493122a16344528971066202f416d83ad00ce018c0668e171bba072471140cd814e00e4032821d0196124c48a8589125a150c0318261019a38e446f856a819b087403280a70072032c24989150b120cc405e82db00d2019c03180150046094c06780cd0f59033e053806900ce018c2f381b1019b15ac15c8574819702f4032806900ce018c0658e471cd209a473d86a111b239f42fd8976819701a4033826d04ce09cc06640bd814e00e403280cf017a01a403384b5130a126431e80cb04da099c066cfa31f923ef41f385e71f71032e0328985014e00e424c80cd017a0b9406784b500ce018c72382611c6e093446f8552814f087403280a7130a18f427f88a5019e032c05e8021126a160c84d8585016a24b448a86d1092a0edc3328ce51f1e072c7ba40a780ca13fc4528331017a005410e8583213616144ab892d122a029c30482db115d18261db86d100c60dd433480911afa21142018dde89ff161c10e40658682019c0328021002a13fc409860910ce18fc19b854906461cbc42f837721c61c5439981450ae2164449e4609902618242af88b28c130cc440984ff00ca018c31988b3032a22641c9837710fa182431a487d8db60cc427f88131166018c032819511320e4c43e81130c661b3c3978381043a426c2c28dc90bd218ac81c888b105e1f442d288e50896356a44cd129192a42ea409c81309fe019403188990ad6067244cc81309fe0cdc034806700ca258c15c83ef198a0ddc86385910cfd204e27f889910d215d46dd44ff927613fc4098869066e1cbc38a885e902724642ad88131a4d13fe462893b00d2019427f8868927744a449288989233019403185530272065244cc0390a721b6c03380650c7e40e41918899105918d649d863521f619cc4a048fb8fca232246fc0cf019616a443648cd84da099c7d24715a252019c03283ef1b11088e2ca8714843b44a438440af844602bc10e487d80ca018c43e45698ad222ca462c565116523062c78708911b04fc55346998cca1a62409c1391025222e4468f51111521f6098819490db01a4033806507de330a36ac13f03b62c3227fc6ed22950cc64368331162623ec894806900ce019403183ef0e5e3624304922521b60cf44a28977079613fc2b8887d027e22941088e2702ee3cba27fc8fb16260cc46e3886d244a)))) (q (q (ReplayFast.packedGroup 6 0x16bc1c99079129e455c18d83b30a5a12e42678481081a19d47578f6308763d72267ccd7180a133c53c4d798ad606c26bac24d0f831f04565c2c307252536565894c8b3316646bc88ba90cf092c433494d9aea09a44a64db384e6368e1338fc107da3f22565c27304ce2b2c7ea86511f8936761338fd48b33351405885989af335e44144d9b9c6a38dc1f08e329b3336647234d798c8635e26ccce4107c2390a6cbc6750435363e1878317032935e637a8d3d072511ce6f58e111c3e39f47388e8701be11ca37acfb3049a179c1c982c305ca030c6bc86f51a31362613380cd819a0fe41f68fb6819b03347de4d7d9d9e0fe47664d7b9bbe37941f08de09af3234c1ee81b0929b393472240e181c208823abc94d0ead05de0bb8d791c0923fe47f8e049af30fe41f38f4680ab015402b83128b3316640c983129aeb39d472986511d1135c670086751c2535a624c8b8e9acf33a484a488781e2221a6aec3ed2059356e71780031bd10ee620a929b05050bf627383b905f914fe29f85510a6e283a29fca1b0a7e318a6abc69f0d0a192431e90329a8b466c8c883129a83035406182e483fb46540fe4d3d90520bbc3738383070a34244a046838d920eca2eec6c90bba1a0a69dd0e3163a1bac9264d3584fa34ea694cd3d08fe172a267c4cf0fd507f6630859b03f9349e24c9194971f2e3c34e4d259a7a430268fc30d061e014c83d46158c2a0ca262fc11315861fac6284c439886150c2988c5e988746246214d199052438c177824b031e0e4c89d83289a1b0f9c7bd4d0b8c7a3242403c8070625340e303913a9783207c31a8d8a802b005487940eb962e2f0200ac2e1077e1624576880f009e005488b80a5018603ac6d090b499f333e443e885a97b71b6436d8bda99ff0b8487988ad024e04dc40f4be997d2405a24bc4970cca1a725f4c24f002923a60458087055d0536474814c978b152451e47cd97a62f143e68be899f7152429e8b4299b30b8488b8930950b19bc5424ccf90de06e233bd2150ced331e44784370c650bf617e830e996f0dbc1b68988995b14f44f74ca98a7a2652651c7c90be1279e24a8b38915f279c15742f186220bc484890db175a09444574909827a04ac40f479d9a421e746ac4239921208e45014c8d892a110a57fc49915fd30ee3308bc4977f0dbc1b68a2a85fb1b2c17e47978f2e073a431c5d710c50b1616082c4928b1afc4a24a478462291a0fac0e503e92ef61b38c8c80cb177c0324a49894a41e21d2c3a514910a36383828c8e23130c3884b6381f60aba436c6ed10d9204e37f8812963b0bbc6b84aef91e61f2252dc6cf199d1ade16086b683eb07d47774a3385de498a397ca3324e502f637080bc82771cbc09d4a338a92153c577480780aa201a441c88306ea0d9c52d4883959e0da4519413f827e441a432c5d710c91d6e09f88830eb5269e4c78375134d298e56a837514c52c2e801901907ce3a1248ac6cd074e13846c146838bbe2d8a23bc6ef08ed0a4e85082930a550bf6179891505fa1a0a4b3c66f12cd19de33b8bc895a30d9c1b88b1c95672c2c5df8bbc8f2f077438c43c98cd60f221b5c1dd15a22c741b38ac486c70d8c3cb8b2e86c70d8c1b58b1c8623092c18842e9855a0ba251cc4bf0b361f62512cab3144a0d9c51c4b898cde355a534cc3b06e60dac5344745833e03fc0ce447f88fe1a2a32bcefd214d00fe01f87450cae3d620ffc1ff0b2a483a553c30f1aaa05142f2924c86af0d5c102814d829a0c3a219caa71a2610ca09dc30d062604ec3414719996e1c645c48ab486230bcc1884ab386ea0da45594c9f877a00ca649d20d0b9131262eb8c48929b253469a8e5d07ee39a2619c68316c724541874a4ba25a2d8a4adc95b18660dd4525430986e60c22646c37506e228e2640c3bd0e291d2e2eb801f0c5621bc2f4874b04b62c4a63ad24d0289233e0858326916b22d40074827904e19944674c5b8bae36dc1d0874a98af1b241664c5589922dea589c3bd162531261df85e898670c041b8895a9367287c33189b2985b0dd42444ad186e20d944ad81dd15a130061d0808283730eb40dc45698726171c2b485cc97cb166c7054bd986360652554c5e9166a2aa25e5c0d1017e0b9259ac6bb0d921b0436382cd01fe059c068820916692e6e16080f105c907a61a081e8953729cc54d419b8632066a589c5d7078a258a23bc54f08ed258667a8b9a8b6f16dc5e541b98f6e35d204bc961094a06e404b82db21f2413a0dcc2db094a258447985ff0d020eec8278b1303712f2e4de833f16452ee65dc866915a92e7e76d8f8303923e6a5cec16305992cd62ed825f00b52aee59a86691575255e1c2895697330e141c94b8d824649ba5bec42b249a066a5bdc6ed17312dde8a3819496eb10ac4604b1b8d922c6a5b7c3370cb52da600f862b0be217ac5b0c3c5103d138e2f484e30e112d5e00f862b103e21a42f44b55a32236bc2f84873877e21cc8354b1b8d762c6a5a8c4370bb216025a5c01f0c5618ce2f883bb0c652c6e1948b1b064d2d2600f862b167b21bc1df8aa90bd2176c3db4b2d8ab605c2431c5d910c517e62fc91c8895312a425080d6963717e489d406da29a01b258cc11b03292c4e37f87071b42474c22e82ad10752c2e1b58bbc95d70dcc08f87ea959312ec2cb871712ba044c0a781949547) (q (ReplayFast.packedGroup 6 0xc7c18d807f0d46020203fc6210d8201fa040c14d0f5901fe3118065099d00de0348c9707260b6c852807f1f6604940c781ad006e18e406d877b000e038407281690eae219c01a8080835b01a403f8007024a0b6c1c980e10d4e03962529121052200d206dc069000e049416d839300fe038418580e50d4e036c0a6c4450d66185c01a83aa81b701a464b839305b6429403f8fb3024a063c00380e101ca1a9c01b86390d0205a43ab822d10ce020638485bf010236cc06d4081a4f2090404040e58d46448431184450069038616f830b00a6345418e838511e6219c3ca88491b064734015841880ff01fc2b540819b46020206dc2691c860fac72340819c96394c7178de91c1e26a415980dd19d901fe45d800784e620a400390e280bf1b342ec840e800f01a42f381ad0d4a1a84180800706ad00de1c9819d040a15aa003cc97088a00d4185812500a601a416d82d713aa1a444ab8ce7029a001c1c9831f0756072c8428236800f111403f8169071a0ca437583dd033a118c2b585af000e099c02f892b057600dc23c8e011c2638a406f8080806f24ac6ed8dd91bae37940728080800f001c7118ddd1c06385c06e8a50800f25446be80071f120fe47c5400781b600dc070876d0ede44dc39c840d0cea072479c8f3d1e7e001c79d440d9ed63db4680907c86af0d5c1c94205a29a081449a870886af01a416d82d713aa06b464b86a50d420c040b4838d199a0d5c31c86410bce03340d8805f0ad6063c68c85af0d721c242df840d125635ec15d847321aa11e4231894f08d511e606e910c85770acc15d8e54881b099c06643018c8e01a2162c0b11b7501a60348dbb016201a2084cc3118d214c462840cd819a3662034c82900d204247a2840d058a1bf423c86fd060228845068a0109761b6c82686e288f318fc68543018602226a188ca1f0cce26c2162c06908f204242068f45085619242f18d3a821310341628311021220a2188c39305860e1417280c30b5a455a084c10900d2310c23c840d21c6049424082f10c3e18fc188921d0f59187e6ab8c908903438c092806905de0b44084840d188610ac375824b05e2133c3d643af875e3a02084c40d021211e620690e0858b0934162440d881a15c445d840d0ae2190c1c9840d1a7a15c2213c643227510362068828858b0c3417986c90d8a4244162440d881a093423c83b50a5a01a424083930586363c17281250176331c57283931b1e044c30f863f084d187e5578c5119ae30b45874481917611e62f3840d881a12041c982c31b1e0c2c12682e5018603c431f817d0eae0f7437584788b330da451c44818a5a01a41268481155e31a46288cd7161e12ec1c9837518be363a240c8bb081b14b4034862b081a1bbc2b58dc90726325c6ba907915ca109e1c08883070d1036034824d081a32445578c510ad62c3c64b8d7520f2309c24a83b701223b52206cbe30de9036623086f080d303646a2806886234004740864b07f210c48124275878e12b441240699052036418880690dde14442b8827508560944126840d084e413c1e383a1110e1eb2213c6ef0a2215c431f8ebb1fc2109c3d68445204219441d086b32065109e213896120421944819440d84a209d403486ef01b215c4288842b21c60bbc0a2802f020a33dc1ed864a858b17bc3848ce100a2115c89a427580d2036437786490bae1bbc2404273816209d206cc0d904e609d6189813520ed09ce05880d9905201a406c82730c7e05f412682c50726413c161888704e90b163a2863f02fa094412586ef21463a041628d150ee50ebe18d877285e312b468e8cc684e703641268273072635d416182758b964834172427380d21bbc06c81098c92428c21585e71aea0eba07cce7f20460fe47ff40d9849a0e4c6c7812505860b9405d80d904a210dc07880c3214a092c30f868522760f743ab83a31299036612680690dde15ac64b839305860b9407885e70c92363c06c80c3031e0c2c852852d048a18fc66686eb19ea0d5c19482550c22253c07c82750ef220e46bf40f98b5e05a41c680f907f20f9c8038e510ca2404207cce051f1a1c2c07c8f791ede19447b9406980d210346aa4069881a166413985710a220c0403482f11a8a08cc0498a23136a276431e810886030bbc68f4273881a16640348dc30b5e0e4c05882c31b1e0b9405f80c301b21ffc3448273031e48348ab42738d3e05a41c68301199a35e41a1814d0f1a1e3c46387590eda08841398d708fff1034034839305860b940588d8f024a0944125861f81761ffc40f86eb19ea200430f4dc3816216642b590a3081a1d14215825104960b1434f8d150d0a3f441338e82858b01a437582c503960b9467a908c9af305a41c68301199a0d0c34f868506ae1e3c4638f9f1d121db4070494185de1bac192838505de1bac4a0440d881a35e46ddc4f9062535e6058840d881a20a2307c60f099f0eac847847883970bbc0e583ab211d10362cc840d0c92175c240c5710a2210ac69d440d8b3210346ba824d0c92175c24083930586363c172830b018633d437583290c52063c83881ca890335d42f38649214615ac21583af992e092c1d7845b118110360b48d75192e0944125824d0bce19242eb838d06021844160859d05ca438c67380bb017e030c06c8343022605343ff878d0f1e48343ac876d1af2) (ReplayFast.packedGroup 6 0x2d412680418dfe1b1418682330502325c0d790e9044a072402085e702fa18fc5578a3704fa297a020c1af21d2072438386c1050617a402086a50d42105423084350876222453a8679056e189a05ac05f0d8a0c3412686ff192e08cc6a081af0502234c20a80b5070a02542d48435085e106c15b822501be45343d890e903de07242da88930fe20d0455240b58e0e001475980d880bf001c02f90dd0dca17d437b90e305a20bbc2368c751a3e1864681832880bf20a4126805e8167021c05a8d2a80bf001c16890e3105202cc0a986ed05de304c15984c1025a0b8402f40b5811a02ec06480b508b5054e00386ed05de0b4405981530e1220541c98377070a0ad447986410192007c2288aa70d4e16a415c81610cd6186c94e927904ea25642ca896a84eb007c87d415385de0b444148007040a054a0f8cd4111a5051680e8d5d1d1102ce003882921c60b4417786ed016643742fa88bb18ea347c19486071a2902ce00386ed05de0b448718829028a0eac13a80b318264a8c2ba8c751a3e4202059c00703e212b487182d1028a09d417786ed05e60ae405985090c2200da179c2ef18ea347c30a427585de362c0968500828b07c42568829000e051460990e30c920bca0a2c00705a2438c0a28ac3118105160a282ef10c905160a2802704e90aee15d826d04ce3e8a139c2730a550bce3ab82630f590bc64948267007d0b0681b8c290926322a15dce3704c2391a148c6651ad109ce0c7852083e307c453f800683e3001c16f882921c60b4417786ed03e221241398291056715d468f886318e90a4615a857684eb0bbc2ba891884e700a40138b1d11e628ca0f8c6ed05de13046c5812d00be03242f18865095e34120f7c1ef03e20694888821a827f04fc6c6842a84d311f4258426389ce36e2120c5a10b3e154a0d6c1ad125104ee3e1845a806f1eb43fe813b006e101c1fd84011cc1076e3258ce9216e359a072c1db01ca0f9c1fc8fe883b73f9472b83ed1fc5054e12585d7046d040e081892907ce054c00481db03923baa11bc7bb10e200ca118cdf31bed077e21c84211e11076e77b83e71df1072e3748d250a5504ee01b813b07fa0fd473d413b9cce100c7fd413187f2343203fc3d50919015632485ea800f001c6968054800f015400381312335015687180070276015403f81cb03b615b41c98d230252331c3218d3c83b71e0c17e86d48397001c0e581db0b0e0e4c16181df049a221c64982e483bf0c343628c9483b7001c03f805519a615b209dc055000e01fc669857080ab43840e5800703b601542c686ad077634ac09d405583b6001c3ad81df03961ab402a827483bf076c2f3882883b7077c0e58007111a076c28886ad21c604a4178803683bf001c44681db0a2210ac0e581df1052438c16882ef049604a4324860f0361077e00386ad000e2234851842b0396417c25641db8262067a01bc03703b60fdc1fc8e8083b739dc1ff90248397001c03f81cb0c8e334c37b8cb30d7232520e5c025000d01fe098807e835b137c131803e81cb39641f08e5a800f001c5618d4501c905060d68a19092a27c2072c00701ca050418685830afd050600380e50b06438c09681cb000e438c09682ef028203942c18ac30e1223cc35c8d1511bd05060a0800701ca160c871812d0397179c1de84370e12007c0be4141800e03940e5890d0d7a130c36386c30b06077c185812d02822b0c462839304620e1484785ad0b8d072e0ed81cb046e1ca43ab8d4107b908de0e5839301e20b0c17241db800e03942b181cb0b062b0c3e086490e12250407cc283082a0f84308828681cb03944144069a1aa01a447f40cd819a36241308d9a80d305cc03440e5800e2b0c11b8573029a10ac072870909d2438a072c0e503b6001c56182370ae623cc13440e5846e179c0ed86410d4a001c561857301ca04b40a685a303620f7406981670126282407c423783b6334400382370dee1afc35d830f09ce17a211bc64703b70904003823703b61924134921d10e612b43d642699586039459a85e8846f09040ed81cb000e1be435f830f02821bf435d8d4111a60f7412585e7046d0906003824109ce438a120c1db000e072c6a083dd11a61d5c128824b1a82178c11bcc97040a30cc1d683b30e3e1bc20edc1cb000e08140ed805704960ef461941db800e072c10285dd03b617a2102c0bb018e0b920edc1db000e072c64b80e502820814443824b061604b411b81b1088a00d4307423784960b0443b81b0840b162487a84c3101d076e0038ac3245615ca0e5c007049a0c34179909119c20c3418981410d9222b489a41ad892612644fa414d9e3214fa072c1db09dd03860fe87c70932471a06dc2611c9102064ca859b132d01a685f8e0680a739948978e6c806f40047fb84051cc5001e0038037100e337201bc0072322438c034800700a6051416f8027005e00dc040839311760e142b88553094613fc2e5408180d2001c029830b028a00bc01b8105004e01a4003856d0c1610ac1c9838519ee154c1ed8b350bd236e425087ac806f1a942f386470c8215c41ed81b0800f09cc0038d55006e01fe6c78392806f0c2c0928053000e01a416d8393214a0b7c16b80370dfa067418d88f500fe020485180db11e24a9c24585ca81b71bf4353810910d62532040c31f08560ebc1258b5680ff))) (q (ReplayFast.packedGroup 6 0x1bbc0838077008a0032073c58b027a07aa054c58b1a3501160ee8025040a01140fc80e91a2602a400d813d21ae039a0fcc0251796350410281dd1082080c23781f90c3a43f467b802d003200bc16687150dda15ca022c58b0089023e1218b1280ef041c0068d230b1620a409b82c70e12125c65e81e1051a0f7c01a82a900ee0a0421a865100ff0cdc007400d8dde041c01288290c7e120416c8ca311420ed48c090a9001a01fc0478ce0836f39dc1368fac811f023c0db83871afe20bc3d087d10602107c1a541b7866e22d203fc6ef020e0094414848119460b6445091812152003425686ff05ee0e04570889f036e203465d82290bae1bac804836d22d21104306807e8453328c8c091410c9203ee02d85ea801b0a742c38c95197a08bc14680fb001a0a0400283df006a08a48928077063645c40d28435043605a414291bb0ce912063778107004a2b94414863f058e0e1c0ee836b083e1b5c007837109010b1e3778107004a221c6c385910c7e1312083c1070bae15dc16c85ef12a6228430f823f855e022c2eb85ef0dd644fc1de861719c20b1c0f0803509ba08fa30fc577020e175c2f7829b85b2254c15782d32302333414d453f8bae1c34260815707a617bc38383c510b513e63ae828904d303c4134443382c214fc2af84f90339041e37784330aee0b6c16c82d3194619244a983c50bd6080415786bb0536022c083881e8b3b1bfc17b838112aa167435d8d8a8c370ddc399459d85ee0e04673859d05d1000e00185ee8aef20a4274c63f0c360e04673889f0b3a13a223ec5830eba0a2468880f108fa12c435286070d6e255a219c6ef08660b6c16985770c920abc49985eb06aa1aec67e461b8dae183c5b78a3c886710cc414860f0c7e2dbc1c34619833e25bc0ca443399ce1d4c75d40e7886604f407346178dfe0a3c4b146158b0617242e685572419183e5128bbd06e6246a121c2f90485181e3ae910b05111776260855b0dda05847fa45a1898232742a085a08b97354c31884c10aae168611d8b7b028515de3248ca300a21c02164c3810591158e58d85ea8abb0b1c16483248aab05842af88628a7f157c0b081988a5f20a4292c33708411486012864889bb1374384451d8a5a363413890a28a13200c0ce45018a5a3634851811b1b3d13be673889f1a2e13a69118322895f155465444518aaa32b2221c54919491106376917d19810ebe19b8450845732946bf882f0fa244b426c822b075d0d2e381800f191a0d945c2430188ee0c042208443095e105c1a58c70895f124c64344a1a27e320224bc58b0bde242480b430186023052245c5db103e0274670448195e22c1c5678365064111e65258b4c816f02dc55f445188a22b143348b3e88eb163c65c44738c7e0e1a235c65f0cca29d2053c6d7014d10ee2a4843a88a319943338ab6826f160c076807b114241cc2b2813709e5112e1a089ba884f109c522443b88760dcc1b88a2a88772ae41ba8a3e887310e41b98371131110e64d18375131510de2a7842714620dc4522442786ea0dcc55f431d863a07f2210c54f2401106e5c1833319f5096668b825911150e6689c839901820a6a206c649233605f448a440784b6090c54b851d02be326a202c5490895100e602809115e90c464d9865f062110061db8e0a87ff1b6c3c0423d847a207c063825e87fb02ec06382e68627096c46240ad815a02ac00c831287f708546a343f797f6198c56e4135824a04d401943f5978e2fec20b8bea87d7126467243e987d229ec25f8a7c87d312f425d8a8887cb267c24b899087c7024460b43e1917e0bc442e43af940e28d44fd430d861a2ba43328b1087571d546a4436f893e420a1b6c2fd0bdd0d5e10c8a22867f30d41e58c4c863b126424a8a70862702fc0dd430d8cd2199c614430b8066119407f8524860344b460142fd874e4472179cbe71491054e3678725147a1d343aa86af0db2054a174c9d106b90b1604f8cc0852b28f436c86db17b60cfc505415389a62a0461c8bcf1716225462040df81be054c56e4187975a061c3c9415381be054a06ec9eb01ba29ba0c3c0d1052a061a15cc0a100b10ad6510866f14450ace687899c84eb14b441e814c843f296422f42198ce22872108cc2b1f2d05de365868282a70dbc51b413f82a62cec09f8ffb07d23fca0a9c21907ca3fdc1f58fee827f0fd41f1900e825b2efc53140df86ea0db453740dd842608445f940d9996e269a04ac75f125e25ac297894680bf1b742ae4041884a0eca003c2c5000e010441482d100be348c2c38393070a0e0c3dc80e905d2035c24f859f1b0d017e003804119a6439c04a805f120220a4003804121ce334c04a805f1176438c37682ef049a190c6a08d15064a00d41c283832332170c3784095808202544808024812b20a4126804121c604a40038829040a2d4202fc575027d010606c86c5061a093406c86c5061a1c1c37f805f000e357c0208c97046606bc1408d41040a02548508005006a0e141c18b9b0f8a172204ad14d0f6243a42d7828700c20e34112839303de03740e48095043e10d43b484750439036602f8007124a03642af827081b31bb417782d121c620a463a8d1f0652175c68a406982ee01a205ac5570b0615a202fc00700be1ae4362830f016a43742fa86f708da347c6608427065102d602f86c5061a) (q (ReplayFast.packedGroup 6 0xffa2e8c07f0a92107a2dbc4c9113916c61a08337138916862c387b88b3b1bac31a8325064e096c46c45058a0a095612a91ca8aef083c8a380ef08c114d6318858310da096c0ab40eb867a03aa1a7c55b069d14ce47b803281cf0274073452f867a2f42286c81d065114066a485a5174d0cc61c08330858b058c16289ae89f3162c0998df089bb03440af8805065113460af819c898b057c0ca449781461634665849703cd130e091894a892f0404566448b993200ec7c88d58890f04bc89944818186154a1f8c57107e111f62cb8a88809b01344574479867a416223bc8531afd11be19e8341131d11ae19b8b388887493c87b825e83b30e1442f4189866e2d9a0c1c18903060762220c3370a6510ee1768308816f1ad405b4413805e3152104c2091275090e3218aee841b177c12140678986019a0bed0a1000a121c8b08707041a16b428685cd0dfe0b0c04f8569003e1b1420986b90652005c834817d1abe1a943088648807b453401e4437877e2aa220dca7710210f663328d6286d7175c58d43698a6a241a1b1c3690fb10d2e1b5895a852f205c52e42178dbe085a08bc1c5022d023e1b98365131901568b1861501550036414800d00aa17fc14b88170dde43bc1fe85d70bd617bc31f86d707b244fc1de808f0c6a1aa41a5840d251214f46bf88350e562a141b18a3c881b1c3430891c887b3003402a88290dde43bc2eb85ef076a18fc9428549251635fc0b0882f11ce1f4443d84d8866711ac52b408f8bae17bc1de913f0dfe185c04742b182c23ba4661855f12ed0a5e006805504d317fc17140558dde01541998268850b1aec47b881e84d30f6413486ef194509a60068829050a0a5c142800d1052106c2068268850b003441486ef21de1bbc006828500aa0094414834b076a18fc6bf882f106a1f4439582b10d2e1a74108912d0f8d0a1602a86ef0b0e009414286490e0110368c0855f02c209c40cc804b1b0600ac60043d98ee201521aac6ed02c613247fa43338b1600943248cbc856311e419987cc84b309648a04285825e25c202ac00d10521bbc02a90ee81d70cdc595405580aa0034414863f04ea0ac4075865705ba0d52075c829001a015413a82b105ba0a1431f82f7207203ac1aa882f105a202c3c88a6885bb40f419984208563015413a800d105218fc16e865705610e6619e833711710ac61588355850a28f4075c2850dde40e441a86a90e920cf407542dd9aa20152158c53d25110aa636d86d9127d0a6e6998912809b01341cc40eb8cc203ac15442758ab60d5211fc5831a22172a11ac337165d0156414800d250a015494484bb083618fc6bf882f0fa20cf413a4055847e20a4006863f0dde0ac432b823506960e1c1348055052f15242db42358ea608d414d82dd052d0ac6414800d0dde0bdc158434b916a0ccc1a58c3b17f10d2e332865f17850ac63a9926321dd0aa65ee8661177501562aa805485374504376810700b608248e9429792a617ba11fc23f001a20a40e7863f0dde16dc5c985490dae28f432d86610cd231ba142c6db0db22a8c5ed427589a2134c580811f076e298211fc63f1052003411f827484d31bbc92c423f84d2003441481cf0c7e1bbc3a982850dae106c11f85ef22761b2435d92890d5228f41a2916a850b05842aa855f0bde065e08d88e7032d09d636b81cf0dde20449428b6f064109a613485f10bde1aec364904b064908f635d86c9064a041c0ad823c84d3239c11f882902361bbc30c423f9052046c1da800d0c7e239c11f841b251508fe0b0855f032d08a619b8ab483f31b1c4848b0c820f1b1c3608c5681f717bc8a0805a81a7197c33289f2808b174469a400d801a14b43778045004a034c07d82d91946228428e8a13078a0ef4114808705521c54016828481f7003429680450dde0094069863f15ca077414b80fb0b1607e43588f1904ea1bb464e83c5077a04ac31a8715103e090c20640fb88ee23b467840d38f3e09a449e4045801a20a4377804505b60b6465189531142034c280823f045224cc324838101f5034e02282d90dde0b6c651895301a6249437f822881a7011416d86ef0536328a022c00d0a5a1bbc02282b106961ac478c859d052e034c37684c1179635047fa85a902c635dc08385d704860f4c2f783c50065041e32483d9077a17c2069c2b1001a0d2c78c86ed008a130429685ff020e034c0b288630a4e169c2f7410790520114006852d06960ac478c85ff0b421c1c16f807b0dda13043588107086e3fd40b184050be2412c352882907260ddc8ba82bb066e0d042d889c2880b0f141de8bc086ab32c438681612546218c1de85ee8697003415880450a5e2e642ee42b1808a160c006852d0562221c2e642b1826e20a41588583060e003429685ff0b4212bc4d68451012206bc38442b188fa17fc27c4045801a20a42218829001a10ec202852d0c7e1bbc1a58cf12146058443182b108ee0b7c02242b18cde0ac21a5c00d105210cc180c33719f507e609990cf0151041e2a78c1a80ef197c47640458bde2284280400d820e1bbc012800d00ee12b402282d91426328c45083c5077a07e41148087055218d4142802d0e2a15cc0b182c710ca105410d814102e60892163c6490ac50a1624580330bd6090c324422999460b6445082d3055e08fc324835483f304cc4528652808b) (ReplayFast.packedGroup 6 0x7e422e877908521b0c06587fd0b4601e442e445d88ba1b2c17c84eb0a82327a22ec7790ee6206c24c80d10ec61ff42d184ad0b2a408a0fccb6103f110a6373887b0bde034488186cb0179103e2f081f881b31e5c3bc8773103612643c0866710b204ac87984ad0ffa168c2ca8dc10fc5012637386f300721de401c81cf0ee2206c3c08667009217d40b380e3117a2a7c10980d881c7038c197877a82cf1b443e040498072206c3b98771039e1ff40248595042a1e0c31b8d68817b032c31a40498ffa168c2ca8d4b1ac100e69158901007202f445d85e710b2440c87086e7199a35b486e8393103a0e0c0248d4103e20b940748467085200d4384858f11aa132c20740498092064444c40bd807222ec31590e10342464488188590bc6179c1c98d15179635040f883770706035c074846708522b9401a80bd0ada004428588d5117e06ec0a082f1133e017c4cd40bd8e122f2c2ac884f09ca059c87e88bf05e226544cf8999133602f44ce43119796345436a4039920200e201fc4df04c200fa0d6d13b0636006c0168942807322ec3738039173206b486e8d6d072635041c185ab05ca3b6407481f306210c763f58888862307c4070913b1fb21272070c2bb01b607f424a80e0835b00e45cc88bb034206b41c9838305ca03a40f9831107060b9407488811a8216a4378831c86230a34188431d83e2412c0f282bb01b605042da8335030a008459c43118dce184c85488d483e716343dc41e58e7a09841368e22835b00e45cc858b00b30e4c1c182e501d21ee201cd0e10dce00e486e8d6d179633346a081f107260e0c1728ed901d216ac373912b00b2041c0ca88a31b4206b46c185ee835b11745148707249901660c7831b057606b406d8d27150500e645d90e10a5a1b9c0d08d4107260ddc1c1838501ae220407480390ada051c0398059020e22fc2d485ef0622183c1da85a70a5612e44054073828e07b46c0823900d319bc01e40399a820e4c870855900e60f740f888810dce00e408388ad03ca22fc0f984e700d107960a08a090e9a09b473c403987260e140d0912b1a8243842ac80730706035c07481f111020c6c01c90f301b60aec0d6831c80b3058c28585e100b2207a0b6c2030072079206dc75b119a036a067c25f019e05b22ccc6d30b3122263b782111a71202e650883f14e6412440591af13fd220e1dd83c30c6921f687088bb0bc221ee37383c509b60ef445948778d0a1a7c6ce80b11d1121c6502833b17a921b65f98be114de2f545c08b950f9e23ec5f5486b98a231a45fd87f11911219e4fb833b178d14ee56e8b0915fa1fc457a41d786762fcc5f080dd0a76075a432cadd067626d242ec595085d18863758620821304245da8aaf18d210ec6284853865e2b72277c38109de1bac48e48519d7a312a1b1cab106c631fa198c2f70662339c1c086eb1a2e0ba2420cb79066a288a41ecb6d066a286a41cc335144645144da48258fb649723e0c7c1066a0cbc4ee480b94060cd45a64807900e27ec19a8b44900f201c19a8a3f162a16645a14807939e264c2cc89f8900b3ecc0d08b99072636541c18fe68ffb1ff419a832f13c1200619a832f13b51ffe19d89ba8ffb2c9c19d89c08e631cc43e7450d8df2063c28647f192ba0e3c4bc450d85de143453347d997be0cbc5ac47cd96860cbc5e447c797e20cbc5b547c5968e0cbc5e647c3969a0cbc5e947c196460cec4de47bb86ca12223d0c783067627123cfc9bf06762c923cad1b924b91dce8028335065e1dca3c9ca19066a2daa3c8c5a3085d1e3e5cc80a30f711e0e4f2833516550346949881d1a120c9c068816681b327a406c863d07d51e063c0833b065e268a3c0c9d7156909561bb82548ef715442a189dc8ef31de419d832f13851de6594833513c51dce29b89de8ee31dc419d832f13151dc64c78335147511b623681b3836644ec8d2929283670c9c19281b30071087e10f84ac8edf1b7436f8c2e8ebf1b9c016825f0a2d1d362d18a090e991d761c2816506451d6e4668e3a88331b546a084188e9b05047d7473d9f0e099c710450b8a16200a39ccccd06cd0da64e58a4d06d22d6a394cb4f0bda2e4238fc5a30e151c7617d8b5e8e2328146238213150d1c2e3cd8f1e8e0715b487043e79efa3ddc1f38e1c8dfb06140bf8dfa8deb12b47cc8f011c5a06040a0406980d22822374c23b0e211b96362884e8dc7168c3cd84ad058205342b990228dab492c84546bf83fe017c0fe46bd8d8200d48508f9114a9172e2d1879b205d13ce2ab86ad0b950f0640c8ade827b1b9c36386cb1189019e0338715078204f4279437393722c7c1b98a5e8d6b2d3c1b28b9086cf1ad45638367163d1ad61b8836515a51ace25d8aea8d632cdc34a46af90a21e8a05ec0bd15fd1a9e3388d3e888b165c53591b0883b111420e845e817b1cf405e46a5892632d2351c5430976165c8724683981e307c5c38a791192305a340cb5b17662d9233cc337118514e629c88eb1292166444b465b8c7e0e4c1bb8383070a03c490887328c9726dc4df898b0b322702213c427070d191e1a089c08c730cdc1a089a28c4f42b44e1916f1375188e491871c81e303c406b84a305c907762c5813303ca02a4107819503ba080a310ca9701fe4a4a30fc2f90c3b096c8e445df99f221f420343ff8c7e46c42cb83772396))))) (q (q (q (ReplayFast.packedGroup 6 0x29341c684ef163e14540d485470fd20dec4e583430fa60584130810d0f1a3524794875902a102de8638b650b2a29342d1856b0212294c5984065804a29341ba8b650b2a019406590ef139613bc2a8821321e22c7c3fb81a90ec207540e98091022632fc5a0406596ca16540128a4d16b614dc25f86df02122cc410a80b712e60dfc1ca8b7306ee104433588f30c8200140328b1282132d945ad84bf0a6e293446e88e1071a13bc58f81a9237e1974340837b057a126c248837d04261d0439a8342802b06f401c8025065e005408482330276111c4688bd5097a0fdc57542338a5a363415f81610bfe218c0dfc4131452066209dc1bd00720094277801510a204ec0df8595160a2a7460b8421187d06fe3698d850fc6124c60b8c0514f206fc5c3413b807206f400a8109004a0cd4277826f02c209d41308233220609b468a89572392493c1f7863507061e6402784a9027508ce0b086ed04ea041c012823284c309d40b0897704c218145bb427591e609b42ff426f942a28144d081bf13b109b61e188830bce17e412942618dda058408382338bde0f0c44183bb11ce217c0d691c882130cbc01c80250f36168c2b590a3021207c46a682471e3e18147d8410980721e6c2d1856b2146372c11981090dd623cc32085d70bfe42a40ae82fc821300e40128108846700e401285a30ad6428c3cd8dcb02121bac47985d70bfe220c42c82fc821313bc851856b0b461e6c94b88510da609841b38fb10212181411986630e3e3f7c1818579107e1fb4327870e84c3168c3cd826f04da09842e58e7f1f9a239c82540bd9066051c3854015866a06f401c8025002a032c87784ef017a0cd436981f91342119c4fb40bd89821bb401283bf0b122cb40b886e9197e23cc50a89a113b2211c8cd892d0b2a06a487483e70a1e041c05e82cc802b06f401c802510a21b4c3cd85a304ea0d8c0f8910f0762005414b4363807206f43cd85a304ea0094369836308ba14dc57e8c0f1526119e123862c88bb06f401c802509de1e6c2d1827506c621443698d85107e1f8c3f284930d050d8e1df858919fe15dc2178814802b33fc8818589077e00545fe880e84eb009442883350da607e40a68573141e091c7d89191076239fc4fb8267077e21cc7e688f3209506fe08f8362837b00e40538b7910822c4463f86590da616541b881bd18a6150c61e8c2904ea15ec5db845d19ae06fa22ecc53156247041b1cca70a2909d6053803910822de432c81bd18a62c441b886d318d61ed466b8724837b2f2c5bc8b1106e231fc2ca86d30bba31ac29b84bf04ea077467f8859037a227c5db8cd706c510a6331800e884319a42de43b18a6e19a424983b086cf2bd457e8a3708762b4a13ac2c1061a0ec2111c55b057e09d20dfc4bd108a1f8c82d83b5037d032e1a785ff04e902de92e876508b9029e01c863d01960cdc053881123fe2d7455f866704462d1c86383871afe02dc17b857b0c45088e3488bcb0bba248c2108f95001d029e065854f09320cdc31e82230cce029a111cabd0b2a2bda0b5c9f7066a2d02065c63d0072032c632816b16da2c241b886670e46206434b866f191105ae01c80cb02d61a4466b849918ca18f4111915d19c9088e24c8c650c7a088c1f5869d06ce0dc4410857b16b61ed45a74223958e2bd43978b05097a165457585b9187a28dc3fb8ae90b1a1f443f3822282d7126431e86911b1a07e43338b8f02d616545b241f9958e0cd44da40cb8c7a032c01c883d16da1b4c58483711612199c3488bcb18e61774672883f0f36318c24782c10fca42d4208903e81971a4406582e283e3214c56340cb8d22032c5e585dd007218f424c869101962f2c3cd85a303e21bac0ee891d22560d9c0fc86d3096e34bc58f81a9149907e624c863d085214dc0fc8afc885316e43f187f70cce1f9c51b8afd160a232456941f18c9240a425684310b120efc67f85771615032e24c8691007207c401c84990c7a1a4421480cb061a05ac5b289cb0b2a15446b4416b8da620e2065c5d717520d9c26086910b120efc45680cb0aee440c42d8cd702d63392214c4990c7a1a443248429061a12b46e2883916e62d9436e859504fd10a632483bf197e328c8f0887683e305342b9879b0b4607c481143c18db61b6462e438986722bda024cd7f106a1cac338869a807300e41c4804912021f1a024c03907120124214890124560f0486e86130f860cbc3ec846716e10f0601c8049071210a4480922b02d22fd45e98b2f120a240c1e090dd17bd0f062a183c088cf1ed422e86a28783165c3da86a31b6a215c3ee87a5093612443d191b10fa21fe433e8b950b76047c6d343898072119c91584290f8a1b441c48559155a199c391863d065e0f045b3455997da2b6431e86710cce1cb2233c04921ba10a424c80392456184c23386670b6a0cbc2ac8ac08c27150c29b87cc88cf119c24c863d065e248c5c744679062119a2dacad515ae2b6c2cb8db48b4f165c24e4559808612722a0c27d1fb5137e13c921d0bd112762dc896d2451119e24c849d0c5e2acc233449d893a2acc8d6890a893b1a9c233c1ff0fc509fe338827e88bb215c3d287f9088910a64e48049807201242fa877902ce1e04480881b0f2e18f40fcc66707d503662ca87fc80931c0c37386f30072240402480d90dce00e448080490b16) (ReplayFast.packedGroup 6 0x20cc6328739014e01ec420863d19ca12540b5407b9a82161402a80719946440c64b8da108bd01566d790ca808b000c05b801300121ce402a80030042221c6a08bcb0b0600fe2d685c88043160c31d83bf0dd2325c40740038026000c21980450006004c03d82d7014a03b44ab80f1008a004c001807b05ae029407680210c0a046c45185ef07b61a340c6818f036100860228013000601c403d82d7014a03b44ab8553015633340048021225606148a388a1015a2ebc0c4803f152614c4543418982422a1c76b8a78830b0b5c05280ed12ae0e4c3838553033e06542df831f062e0e5c5d7848d0d4232bc401832d0bca1d5a076ca4704bd00862e48cef0b9a0b5c05280ab199a154c27f8483015a44ac01040ada28e06444508cf30d1a17ba010c2d700421d4c93340218bce34241788a791b120082052c2890aca04dc26880f080f7011400980030b0a12942e2804f22ce01c422c8c7b090613142a9407180f60112027c5c5094a292484183bb0eed011600980030bf60024022804f15960b92027c64901da013c3028393035a0cb2027c739199a0c34324830701da3194056819511de1adc17840458026000c2fd80090c92011402780710c0a18cc0ad8562809f029400c804f0c6501c6009800900061ce466685fb0c92011426f858518ca2f2c1ce83c3114206540ad863323d6350429485ad19ae1a7c2e481d3091e34da022d20d0c89000e009800309e601140c28ccd001201c403dc0bf090101c60a3807b037a22fc47780ab066a01c44948a4c830b09042e240458026000c2798147001220cc6328739199a011427981470b0a19245aa90ca828b0bec2db40038012004c39c80031066051c02a83f105be06f4288857100f63bfc0c28df880ab20cc0fc80a700aa272c123818880ab0cd41b48b4e8007004c2c1814505be04dc0c080550e12332436086c5044a06bc0ee8002830312941df9079192e31ec879417f895618520a2c0130b0600241c98383070a192421b8055108218f46a0852901e23b641ee85690eae05146ad86010432060478840cf8c9210da004c013120220140098fb32232051c0d0860f120248ac6af81a900120c4442c9191124e0ddc1c2881d0376151417888bf133626744c48ca11a1d00267d99119120248ac0d090e11abe1b9c4408393070601cc1bb8887060e2f2c0a3860f0a5a0e343848ae50b7e44ac06781e505e20aec06d81f50ed645e410a800908d205fc65082b280130fa40a380090532122418e86d3147d0856517859b1459084e19a8b3e8353004c480922b0351077642c80d08353161488c90e11abe3ecc5e58d41110216b432285c9224201cc20c41718aae05c20abc58302ad01161868045015b2aac5588a790c5e19c41324045861a077400480ad0d3e1a1402281a91de1077620181dd097a0f8c58241dd861a084c04881dd13ed084e4da81dd8a96095a022c69f19ae31f463c8b05008a2e8a0d4c1a913b22e44392854b075507562b888330a22051c0ea41bd837a26d20eac69f0d0a3c8a0e9cb1118d6323c5db8c910796150203fc41f00fd06f64fb8147106602ac23889a083130dc4369870520aa1df413b85ed19ce27620aec56f2186051c4198b950e223bfa086c2470875029e420866703f100e61138a0e802b0e141aa40138072029c009863f002a043409d802502ba032c1198337001e2afc331842682bb004c00a8525014e043405b8189016e0f0431f9039105a1f6c19b8b5324ba2d7209dc33723fd043619b8b6a802b043400a80130c7e00e436b813b21de00940e786a901964a14190866302a30cf4114413b802618fc2a78d7f105e043400a86ed0d9e00e450b80250c1e1c8c5b7801500261b3c31f854f1afe20bc3768a17021a00e4012860f0e4603d413a86cf1afe20bc3078723105a412419b800f0cc61efc7618abc821b004c053810d023b0cf411a410d802618fc2a780a71afe20bc0f480150d9e15ec0868723022b0cdc2148ac4821b2b4419b8ac4802b004c2a7863f002a02dc36b9039106a20b43a490490fb6043494480eb23620f2c2cb83770a0a13f2086c039002a009405b80130a9e18fc27786cf0dae40e4417860f0e461b5c81c882d20920cdc00789230cc61efc78340f58c72198c03f40158026029c00a80f482130cdc5a640f58c7e153c36b9039106e0d2c07a8a3c802b029c00980150c7e153c36b903903d220dc3ba81fd19d6042419b8b3e821307f431f86d7207220dc3ba81dd0c7616241df85b9091e325c2304015814e004c31f81e9007219242a786d7207220dc3ba882d0fb6168c0fe8ceb205e005459e856a81eb03d457987b515f503d63318c4f0f6a319a00acc21181a497460a4013807200540538c8b002603d401c88f30c8217fc02b815d04a617e441e40f5807231cc0128aa516122db440884ef107a091c1118c470466047c6a48d43138d004e00a8039014e322c05b80150072318c63984bf0f36029c64580250dbe2a945b686d3161225a44b28c8507962044277824717560bb40d4857d0fd21fbc3c487a50f521e144e385070ba617541a88115023a004c07a40b78dd623cc32085ff18b6015c7e340658dbe2e5c48f8b16802b00e40de8025002a2b1c5b28a4d0b2a01946328b4f218e30f45a080b702122cc441586630d51042601c8b65169e12f48638595004a)) (q (ReplayFast.packedGroup 6 0x17d405a40f18dda18d45ce8032816b1924100886f00d200cc0b180470232097a034c24f078a328a029c05307da0fe47f8403d80d200f400180b50bae03c407a8ca301da03a42758707072602c428440f599b232ec07a84e1022b239c0cf40f58bae44fc1de86350dd613b442d87b704b6239c01a40f1800602d42eb913f0dd6168c01e80f1005a092417c911701da003447384db0c121e6c21740f1807a01a405a80030b4603c42728193016e1cea020c3d1008103c607485d7227e01b41de886f15da090c383839310062be2036c63512c601b401940cf87260e1440640b5807a000c03480b5019d03b62ed82490bdd03a6363913f0759033e66c85a30c9212b4100886f09be1edc342842d091a06640af880c816b00f400185a300d20a74324820110de2cf426f87b7016a02de3cd8337124502d634284ad0c9202d431f869f058240aa05ad029203241b41078191115501a601e80030b46018c03486eb0ae605346e5874b205e02d431d800d0dc502d62eb913f0bce09244b1823b1b5901a601e806300d2168c324814d10e640bc31f86e2814f04ec41e4069807a15ca031c3390f3500f6373922b1ada018c440868500d210d46f3803c80d343843738d6d1176220419880630fbe168c31588150e12139403480a594120cd44914069895a1bd437e8141143237040698ce480c748ac34286e71ada22042d18063085e10d403481fc80c7000c91590e10dce35b445d88810726018c198838522560b642d188150e1221f425684e5209603842f1888500460bc445f899480c70e4c1bb85a30a5a016440a870909ca165c10b86f50dfa050202cc6850b4610bc21a81fd0b2607fc336839e80af319467240478dda1c7201fc3b706bd008646786cc8027126424e40038026000c3778021007e157c0b082bf0aaa003404187630826015c2f7802500c500fe00186ef008e009401f40558796100201fc03f000601540e78151102e19a4944863f0a7a0e1a02ac03f0006011c05b80eb251214f400984a5004218fc6bf85c5051220b42c892a52509011e001803f02a2047433392890db618fc29e9239106a1cac0239099102d011e01f80030042004c02a845325124a1425d811d0c7e011c07586eb00b101c619e8bd680b31bbc944853d02a2047433386db251628f41da87191946121c75c825280ab00fc0e78003023a4a2429e81510cce11ca027c5830aca06e41d683bd09d5011e36d853d247220b43ed88350e9218fc1e5922d0ce2140c12a8602807f008400984330042000c009803f008e013c18080030dde0094274404f85ae0292023c013007e000c3778025009e17145f3801d07861ddc425403f80262f2c01f858700b100fe0098021199a183c001863f0bf60c0401f83af070d00fe00980210bf6000c377803f0b0a350402a8070807f011c001863f0dae40e441690490026161408a8667007e0cdc560404780061b5c666860f219900fe0248ae3245100860018bb10006004c01086ad0a5a196a010c0030042029c666803f0c7218fc05a80470dae28f419b8669089502d601f86390c7e1b3c05b85b1016a1144257866901221c143b38183066e192a05ac6d71afe28f419b882d1576209432340a780060084009803f0dae18fc37780a7008e03d451e40a787e205fc0c0403f868210e2010c003004218e40f486670dae18fc277860f147a00fc023c0030026152405a8ca4807f1b3c006824508a218b42574021802616140018cb90c1e18e40f486670dae18fc0108171178a3292010c0130b0a000c65c860f0c7207a4333863f0dde00842208386804300840674003807e000c00980a71abe457487781f1004a157c0b082bf21a6208c1388c37033231949298667008e12f40898123103e1c943aa84d7076a17ba053c013014e3ecc001803f004a0b8a053c00321de1e0437386f7120218ac321881b0012029c05580d78b361ff2022c04510021ffa055c79f066a0cbc4ef40a78ce2199c3e5407b8d520a5c1fa8417065e2d92022c801164100fe0018013007e01ec022855f057e09a2041c5ff02c2328c80483c31106472412d8611010501ee0098003007e0114376855f02c2088c08381be80c724e40cc405782c20b1a022c003002600fc7d9928f14ca07c41718045091e129414b866900ae494c1db8aa10e7e25d202bc4a30b0615944c285c702be16b2022d28f03e2073c0228289052e494c33484bb076e14c453940458b8a20ec46585ac807f073c87787810dce1bdc88c89010c56190c3e0881b0cce0a7c40c8adf00131e0c19787a08007004c0018393173233341c180f11b0e002401dc59f1b2a03a406b40098026000c5cc8393070603c40048d87173200946a085ac8007004c02284330026011400185d7001202dc2fd803b00ae00fc3838ca30726440c42c80b10c0a24dc4018194807f004c00180b70076221c6a08bcb007d015e05b88871796175c37590a90236239c0ca80570e0e0e4c18b82fc80af350401f403b8026011400180b70bf62f2c2eb86eb0012350402a8ca32206325c1eb90790076018c3144055816e35042c28bcb0bae0eec1e183d700ae41dc02a40578dd624e45fe88f704ba069c1b740558dd606542ce831b0e1208b43144045808a000c0048013016a20cc0a3807b0bfe23cc8818057078e161402a407b8026011405a81470012) (q (ReplayFast.packedGroup 6 0x40c0bc416382c6085c3ec416385e2058c38b849d1519002e0c888a30a5a22a400581ed21d210bc11281c702c62a0a005c6e711de228c2f7818d0352002c2188177084a234a005c2ad0016014c0818a828353476c01788a30bde133c490870903521154081904b02f106a6156845a831b23bc0af88a30bde063418c82ad149e002c178816300a50636373904b23a60c92029c05318ed03d631a80f481c703642ec81070bc6056c0c8818f057200ca06cc3bb11060f0c07a40b981d22724324806910de00cc3db85b302b645341b584e3033100860108015245643ba010c0150ef20084020c0e31036126400480d9093900e63bc80e30932169c0554021802a002440d8779093243bc2fa80ab0ee6169a00ac00305b6000c00a8041007202e40208021002a000c0c6922b095a06a465180b102c248ac0db88a30c3106de12785d70bd200cc08c804724be36a41dc41a9823648ac0d3c8e70c31063600a81470172175c915804100421bb400185750276328c1278145098e0f4c6bb85270766120c0b2880c827715d46c686ed000636bc854811f0856093c2f38849006632bc1e986250632149a066c0cd0d3d03ee1ab80cd83d219c42d840b98082005400180390082008400a800301f6011c05c90dd02c219240ae870102962be205cc0210006010400a813b017201e41c98073118102e637680fb19fa12b4127815d0bde438408388af0a2602e4066417f895a050415d413b895a36bc09d801d02fe19242ba803682ff22ec2f3817f072504ee09d83c6828b18d401982ff229a05120c1c6c70d82176407840a7849e02841c0803c8083008400a8003030648ac020861f02c205a40c180a70306175c8ed922b1946062426383d311460ac483986188313175c8ed8635046e1c1c0c2c2ad101d029e2eb91db0be61bb427a83bb110600cc42f823709920e14149907707be43a410d880d0cea118c1ea8751050e1ecc1cd83cc8083000c2eb91db0dda051c6c68575014e01e4215925f0082092417c825b041a13345a58a97064a0a2c28d851917420ddc335847f217243ec41940418bae497c11b80330d96220c1e980410cf61e9c0b285a88307060c2bd90dd01421924100888f0c6a498a0c1c1830c9215d4447841302a1060e37690e10342028403c805d0bb60be4076818312662dfc19480730a15060e22684570e1201cc002405d814245043ae80470066207c1dd805d09aa0f3c406405d884a2032010c015000601740108039a30203b2010c05d004248ac2eb86eb002a428c2b580390216228c0c18ca30162008400a922b0ad601748518b7483071bac1d083a30332047c2f38db706360c6400283a6823f12b400688e7023d042e0858d831452493465180b10855042e25680030216093c651800d0096047e16081b6821700cc0ad8198807315ac8518147014e00e431f8ca503d235fc41a88370e561dd41a084ad0282189c1f2811f1e2d017601085d70dd648ac00a8003214615ac02e80bd0216092417c80ed11ce10ac1b6410b802a008402e922b0ad6000c2eb90a3017a28a48ed80330776223c12180b1033d02f62eb86eb02b62df405888e719450176915856b2146175c00191db0dd601e4215805d0c6a0c4c085405d814e223c31585a300c6017405e8e7f07f20e22085d22b0ad6428c2eb800323b601e4215885b0066042c0e185a300c60ddc33f80bc82b317a42f886bb049e14ca07dc2d304bd00f607680fa804300f400a80210bb2228c0ac86490bd60606058861882b300540108031000622ec0ac84ad22820e4c0bf85e7016206041d4858f24c906062c783b90e1105fe00e8031059244e20acc0210bb20eec2f780b10dce000c01085d9077617bc68a803d002a228c87088bb0c560e4c0ca8377005e33340e0852d03220c5c06782ad084a116c247847b020605e40ac8217152105e654a8345151505660ac81638b2a11f20accb8f0b72197c3fa8a8f20762a62010c03d002a000c010864902b205741e3877f024505763248201049e328c2f5914100a21aec67e88ae82b319242b5815102b6158c058819c82a30804019824f0c6500861ed803d002a000c3738ccd0042048c00d824f02a24504670820f095a03320a8c01b0277093c0288b631181048e31a83c7024500863738ccd00060284010814b072600b489d88f68143006c12780a119c1008637380030c6a0084091c0ed01eb00cc0ad88f722760c9a010c5a31176179c4738021009307b42178a6d045d008645d85e10bce1b9c1b6802107061d7a01ec0150ada182c02490e10c92223c01e8039814e430c2b78c65028e0cc401c83731066165c0ae8f1f0f9e1d5425990490e4a3c5c3d1869310810176861856f0b4602f431f822a8093051c2b6860b07b643843248b55007a20cc7908f0f07e637e201ed0e1014e18fc0f485b10932012200ac003007a17d407a8069002a1c342ee816107a6076200ac5f501ea01a42eb84c10dda048c42d863500ba22dc2768005002a050a091c0f50bae130411d83d315da1c1c1c988030395017607a85f500d201e42eb8ba909821bb427a885b0c6a1c1c8a687b121d2048c2738143194603b42f480f302c6011c2ae8cc10232086c3068da905020e1402e81f702b210d416c82ad050e05e489b82b7043e108c8af4123997e05142568033082a092400682c081eb) (ReplayFast.packedGroup 6 0x5400180250b1601a403381330152194c576820f22aa41d442d896309b603b2033c00b002a000c012814d0ae6018c2d18067095a1b8c81183410281019e2c5911700cd015e005801500060094324820100ae15ac03680a5095a450402d88e7004a1924052815d006d0296447810f02a101b6851856b004a05743248b550856417c032c4ad006d015e0128649040205742c5886f01d21c540198573024e056c27c897e802b000c005922b120222ec870862b0a5a2e6400a904107263334067801b05b20ddc05680558026015c3688065183a07f46418c610dba0152032c0590cca019424a805e80cb31745b38ba518da0d9443a4059983230246088795235d015e6208a1117fe3114332851e8027015c564801303fa316461e8c0c8027004c0ff85950ce21b7424c8699180d004e14880131815015e5f7876f1d5a124c24c8c02802b43842b680e700f2029400a401d86ca0faa00dc0a303e500563c8884e8017000c00a800b120243bc00d8161003a17fc4798249022a02c458c801d00360054005890121de000c2ff824911e60404085401d802a002c48090ef0036058437681070006032c00e80ed0bde498c17d915b0301007600a800b1202006c87780cb02c20074016893911ce065200ec6ed01b2046c0d3401b802a002c48080491022038c00d80eb003a1bac47986410bae0ed42cb86df0d5e0f24705401d8016240400d801501c6012402880eb0976204435187b50fba1e9441b88570fa21fe487684451a9a134a00dc015001624048778003003617fc47985d70492093c1de80e90f6e01b200dc0150016240402888110006006c0168249222e2da400e4049a5124a3a00dc003002a002c48090ef1022006c4378b3d0f6e0124127803302b62be2024c05121de158c00e815b16d1006e0058901002a0144071862b00350076006928f0b2e0194354401b8d52106c339806509ee4a3a005c00b05f2000c100801500360074877861d0c91007637682f90402092432182591dbe0ca4192828f051605941c5401b8006002c17c8249005a005400d86eb04b608349498329064a0a3c145815f0715006e00580030402192437386f90006002c100864901da176c00d8015003a46044e4887b0ef201e402c80aa803b000c005820101da0be412485db005a006c88b814b0c921b9c00e4021a356003a00ec56d11ce22a4024836c8017002c3758021002a000c00e816100ae35cc408810b095a045414b819701e104561a7853e82171bac6b981610bae020c4988199114628a40c488e70e89015e00a801d0042158408582971022030424c855b18ca14b40b0800b0bae1bac0018057194617a4127811d098e045208ec813006618d408c80471b520b1202bc66518ca015c8048caf049e0f1c08ac3d3060a331432b859107b1015e31585e7001a3f3c02b410b8016175c0018015003a00842b080c1102204046518189098e0f4c1d9841100e207ec35441018bae000c8ed856102c21bac1dd888310260514019859d023208dc232810103260a4c038809f0f5d03c691080eba50a494a038c071186d02e61dd803302b649340cc401d8172002c37580f11ae6005407188110bae008408e8297095a042c00e80eb0c564024058803681d703043328499022a03ac1db918e823b005400586eb01e235cc07180b90bae0084001811d2012223c058815102b62df208ec81101821264632862b0d52197c3378d3f1f9e2e249444115a5164a3c65a925281e302e4005922b0ad502e600585d70dd6008400a800301d244fc4e488110182126405c8cd9052e12b433280e31b7e36f43a58963060a195c1f540e390220b7429b928e8173000c00585d7004203a489f80e30bd218ac296801513922044060849901720a5c33280eb1f9e106c57b40eb8182296c94785971ad1038e2eb83bd09ce01b205cc9c9002a20445a4841b0d5216e432f866f0d61016e2f485d902b1014607591b317ed002e0108015000602e400586ed02c2498c08386cb0d8a0bec17b8a290cae0144408864918ca03042b185e90332126412780d90a5a03c414b83a10cca33142c887e280a305842b081988017000c00a80210172002c851856b0c92137c028915300b5030608e882280b71eb426889ab08362c0a028c0c101aa12d409f88a10f5900be0988e1a80171b9c37c802f0006008405c800b08e9012e68b913b06b500be01086e70096000c05c802f020e17bc12780f511462be2017c003005e0ab400a8021009645040af85ef23a6016a017c8ef0042063c0c88015000602e4005858f11520144513873b005e2a0a028d1970e11012e0058003004202e408d81150006005401080b9001642a437380e30dfe0bdc434884904b20144025832922d20abc0a7884d0245038e0018015004202e4005811b01c6065416a88a08247046c12782f1144e0794197838f147e291475b8a4081c723bc0108191002a195c29680030172002c08d83b51152038c00e8123226a45041784123944e0fa4199832f1535038e00180210172002c25686e70246093c8a080e08017438400588ba805f0cbc52085931485002e01086e701b2000c05c80e323b617bc07a88a315f2005401086e7000602e407191db01ea228c01780d90bde14b40a7815f0322002c37f82f71302133c49084b908920d741b08377035a0aac22d848f02c6)))) (q (q (ReplayFast.packedGroup 6 0x8c46291210b7e0bac45f8ca1055a00641d4802103be08e423480d30dba19c469c808f0c9500864c889ef13da0c244dd4019828e040c0408052802b03b42f788af0d9244d400c92928027240488c85850e12029c83b80728023068488c81470dce24043158daf00224604854914103820e4c9498377062e22fc16c895305e2267c4c8899b092a199402f4011a232161438480730725002e008800b004a00bc0098003004200540b0836b001600442f5824f0162080486986ed0c32015c23283d3059e1e62017c0030042004c00a816106d617a4100800b00221bb406c802f052e434c01e80ea805f004c00a80030042080493186cb0022002c869816106d617a437685eb049e03d41d080d905ee0ed416d8b990f321644774852d048a058415885a9228e03540ca844302260ddc01780370cfe32146458c7321d60734644403788d6307a017c02f092616e43fb87fb0f0e1f4439584d90e52042410888270c7e1a52017c67f0582308c6718c290dba09fa010c0110042190401787c90022000c0058013002a175c076824f00b2434c0758037008101660b086ed00ae0f4c5cc805880af18d401982ff09920cac0589074806f03b42eb81610dda34840c48e4f07a60162017c0210026002c00a90d30022000c2f388e7005e03ac01b8041852e00f64088cab00e100de051858d07760f0c0d581e703d616741ac84c2805f179c1da86410be6434c37686190af61474089812f005e341c1e3800d07a60b041398591006e307c5d58c8b188e2db433287ba806f31942dc87f70fa2136440486b507b23012017c0a30b1a0a34384402180160044290401580060054100801121de0b6c009800b16aa00842eb85e9006e12b4017841524be101409d40378bae17a46248496804300540018b550402004487782db0026057405a8575082600cc4478064802b000c00890ef0026002c01286490bae005407687c9049e464401084ad005e00dc20a857524be00cc1e981b0806f000c0058013002243bc01280150f92093c010919101da19242eb858b17d204ac01983d309aa00dc11b86ed007a18a424286f0807b2ccc4a24037895a1054017c14106820b02010c0a30b1a348416c821e802b004400580250c92175c00985e71b5e005400684ad0582105492f8405230204ea00ac58d0c7615d46c6926a8023004c37686f70026437432180130bea240400880410ef10046001801501da190c00580130bea24040e290e103422e648a0805d008e43f401b824f0bc600cc2638021008e00448c884ad007a1054017880302de27c44fe83b700ad0086009800301da4504023800b034200dc1278033098e17d40089191173243f448090e100ba12b437681c500421054017880300b20f3c0674059898e1354343852a80af39841338fb8805f0e341918513054e03947288057005e03dc6c4823080af3c2c07b8f74806f03b42f788af013a060a00ac00b002617d400180150ef21f0424b804519561ff200ac013001617d40018b990342179c00a90a921fa190c8c090e10c0236bc2f0890122e200dc1c9403d82820cd44f38792806f1c1c8a0850b117e05fa010c1410932124c10940158b1a1e3a009c0130bae000c01e85e9076a40241278201002a008402488110dd600dc00580e30162015c14b805909421a940754059a012175c2f486eb18b602c42b5886f09ce2f642ce4057967a15ac21580b8807b00540108811002600dc00580030c8200f402b8297095a0164075856b24410166076858b02662fa202bc00300260084320803d002a2044060849901c60124005843f08222b9c038403d802a008440880130c82030424c80e3006e000c00585e711ce00f42568415023e213c2b5403d8bce239c2eb80a30c760eec1e1828d0ad6216c5c684ca804348ac009c037002a000c0058013040200e4010803d00a2012426f83cb004a204414b8493018212b4317900e807b163466480d88073080402d85f10bd244ec127823c804322ec009c00b0a421b9c37c890100720ddc3158037002a002c2968567007a0b0c8a982e723e6030c3eb809b07ba004c010805303fa016432f84950d7d00f6001800b006e159c48086e7007200542f085e704b223dc16182e7017e026414688fd05f900e60058521006e000c00586e700721be401e86e720960c8c8b4818f055a235a01cc9010dce00dc00a80030bce096447383251106438448084ad04b222a40704037802a43bc37386f3002a1de4877890110361b9c0558009006e1bec2968597184a215c3ba916f008a10dc2b64037802a0024877890110361b9c055800300160f2c01c840f227e01e401b921d0bce0ef414382590c6a231201bc0ed0dce162c5f486e50365005600a80030016015c37585d700ce15ac851803700c601b480485e9195e093c1e38c5b074202c4846842b033a0c6403a406d80160054012806d11ce02c43e4406d80160054001802500ae019c2b590a3006e018c25686eb0c3210ac5c6819d025e0e4c18b884901da133c0d84063804a02f424390770b1a028c20e842b090e163405185d70dd60b4c16c848b1b4a02e40364037802a019c2b580570016000c01280ad095a018c8048b55049e00da031c0030016005403380ad214618ac012839300c6186c37140ad8662428c2b580a100f24a62036c21f0f39019e02b85d70016) (q (ReplayFast.packedGroup 6 0x47d9801100920064060801b01d612ec29885d70006008480485e9049e00b414b8caf078e09ec1828656805b002c0008fb30022175c00185e9076a1b7c375888f110605440ad8071064e166c89683770e61008600580011f66004402480190182006c07584bb0a6218ac0108297076e09ec9458fce8043008400580190dfe0bdc8288cf68043002c0008fb30022012400c80c1003603ac25d85310bae000c32b827b052e476c01680bd1452067c107907301de41c40109078805b004400580011f66030400c8049003603ac29884bb0cae09ec14b8585005a1f242bb80710dd6166c82786c5085e0d142e080f8805b002c0008fb30022012400d80eb0a620ed435480710cbe2112011c5d70bce0eec441859d10b649f4203908520e605d401940218bae1bac2f388830bbe02e200dc00b000200442eb86eb000644fc027803104920be412d820d0c2e0c9426e8c9a8033002c00080190abe05842aa823f037d006600580011f66004402886370036002c0008fb30022012400c80eb0a62014437083cb0042008c14b83b71c162b8c20440238dc203ac29885c50b22424c3f08749162e1aa2010c5310b0a0a5c03883b717c9006e008800b00023ecc00c80eb00a2012400180c10c9200e41da862f002714c40094019801600047d980030b06159400a82890b8e128c4c2820b0b59005632480690402333a008c003001600041c98385071a05a42d78011038a168464a801b041e0ab411281e120ea02bc01a81a50eda0c6c89b8d968023000c005800107260e1466685fb086644ac00886eb0bae005400c90090bd202c462d811b17b10066001800b00020e4c1c28ccd2256004400a85d70dd60ddc16c82d3019e0b6c2fd8433071a3ecc14e862b003203b43e4824f01620ab4010815b06360c5c01983d10c5219ac694852d031e43ec1788a93068a2a72010c5d702d206544518a29020a216c8748225050606bc8f380848033179c8c08953115d0056067846307260e1416c82d3199a0b6c1c681690b5e1614050849f0e1241cc2e487b1044a01ac241817d031648dc0f78221050e1c9c3b48061043a0a02008c2d907260b6c2fd8fb30c921adc0ae803904020a148398011195e046c66f8195006a200a008c6ab01b100060058003002200046af90ef0032402400a8587173232e44724015801600046af800300220064804824f21de0b6c5aa82010bae00540a38145098e0f4c31282cb04ba00843a78d768043051c6af90ef005a00bc0f6863f10650056804824f1aa6005402381428033000c000800b1abe43bc00886410032161c1c98c95173232e416988810d7a1b0c01d86110636330a00cc011001600046af86410c5643bc00185d709de00640a38021004603b43e4824f2322051426383d3005e35dc2cf80ce805f051c6af90ef0a5a00b40f6823900fe20ca016c7090b7e0e4c2858cc28047319431583b50bce0034420816b10660dcc33287250e461d540d184d7097a259c63e4021828e43bc2c280a10e1201e40f6823910661744652401982e221546a986310bce050c016804c800300440058003000222ec8779009066200645cc88e48033002c00088bb00221bac00185d70bd2316c804824f21de0cc45aa80150a2215c400c842b10920c541c94015a012093c2eb85e90402160c492886f189203a465d86c5229a00cc002831b0222098c2b4400180221bac00580030c8643bc3208331002a161c3568393192a2e646ca8571026e05b400d82250d8a0ab4194821b02e6003430682b500010056008864321de000c00583310c82175c37580150a2215c40a38019004203b43e4824f232210ac0118517072600cc1c180cf07a234a431440238c821f248c890ef07260e1418d9135225605ec0908206804331941da85e7001a21040b5929706e6199453988068033161405084a70e11005687783310c8218ac37585f30b06249403486c30d8a453403c81a5002a006489c82810bce2434278852d0476050c310842d01e603fc308860d07be001410d828700020ddc3de8651226a08943998aaf039206ba00cc6c523ca15740169292802b18ec1df86e903090046005800300221bb46af90ef09e600541008b5505b645040ae875d008e33f40c1803321fa17a426383a10032161c8b8401989e61bb41c980730e12200c29585bf0a4d00566af80148023000c005801116aa137c45d90ef05b6057400c80210ae2076c3568b550e0232bc2f28147117614442b8842b21de0e4c401817b01f61a140ea863f2065008649280cd0d0a10d200cc8bb21de0b6c2c284370e1214442b880cd0d0a3732008c003002243bc00ac2db0c910046001800b0dce44644808011192a1a1436086c5002a02ac004881b079619c46d840158b0e32e45cc82d31b2a05b400d82ad065217bc8c0825e80230044055800b22321f0425d800907961b843b881671202206c0a386e70df214b431580030ce2004c1da83b701da01142c28cb90cae005412285e3003200841bb8d81227634e4462865f05d60c2400740218afe0c9a00cc0ab029e035c38940158bde173c364810704f21a142fe855d05ea3f6c7bf8f13069a045a009c67107961b8483287d50e861d242058267036900460059119028e1b9c37c852d1202000c0d0801101da45041c98377070a44ac0098015048a178c8c880730e12) (ReplayFast.packedGroup 6 0xac34580111ad642141c983d721810046001800d2456000400780950112227c00f8027002e052c008801900260e1c3f9841f06a5006606480c70d16175c37580bb0056009c00b80b320e60f5c2b582fd033618a2008c8e3128e229c01186b3125d003e0008089113e007c04382e10152004c00786cf0cf21b6c6b28539147a13dc3f9866f06a5003e47c88e3128e229c2cc8958801b000c00080c9018e031405d8d91001a058486e8433249e0fbc0059161002100360008089113e021c00b808b0052003c16d890104a600646918d4f001a245c47c88e31306229c458809104fa091c76540198002032406280bb018e364400b802905b6094c00c89010112227c01280950546007c0108387066e34c2010c8f911c6251c453892f021a22c200cc9010002032406280bb002e0b8400685ad20e61e6c06d400f8002022444f8003003e031400c8fb31a46181c007801b004200b6827801280430aa400f8301207220bc632872280371fcc03b83528033000400c801b002e02ec064801f018a031c6c880950041008e4bd898680431924839856b13a5006e06480c50b56031c344802b00fa02ec6c8801f05c2243c05b86490bed00660008003019202ec044889f003e02340438017117643844e4852d20e612d410288e90726179c1bb845b00a9003e013801702960324063868f010e0224471892f0d3e0d24453400b818a1772001c0010006002c004cd6f1349000e005800104d61b9c379800b000209ac48080c9018e031405d80170d12364438d80091036000c6af8779096a126400c866d10f20cd400740199f96099c73e40038016000413580bb019203140638d911b261b5409e800313020e2a005c001001648ac00380148017001c000800b002b00541a0833710c1005643f833511c500460158027002e00a46d587988017004400080bb002e032406280c71b22022444f8087004e00a448088bb21c217d40a4820519c2178c0f1800a802734cc14d866112f9002e000800b0a160e4a008c0010192031405d80c71b22364c421800b8176005c38d8087004e02240a183e0800300040058011002a1bfc3608019000e004c4798641089e006a00ac011001600042eb858110510046000800b00220bbc37686ff000e20a468a8329064a05948e940118002002c41482d10496060c2c0400b800200440058013003223cc32080150dfe473400dc5231d650056008800105de004c4798cf7074a0c3a008c0010022439c41482ef21c604a406886e7004a004e000800b00320b8a008c001003200c40088113000e00cc009863f0dae00bc00a9039105e1f442804015825a0cf45dc8386802700cc00080070032004c0188927048a0054010801b005a00da00dc0010032005400380310066004c1228011124e092c1778d85030e008c00d4037980a2a1c57a833f0806336c31640338002001c00c80130062249c008824b002a0bbc09c81b30d7200cc23c8925000e04e431f919105de05342b9803700960ba41bb82090e66024c50440378b4611bc27d892d052a2e7c3348043067a2b62019c24b05de04e40d986b90032249400380df027200da018c0110002004c128824b002a006401c80310066049409a8cc70776192417980010026092c0088019002a00e401880070dae18fc08982ef214640e4417882d0fa2412401d804b0a020cf45e68bc90cee0ffa01dc4fb02a614042978663067a2b52019c63f000e044c1778d1f0a2215c48c88d7f105e1f4419e809313ba16944ef40318002005400880130496094401c8007022600641778031024a04d466383bb0c92061c94b82f301be14ec851886d10d600cc33187ea8063001c08982ef08da347c2b891910d72413c018403985de04e42c48cc9036500de432814d0ae6219c33480370676286c50789a107f60ec201bc9eb01ba351c0eb4033989a311c61a8a8725061b742a6403190e2024c50d8a0f0fe227aa017c33d170500b6368802d0a622a4c3168afc805b14c4607402389f6008c36887250eaa00b40178a93154229e2017c6d10e42055415287050f1618b46078b8700de0de40e88390805b2f1c5508be080472bf401f8ae88043232c1ee401b950e30149418af5080618b42918cd480330934414401580020044373801505de11b42868828802b1b9c1778ac321c606cc1258828802720a40004011a1c60002005c0070001000e35d81068003002c0008433001600047d980110006006401280c100921b7c009801b01d614c400a8297154219941db87d50eaa1d1c41b843d247201ea00ac5d70dd6161c051810f090e079c00a86ff05ee33dc17e8eb9068e10fa00ac5870146079c24380a51f66009400a87c90aee348483a91210406261200ac28d0045004e008800b00023ecc0018019004a03040288649002a18bc01c80eb076a004a00cc0210032000c0058001002200b401986410002002c010855f000600447d98019005a0584019802f01d618ac14b8071018200c47e7854908ee044c0cc403382c2157c2eb8535032e17a2018c4950cca002c0008fb3002218ac0178c651a7e19bc354402f82ae0be4206402d82c2157c2eb86eb1f6605c48ed808304920664451830b1026046404f885e8043002c0008fb3002200640018049004217fc3208249049e025c027829701d62a843e786a90fca273403840218016))) (q (ReplayFast.packedGroup 3 0xe0018001001a2404005400d8002000c1fe400b8732257a001c003001a48ac00784330016319400080110112227c00f80c9018e031405d801720e600642e1851d00260e4c1bb801b1afe43ec41a872b003a0cdc46d401d803e19bc34e84951221006e00f88f911c6261c00e896a8033000400b80bb20e610cc005802702961862005c00b0001003e0008003001a00440078d23003200b49158089113e007c010801b070e0cdc32640218192031c3458027002e052c043808911c6260c4c388a7125e19bc1a440198022032405d82e109620a22008c01700520b6c150400f80060034915800f0bae1bac00080c9018e) (q (ReplayFast.packedGroup 2 0x23438380c90176021c0138017011602242d6800b001a348c30385c902961cdc8cb80fd20e61eac448400d8002000c05d801720e6032406285ad011a022421787af0ca900260008003011a02ec00b800920e600d2005c00100061b1435c802725260054004c001018e00a4915825e800700040018009000e) (ReplayFast.packedGroup 1 0x808d018a031c00186ff000a0e2c003800100061c1c04380890016002486e81e70031002600080090029002e00080c50006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38487 : (runProg 6 (evenMask 217) (s38487,get4 s38487 0) p38487).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h63 h64 h80 h84 h88 h91 h94 h100 h109 h114 h117 h118 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38487 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3784,Z7813,(R u1 Z3 1)⟩,⟨(R u7 Z725 7),(R Z4864 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1835 36),(R Z5713 u117 117),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2637,(R Z6749 u80 80),Z2637,Z2637⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4056,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1038,Z5016,Z1038,Z1038⟩,⟨(R u71 Z2016 71),(R Z5843 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2857,Z6879,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z418 65),Z4451,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,(R Z5287 u109 109),Z1288,Z1288⟩,⟨Z2212,(R Z6176 u80 80),Z2212,Z2212⟩,⟨(R u62 Z3190 62),(R Z7079 u80 80),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u28 Z560 28),(R Z4715 u117 117),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u91 Z1580 91),Z5519,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6476,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3527,Z7385,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3831,Z7838,(R u65 Z25 65)⟩,⟨Z783,(R Z4899 u117 117),Z783,Z783⟩,⟨Z1895,Z5744,Z1895,Z1895⟩,⟨Z2661,(R Z6779 u80 80),Z2661,Z2661⟩⟩,⟨⟨Z292,(R Z4108 u117 117),Z292,Z292⟩,⟨Z1084,(R Z5038 u117 117),Z1084,Z1084⟩,⟨Z2059,Z5942,Z2059,Z2059⟩,⟨(R u88 Z2911 88),Z6897,(R u88 Z2911 88),(R u88 Z2911 88)⟩⟩,⟨⟨Z466,Z4563,Z466,Z466⟩,⟨(R u91 Z1387 91),Z5341,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2236,Z6248,Z2236,Z2236⟩,⟨Z3321,Z7168,Z3321,Z3321⟩⟩,⟨⟨Z599,Z4749,Z599,Z599⟩,⟨(R u65 Z1689 65),(R Z5563 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2434,Z6616,Z2434,Z2434⟩,⟨Z3610,Z7494,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z856 65),Z4943,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1949 u46 46),Z5769,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u114 Z2693 114),Z6810,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u71 Z321 71),Z4278,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u88 (R u71 Z1161 71) 88),Z5203,(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R u121 Z2112 121),Z6020,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2958 121),(R Z6933 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z486,(R Z4606 u117 117),Z486,Z486⟩,⟨(R u28 (R u20 Z1414 20) 28),Z5371,(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨Z2252,(R Z6324 u80 80),Z2252,Z2252⟩,⟨Z3388,Z7265,Z3388,Z3388⟩⟩,⟨⟨(R Z650 u109 109),(R Z4791 u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1756,Z5603,Z1756,Z1756⟩,⟨Z2485,Z6677,Z2485,Z2485⟩,⟨Z3670,Z7616,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3988,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 (R u20 Z972 20) 28),Z4980,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R Z1976 u118 118),Z5799,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u62 Z2780 62),Z6858,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4307,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R Z5260 u109 109),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2171,Z6084,Z2171,Z2171⟩,⟨(R u57 Z3032 57),(R Z7038 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4659 u117 117),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1498 u94 94),(R (R Z5393 u109 109) u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2278,Z6392,Z2278,Z2278⟩,⟨Z3452,(R Z7301 u80 80),Z3452,Z3452⟩⟩,⟨⟨Z696,(R Z4830 u109 109),Z696,Z696⟩,⟨(R u36 Z1819 36),Z5623,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u114 Z2589 114),Z6724,(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3721,Z7683,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3803,Z7820,(R u1 Z12 1)⟩,⟨(R u71 Z748 71),Z4869,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1839 36),Z5718,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2644,Z6759,Z2644,Z2644⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4077,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1049,(R Z5021 u109 109),Z1049,Z1049⟩,⟨(R u71 Z2022 71),(R Z5848 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2874 u117 117),Z6883,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4464,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1313,Z5296,Z1313,Z1313⟩,⟨Z2217,Z6200,Z2217,Z2217⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),Z7146,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩⟩,⟨⟨(R u28 Z565 28),Z4734,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u91 Z1591 91),Z5544,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u126 Z2391 126),Z6488,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3566,(R Z7415 u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3840,Z7846,(R u65 Z29 65)⟩,⟨(R u1 Z817 1),Z4924,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1920 u117 117),Z5750,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2665,(R Z6788 u80 80),Z2665,Z2665⟩⟩,⟨⟨Z296,Z4192,Z296,Z296⟩,⟨(R u88 Z1105 88),Z5048,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2072,Z5964,Z2072,Z2072⟩,⟨(R u57 Z2935 57),Z6909,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z472,Z4578,Z472,Z472⟩,⟨(R (R u91 Z1391 91) u92 92),Z5345,(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨Z2240,Z6272,Z2240,Z2240⟩,⟨Z3328,Z7185,Z3328,Z3328⟩⟩,⟨⟨Z609,Z4773,Z609,Z609⟩,⟨(R u65 Z1698 65),Z5569,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6636,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3620,Z7508,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u114 Z897 114),(R Z4948 u117 117),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1954,(R Z5779 u117 117),Z1954,Z1954⟩,⟨(R (R Z2717 u84 84) u100 100),Z6815,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z326 71),Z4286,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),Z5222,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2125 121),Z6036,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2962 121),(R Z6942 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z490,(R Z4624 u109 109),Z490,Z490⟩,⟨Z1455,Z5377,Z1455,Z1455⟩,⟨(R u36 Z2256 36),(R Z6336 u80 80),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3424,Z7274,Z3424,Z3424⟩⟩,⟨⟨Z654,Z4796,Z654,Z654⟩,⟨Z1765,Z5608,Z1765,Z1765⟩,⟨(R (R Z2504 u80 80) u128 128),Z6688,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3677,Z7625,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4014,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 (R u20 Z979 20) 28),Z4986,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨(R u7 Z1986 7),(R Z5812 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2792 62),Z6864,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z4393,(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u88 (R Z1234 u84 84) 88),Z5266,(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2180,Z6108,Z2180,Z2180⟩,⟨(R u121 Z3058 121),Z7055,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z546,Z4667,Z546,Z546⟩,⟨(R u62 Z1510 62),(R Z5399 u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2287,Z6416,Z2287,Z2287⟩,⟨Z3469,Z7324,Z3469,Z3469⟩⟩,⟨⟨(R Z703 u94 94),Z4835,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1823 36),(R Z5629 u109 109),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R (R u114 Z2607 114) u118 118) u122 122),Z6729,(R (R (R u114 Z2607 114) u118 118) u122 122),(R (R (R u114 Z2607 114) u118 118) u122 122)⟩,⟨Z3737,Z7777,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3820,Z7826,(R u1 Z17 1)⟩,⟨Z770,(R Z4876 u109 109),Z770,Z770⟩,⟨Z1871,(R Z5725 u109 109),Z1871,Z1871⟩,⟨Z2649,Z6763,Z2649,Z2649⟩⟩,⟨⟨Z267,(R Z4092 u109 109),Z267,Z267⟩,⟨Z1060,Z5026,Z1060,Z1060⟩,⟨(R u36 Z2035 36),(R Z5869 u117 117),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2878,Z6887,Z2878,Z2878⟩⟩,⟨⟨Z436,(R Z4540 u117 117),Z436,Z436⟩,⟨(R (R Z1339 u94 94) u122 122),Z5310,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2223,Z6216,Z2223,Z2223⟩,⟨(R u63 Z3231 63),Z7156,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z581,Z4740,Z581,Z581⟩,⟨(R (R Z1630 u24 24) u64 64),Z5549,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨Z2401,Z6580,Z2401,Z2401⟩,⟨Z3586,(R Z7464 u80 80),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3860,Z7850,(R u65 Z33 65)⟩,⟨(R u65 Z840 65),Z4930,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,(R Z5757 u117 117),Z1924,Z1924⟩,⟨(R u20 Z2673 20),Z6793,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u7 Z306 7),Z4248,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1129,Z5054,Z1129,Z1129⟩,⟨(R Z2079 u100 100),Z5980,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z2941 57),Z6918,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z478,(R Z4590 u109 109),Z478,Z478⟩,⟨(R u28 Z1406 28),Z5350,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u36 Z2244 36),Z6284,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3341,(R Z7197 u80 80),Z3341,Z3341⟩⟩,⟨⟨Z621,(R Z4780 u117 117),Z621,Z621⟩,⟨(R u65 Z1704 65),Z5579,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2459,Z6652,Z2459,Z2459⟩,⟨Z3647,Z7561,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u114 Z910 114),Z4969,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1961,(R Z5784 u117 117),Z1961,Z1961⟩,⟨Z2735,Z6824,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z330 71),(R Z4297 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),Z5232,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2157 u46 46),Z6052,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6976,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4635 u109 109) u117 117),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1470 u61 61),(R Z5382 u109 109),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u36 Z2260 36),(R Z6348 u80 80),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3430,Z7287,Z3430,Z3430⟩⟩,⟨⟨Z663,(R Z4818 u109 109),Z663,Z663⟩,⟨Z1803,(R Z5613 u117 117),Z1803,Z1803⟩,⟨(R u57 Z2518 57),Z6708,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3708,Z7629,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),Z4030,(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,⟨(R u20 Z986 20),Z5005,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u7 Z1993 7),(R Z5820 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 Z2830 63),Z6868,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),(R Z4406 u117 117),(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨(R u121 Z1268 121),(R Z5273 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2187 u122 122),Z6136,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u28 Z3091 28),Z7067,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z551,Z4698,Z551,Z551⟩,⟨(R u62 Z1518 62),Z5409,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2292 u100 100),Z6436,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3500,Z7340,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z710 7),Z4852,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1827 36),Z5635,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R Z6733 u80 80),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨Z3754,Z7800,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,Z7830,(R u65 Z21 65)⟩,⟨Z779,Z4886,Z779,Z779⟩,⟨Z1885,Z5733,Z1885,Z1885⟩,⟨Z2657,Z6767,Z2657,Z2657⟩⟩,⟨⟨Z287,Z4103,Z287,Z287⟩,⟨(R Z1074 u117 117),(R (R Z5032 u109 109) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u36 Z2047 36),Z5898,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R Z2902 u24 24) u64 64),Z6893,(R (R Z2902 u24 24) u64 64),(R (R Z2902 u24 24) u64 64)⟩⟩,⟨⟨Z453,Z4554,Z453,Z453⟩,⟨(R u91 Z1381 91),Z5333,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2228,Z6232,Z2228,Z2228⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7164,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z4744,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u1 Z1666 1),Z5557,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 Z2409 63),Z6596,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3594,(R Z7480 u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3864,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z849 65),Z4938,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1931,(R Z5763 u109 109),Z1931,Z1931⟩,⟨(R u36 Z2683 36),Z6802,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u7 Z317 7),Z4264,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),Z5198,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z6004,Z2083,Z2083⟩,⟨(R u121 Z2954 121),Z6925,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z482,Z4596,Z482,Z482⟩,⟨(R u28 Z1410 28),Z5366,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2248,(R Z6300 u80 80),Z2248,Z2248⟩,⟨Z3382,Z7215,Z3382,Z3382⟩⟩,⟨⟨Z631,Z4786,Z631,Z631⟩,⟨Z1743,Z5598,Z1743,Z1743⟩,⟨(R (R Z2475 u46 46) u64 64),Z6668,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3656,Z7607,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z87,Z3918,Z87,Z87⟩,⟨(R u91 Z954 91),Z4974,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1971 u118 118),(R Z5793 u109 109),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2743 u61 61),Z6849,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z334,Z4303,Z334,Z334⟩,⟨(R u88 Z1222 88),Z5240,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R Z2162 u46 46),Z6072,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3020 57),Z7024,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4644 u109 109),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1487,Z5387,Z1487,Z1487⟩,⟨Z2271,Z6372,Z2271,Z2271⟩,⟨Z3446,(R Z7294 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R Z678 u46 46),Z4824,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R Z1814 u100 100),Z5618,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6715,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3715,Z7668,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z4036 u117 117),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1025,Z5010,Z1025,Z1025⟩,⟨(R u71 Z2007 71),(R Z5830 u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 Z2839 63),Z6875,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u1 Z398 1),Z4416,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5278,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2196,Z6152,Z2196,Z2196⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),(R Z7075 u80 80),(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z555,Z4703,Z555,Z555⟩,⟨(R u63 Z1557 63),Z5415,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2313,Z6460,Z2313,Z2313⟩,⟨Z3515,Z7376,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z719 7),Z4859,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1831 36),(R Z5647 u117 117),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2623,Z6744,Z2623,Z2623⟩,⟨Z3760,Z7809,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3787,Z7815,(R u1 Z5 1)⟩,⟨(R u71 Z742 71),Z4865,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1836 36),Z5714,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2638,Z6751,Z2638,Z2638⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4058,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,(R Z5017 u117 117),Z1044,Z1044⟩,⟨(R u71 Z2018 71),Z5844,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2858,Z6880,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z421 65),Z4457,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1291 28),(R (R Z5288 u109 109) u117 117),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2213,Z6180,Z2213,Z2213⟩,⟨(R u62 Z3192 62),(R Z7081 u80 80),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u28 Z562 28),(R Z4716 u117 117),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u91 Z1584 91),(R Z5534 u109 109),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u126 Z2386 126),Z6477,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3530,Z7392,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3833,Z7843,(R u65 Z26 65)⟩,⟨Z784,Z4901,Z784,Z784⟩,⟨Z1897,Z5745,Z1897,Z1897⟩,⟨Z2662,(R Z6780 u80 80),Z2662,Z2662⟩⟩,⟨⟨Z293,Z4111,Z293,Z293⟩,⟨(R Z1098 u24 24),Z5039,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2064,Z5950,Z2064,Z2064⟩,⟨(R u88 Z2914 88),Z6898,(R u88 Z2914 88),(R u88 Z2914 88)⟩⟩,⟨⟨Z467,Z4564,Z467,Z467⟩,⟨(R (R u91 Z1388 91) u92 92),Z5342,(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,⟨Z2237,Z6260,Z2237,Z2237⟩,⟨Z3322,Z7169,Z3322,Z3322⟩⟩,⟨⟨Z603,Z4768,Z603,Z603⟩,⟨(R u65 Z1692 65),(R Z5564 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6620,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3611,Z7496,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z859,(R Z4944 u109 109),Z859,Z859⟩,⟨(R Z1950 u46 46),(R Z5770 u117 117),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u114 Z2694 114),Z6811,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u71 Z322 71),Z4280,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R Z5204 u117 117),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R u121 Z2117 121),Z6024,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2959 121),(R Z6938 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z487,Z4610,Z487,Z487⟩,⟨(R u28 (R Z1417 u27 27) 28),Z5373,(R u28 (R Z1417 u27 27) 28),(R u28 (R Z1417 u27 27) 28)⟩,⟨(R u36 Z2253 36),(R Z6328 u80 80),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3390,Z7266,Z3390,Z3390⟩⟩,⟨⟨(R Z651 u109 109),Z4792,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u114 Z1757 114),(R Z5604 u117 117),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2491,Z6680,Z2491,Z2491⟩,⟨Z3671,Z7617,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3996,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z973 20),Z4981,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1977,Z5800,Z1977,Z1977⟩,⟨(R u62 Z2781 62),Z6859,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4308,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u88 (R Z1230 u84 84) 88),Z5261,(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2173,Z6092,Z2173,Z2173⟩,⟨(R u121 Z3046 121),Z7048,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u91 Z535 91),Z4662,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u62 Z1504 62),(R Z5394 u109 109),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2280,Z6396,Z2280,Z2280⟩,⟨Z3454,(R Z7302 u80 80),Z3454,Z3454⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4831,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u36 Z1820 36),(R Z5625 u109 109),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u114 Z2590 114),Z6725,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3722,Z7769,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3805,Z7823,(R u1 Z13 1)⟩,⟨(R u71 Z749 71),Z4871,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1842 36),Z5720,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2645,Z6760,Z2645,Z2645⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4082,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1050,Z5022,Z1050,Z1050⟩,⟨(R u71 Z2023 71),Z5850,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6884,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4524 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1322,Z5305,Z1322,Z1322⟩,⟨Z2219,Z6204,Z2219,Z2219⟩,⟨(R u63 Z3228 63),Z7147,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u28 Z566 28),Z4735,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1603 u127 127),Z5546,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 Z2393 126),Z6492,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3570,(R Z7418 u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,Z7847,(R u65 Z30 65)⟩,⟨(R u1 Z823 1),Z4927,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5753 u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2666,(R Z6789 u80 80),Z2666,Z2666⟩⟩,⟨⟨Z297,Z4200,Z297,Z297⟩,⟨Z1108,Z5049,Z1108,Z1108⟩,⟨Z2076,Z5968,Z2076,Z2076⟩,⟨(R u57 Z2936 57),Z6911,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z473,Z4579,Z473,Z473⟩,⟨(R (R u91 Z1392 91) u92 92),Z5347,(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,⟨Z2241,Z6276,Z2241,Z2241⟩,⟨Z3333,Z7187,Z3333,Z3333⟩⟩,⟨⟨Z615,Z4774,Z615,Z615⟩,⟨(R u65 Z1700 65),Z5570,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2452 u127 127),Z6640,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3642,Z7553,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u114 Z899 114),Z4949,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1955,Z5780,Z1955,Z1955⟩,⟨Z2720,Z6816,Z2720,Z2720⟩⟩,⟨⟨(R u71 Z327 71),Z4287,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),Z5226,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2131 u109 109),Z6040,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2963 121),Z6947,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z491,(R Z4631 u109 109),Z491,Z491⟩,⟨Z1461,(R Z5378 u117 117),Z1461,Z1461⟩,⟨(R u36 Z2257 36),(R Z6337 u80 80),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3425,Z7275,Z3425,Z3425⟩⟩,⟨⟨Z655,Z4797,Z655,Z655⟩,⟨(R u36 Z1773 36),(R Z5609 u109 109),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6692,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3689,Z7626,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z141,(R Z4018 u109 109),Z141,Z141⟩,⟨(R u20 Z980 20),(R Z4987 u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1987 7),Z5814,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2825,Z6865,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z364 71),Z4396,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1235,Z5268,Z1235,Z1235⟩,⟨(R Z2183 u122 122),(R Z6112 u80 80),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7060,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z547,Z4668,Z547,Z547⟩,⟨(R u62 Z1513 62),Z5400,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R Z2289 u100 100),Z6424,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3470,Z7326,Z3470,Z3470⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4836,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u36 Z1824 36),(R Z5630 u109 109),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),Z6730,(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩,⟨Z3738,Z7792,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,Z7827,(R u1 Z18 1)⟩,⟨Z771,(R (R Z4879 u109 109) u117 117),Z771,Z771⟩,⟨Z1873,(R (R Z5728 u109 109) u117 117),Z1873,Z1873⟩,⟨Z2652,(R Z6764 u80 80),Z2652,Z2652⟩⟩,⟨⟨Z268,Z4093,Z268,Z268⟩,⟨Z1070,Z5027,Z1070,Z1070⟩,⟨(R u36 Z2041 36),Z5874,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2881,Z6888,Z2881,Z2881⟩⟩,⟨⟨Z440,Z4544,Z440,Z440⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5327,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2224,Z6220,Z2224,Z2224⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7157,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z587,Z4741,Z587,Z587⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z5551 u109 109),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2402,Z6584,Z2402,Z2402⟩,⟨Z3589,(R Z7465 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,Z7851,(R u65 Z34 65)⟩,⟨(R u65 Z843 65),(R Z4933 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1925,Z5758,Z1925,Z1925⟩,⟨(R u36 Z2674 36),Z6798,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u7 Z309 7),Z4258,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),Z5194,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2080,Z5984,Z2080,Z2080⟩,⟨(R u57 Z2945 57),Z6919,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z479,(R Z4592 u109 109),Z479,Z479⟩,⟨(R u28 Z1407 28),Z5363,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2245,Z6288,Z2245,Z2245⟩,⟨Z3372,(R Z7198 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z623,Z4781,Z623,Z623⟩,⟨Z1706,(R Z5581 u117 117),Z1706,Z1706⟩,⟨Z2461,Z6656,Z2461,Z2461⟩,⟨Z3651,Z7563,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z911 u84 84),Z4970,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1963,Z5786,Z1963,Z1963⟩,⟨Z2738,Z6827,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z331 71),(R Z4298 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u88 Z1210 88),Z5233,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R Z2159 u46 46),Z6056,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6979,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z515,(R (R Z4636 u109 109) u117 117),Z515,Z515⟩,⟨(R Z1471 u61 61),Z5383,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2261,Z6352,Z2261,Z2261⟩,⟨Z3441,Z7288,Z3441,Z3441⟩⟩,⟨⟨(R Z675 u46 46),Z4819,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1805,Z5614,Z1805,Z1805⟩,⟨(R u57 Z2521 57),Z6712,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3710,Z7630,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4031,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u28 (R u20 Z990 20) 28),Z5007,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨(R u7 Z1995 7),(R Z5821 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 Z2836 63),Z6869,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z387,(R Z4407 u117 117),Z387,Z387⟩,⟨(R u121 Z1270 121),Z5274,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2188 u122 122),Z6140,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z3092 u64 64),(R Z7068 u80 80),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u28 Z552 28),Z4699,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u62 Z1519 62),Z5410,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2293 u100 100),Z6440,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3501,Z7371,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z713 7),(R Z4855 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1828 36),Z5636,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2613,Z6740,Z2613,Z2613⟩,⟨Z3756,Z7801,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3828,Z7831,(R u65 Z22 65)⟩,⟨Z780,Z4887,Z780,Z780⟩,⟨Z1888,(R Z5734 u117 117),Z1888,Z1888⟩,⟨Z2658,Z6774,Z2658,Z2658⟩⟩,⟨⟨Z288,Z4104,Z288,Z288⟩,⟨(R Z1075 u117 117),(R Z5033 u109 109),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u36 Z2048 36),Z5918,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R (R Z2903 u24 24) u64 64),Z6894,(R (R Z2903 u24 24) u64 64),(R (R Z2903 u24 24) u64 64)⟩⟩,⟨⟨Z456,Z4556,Z456,Z456⟩,⟨(R u91 Z1384 91),(R Z5336 u117 117),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2230,(R Z6236 u80 80),Z2230,Z2230⟩,⟨Z3318,Z7165,Z3318,Z3318⟩⟩,⟨⟨(R Z596 u92 92),Z4746,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u1 Z1672 1),(R Z5559 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2413 63),Z6600,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3595,(R Z7483 u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z851 65),Z4939,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1937,(R (R Z5764 u109 109) u117 117),Z1937,Z1937⟩,⟨(R u20 Z2684 20),Z6803,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u71 Z318 71),Z4274,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),Z5199,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),Z6008,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2955 121),Z6927,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z483,Z4602,Z483,Z483⟩,⟨(R u28 (R u20 Z1411 20) 28),Z5368,(R u28 (R u20 Z1411 20) 28),(R u28 (R u20 Z1411 20) 28)⟩,⟨Z2249,(R Z6304 u80 80),Z2249,Z2249⟩,⟨Z3384,Z7221,Z3384,Z3384⟩⟩,⟨⟨Z646,Z4788,Z646,Z646⟩,⟨(R u114 Z1744 114),Z5599,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6672,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3661,Z7608,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3974,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z958 91),(R Z4975 u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1973 u118 118),(R Z5794 u109 109),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2744 u61 61),Z6851,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4304,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u88 Z1223 88),Z5242,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2164,Z6073,Z2164,Z2164⟩,⟨(R u57 Z3021 57),Z7031,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u91 Z522 91),Z4654,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R Z1495 u94 94),Z5388,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2272,Z6376,Z2272,Z2272⟩,⟨Z3447,(R Z7295 u80 80),Z3447,Z3447⟩⟩,⟨⟨Z683,Z4827,Z683,Z683⟩,⟨(R Z1815 u100 100),Z5620,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z6716 u80 80),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3716,Z7672,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4038,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1027,Z5012,Z1027,Z1027⟩,⟨(R u71 Z2010 71),(R (R Z5832 u109 109) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u63 Z2840 63),Z6876,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u1 Z404 1),Z4434,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5282,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2198,Z6160,Z2198,Z2198⟩,⟨(R (R Z3121 u92 92) u122 122),(R Z7076 u80 80),(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R u28 Z556 28),Z4704,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u63 Z1568 63),(R Z5513 u109 109),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6464,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3517,Z7378,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z720 7),(R Z4860 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1832 36),(R Z5648 u117 117),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2632,Z6745,Z2632,Z2632⟩,⟨Z3761,Z7810,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3789,Z7816,(R u1 Z6 1)⟩,⟨(R u71 Z745 71),Z4866,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1837 36),Z5715,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2642,Z6756,Z2642,Z2642⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4067,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,Z5018,Z1046,Z1046⟩,⟨(R u71 Z2019 71),Z5845,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6881,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4459,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1300 28),(R Z5290 u109 109),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2214,Z6184,Z2214,Z2214⟩,⟨(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),Z7115,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u28 Z563 28),Z4722,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u91 Z1585 91),(R Z5538 u117 117),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u126 Z2388 126),Z6480,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3531,Z7396,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3837,Z7844,(R u65 Z27 65)⟩,⟨Z811,Z4921,Z811,Z811⟩,⟨Z1898,(R Z5747 u117 117),Z1898,Z1898⟩,⟨Z2663,(R Z6785 u80 80),Z2663,Z2663⟩⟩,⟨⟨Z294,Z4114,Z294,Z294⟩,⟨(R Z1102 u24 24),Z5040,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2070,Z5956,Z2070,Z2070⟩,⟨(R u88 Z2923 88),Z6899,(R u88 Z2923 88),(R u88 Z2923 88)⟩⟩,⟨⟨Z469,Z4571,Z469,Z469⟩,⟨(R (R u91 Z1389 91) u92 92),Z5343,(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,⟨Z2238,Z6264,Z2238,Z2238⟩,⟨Z3323,Z7170,Z3323,Z3323⟩⟩,⟨⟨Z605,Z4770,Z605,Z605⟩,⟨(R u65 Z1694 65),Z5567,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2449 u109 109),Z6628,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3613,Z7498,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3876,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z864,Z4945,Z864,Z864⟩,⟨Z1951,Z5771,Z1951,Z1951⟩,⟨Z2697,Z6812,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z324 71),(R Z4282 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u88 (R u71 Z1165 71) 88),Z5205,(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨(R u121 Z2119 121),Z6028,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2960 121),(R Z6939 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z488,Z4614,Z488,Z488⟩,⟨Z1447,(R Z5374 u109 109),Z1447,Z1447⟩,⟨Z2254,(R Z6332 u80 80),Z2254,Z2254⟩,⟨Z3415,Z7267,Z3415,Z3415⟩⟩,⟨⟨Z652,Z4794,Z652,Z652⟩,⟨(R u114 Z1758 114),Z5605,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R Z2501 u128 128),Z6681,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3672,Z7621,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4000,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z974 20),Z4982,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u7 Z1981 7),Z5809,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2786 62),Z6860,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4382,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z5264 u117 117),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2175,Z6100,Z2175,Z2175⟩,⟨(R u121 Z3047 121),(R Z7053 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u91 Z538 91),Z4665,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u62 Z1507 62),(R Z5395 u109 109),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2281,Z6400,Z2281,Z2281⟩,⟨Z3456,(R Z7303 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4833,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u36 Z1821 36),(R Z5627 u109 109),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u114 Z2596 114),Z6726,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3733,Z7771,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3806,Z7824,(R u1 Z15 1)⟩,⟨(R u71 Z751 71),(R Z4872 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1843 36),Z5722,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2646,Z6761,Z2646,Z2646⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4086,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1051,Z5024,Z1051,Z1051⟩,⟨Z2024,(R Z5864 u117 117),Z2024,Z2024⟩,⟨(R Z2876 u127 127),Z6885,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4535,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5307 u117 117),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2220,Z6208,Z2220,Z2220⟩,⟨(R u63 Z3229 63),Z7153,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z574,Z4737,Z574,Z574⟩,⟨Z1606,(R Z5547 u117 117),Z1606,Z1606⟩,⟨(R u126 Z2394 126),Z6572,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3581,(R Z7461 u80 80),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,Z7848,(R u65 Z31 65)⟩,⟨(R u1 Z828 1),Z4928,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5754,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2671,(R Z6790 u80 80),Z2671,Z2671⟩⟩,⟨⟨Z298,Z4235,Z298,Z298⟩,⟨(R u88 Z1114 88),(R Z5051 u117 117),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R Z2077 u100 100),(R Z5972 u80 80),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z2939 57),Z6912,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z476,Z4582,Z476,Z476⟩,⟨(R u91 Z1393 91),(R Z5348 u117 117),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2242,Z6280,Z2242,Z2242⟩,⟨Z3335,(R Z7189 u80 80),Z3335,Z3335⟩⟩,⟨⟨Z618,Z4775,Z618,Z618⟩,⟨(R u65 Z1701 65),(R Z5577 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6644,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3644,Z7557,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u114 Z908 114),Z4950,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1957,Z5781,Z1957,Z1957⟩,⟨Z2729,Z6817,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z328 71),Z4294,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),Z5228,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,(R Z6044 u80 80),Z2136,Z2136⟩,⟨(R (R u121 Z2964 121) u122 122),Z6963,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z492,(R Z4632 u109 109),Z492,Z492⟩,⟨Z1464,Z5379,Z1464,Z1464⟩,⟨Z2258,(R Z6340 u80 80),Z2258,Z2258⟩,⟨Z3427,Z7278,Z3427,Z3427⟩⟩,⟨⟨Z657,Z4815,Z657,Z657⟩,⟨Z1791,Z5610,Z1791,Z1791⟩,⟨(R (R Z2506 u80 80) u128 128),Z6700,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3696,Z7627,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u36 (R u20 Z157 20) 36),Z4022,(R u36 (R u20 Z157 20) 36),(R u36 (R u20 Z157 20) 36)⟩,⟨(R u28 (R u20 Z984 20) 28),Z4988,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨(R u7 Z1990 7),(R Z5818 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2826,Z6866,Z2826,Z2826⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z4403,(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨(R u57 Z1242 57),(R Z5269 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2185 u122 122),Z6116,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 (R u91 Z3060 91) 121),Z7061,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨Z548,(R Z4695 u117 117),Z548,Z548⟩,⟨(R u62 Z1515 62),Z5401,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2290 u100 100),Z6428,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3471,Z7327,Z3471,Z3471⟩⟩,⟨⟨Z705,Z4849,Z705,Z705⟩,⟨(R u36 Z1825 36),Z5633,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R u114 Z2610 114) u122 122),Z6731,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3739,Z7798,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3825,Z7828,(R u65 Z19 65)⟩,⟨Z774,(R Z4881 u109 109),Z774,Z774⟩,⟨Z1876,(R Z5729 u109 109),Z1876,Z1876⟩,⟨Z2655,Z6765,Z2655,Z2655⟩⟩,⟨⟨Z269,Z4095,Z269,Z269⟩,⟨(R Z1072 u117 117),(R Z5029 u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u36 Z2042 36),Z5878,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R Z2899 u64 64),Z6889,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z446,Z4546,Z446,Z446⟩,⟨(R u91 Z1378 91),Z5330,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2225,Z6224,Z2225,Z2225⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7158,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z4742,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨Z1659,Z5552,Z1659,Z1659⟩,⟨(R u63 Z2404 63),Z6588,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3591,(R Z7470 u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z35,Z3862,Z7852,Z35⟩,⟨(R u65 Z845 65),Z4934,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1927,Z5759,Z1927,Z1927⟩,⟨(R u20 Z2675 20),Z6799,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u7 Z312 7),Z4260,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1143 7),Z5195,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2081 u100 100),Z5996,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z2947 57),Z6920,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z480,Z4594,Z480,Z480⟩,⟨(R u28 (R u20 Z1408 20) 28),Z5364,(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨Z2246,Z6292,Z2246,Z2246⟩,⟨Z3373,(R Z7199 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z625,Z4782,Z625,Z625⟩,⟨Z1712,(R Z5582 u117 117),Z1712,Z1712⟩,⟨Z2463,Z6660,Z2463,Z2463⟩,⟨Z3653,Z7576,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,(R Z4971 u109 109),Z917,Z917⟩,⟨Z1965,(R Z5791 u109 109),Z1965,Z1965⟩,⟨(R Z2740 u61 61),Z6828,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4299 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u88 Z1212 88),Z5237,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2160,Z6065,Z2160,Z2160⟩,⟨Z3018,Z7011,Z3018,Z3018⟩⟩,⟨⟨(R Z517 u27 27),(R Z4639 u109 109),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1472 u61 61),Z5385,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u36 Z2262 36),Z6356,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3443,Z7290,Z3443,Z3443⟩⟩,⟨⟨(R Z676 u46 46),(R Z4822 u117 117),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1808,Z5615,Z1808,Z1808⟩,⟨(R u57 Z2522 57),Z6713,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3712,Z7632,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4034 u117 117),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R u20 Z993 20) u24 24),(R Z5008 u117 117),(R (R u20 Z993 20) u24 24),(R (R u20 Z993 20) u24 24)⟩,⟨(R u7 Z1996 7),(R (R Z5828 u109 109) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2837,Z6872,Z2837,Z2837⟩⟩,⟨⟨(R u1 Z389 1),(R Z4408 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),Z5275,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,Z6144,Z2189,Z2189⟩,⟨Z3105,(R Z7069 u80 80),Z3105,Z3105⟩⟩,⟨⟨Z553,Z4700,Z553,Z553⟩,⟨(R u62 Z1520 62),(R Z5412 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2294 u100 100),Z6444,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3503,Z7372,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z714 7),Z4856,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1829 36),Z5644,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2619,Z6741,Z2619,Z2619⟩,⟨Z3758,Z7804,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,Z7832,(R u65 Z23 65)⟩,⟨Z781,Z4896,Z781,Z781⟩,⟨Z1893,Z5735,Z1893,Z1893⟩,⟨Z2659,Z6776,Z2659,Z2659⟩⟩,⟨⟨Z290,(R Z4105 u117 117),Z290,Z290⟩,⟨Z1076,(R Z5034 u109 109),Z1076,Z1076⟩,⟨Z2054,Z5926,Z2054,Z2054⟩,⟨(R (R Z2904 u24 24) u64 64),Z6895,(R (R Z2904 u24 24) u64 64),(R (R Z2904 u24 24) u64 64)⟩⟩,⟨⟨Z457,(R Z4559 u109 109),Z457,Z457⟩,⟨(R u91 Z1385 91),Z5337,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2232,Z6240,Z2232,Z2232⟩,⟨Z3319,Z7166,Z3319,Z3319⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R Z4747 u117 117),(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R u1 Z1677 1),(R Z5561 u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2423,Z6604,Z2423,Z2423⟩,⟨Z3596,(R Z7486 u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z853 65),Z4941,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1945 u46 46),(R Z5765 u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u36 (R u20 Z2685 20) 36),Z6804,(R u36 (R u20 Z2685 20) 36),(R u36 (R u20 Z2685 20) 36)⟩⟩,⟨⟨(R u71 Z319 71),Z4275,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R Z5200 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),Z6012,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),Z6928,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z484,Z4603,Z484,Z484⟩,⟨(R u28 (R u20 Z1412 20) 28),(R Z5369 u117 117),(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,⟨(R u36 Z2250 36),(R Z6316 u80 80),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3385,Z7222,Z3385,Z3385⟩⟩,⟨⟨(R Z647 u109 109),Z4789,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u114 Z1746 114),(R Z5600 u109 109),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6673,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3663,Z7613,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3976,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z961 91),Z4976,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1974 u118 118),Z5797,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2745 u61 61),Z6856,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z336 7),Z4305,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u88 Z1224 88),Z5245,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2167,Z6076,Z2167,Z2167⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7034,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z523,Z4655,Z523,Z523⟩,⟨(R Z1496 u94 94),(R Z5390 u109 109),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2274,Z6380,Z2274,Z2274⟩,⟨Z3449,(R Z7299 u80 80),Z3449,Z3449⟩⟩,⟨⟨Z685,Z4828,Z685,Z685⟩,⟨(R Z1816 u100 100),(R Z5621 u117 117),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u121 Z2547 121),Z6718,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3718,Z7675,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z194,Z4042,Z194,Z194⟩,⟨Z1032,(R Z5013 u109 109),Z1032,Z1032⟩,⟨(R u71 Z2012 71),(R (R Z5833 u109 109) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 Z2843 63),Z6877,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4438 u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1279 121),Z5283,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,Z6168,Z2207,Z2207⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),(R Z7077 u80 80),(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z557,(R Z4712 u117 117),Z557,Z557⟩,⟨(R u63 Z1569 63),(R Z5517 u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6468,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3519,Z7380,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z722 7),Z4861,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1833 36),Z5650,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2634,Z6747,Z2634,Z2634⟩,⟨Z3762,Z7811,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3801,Z7818,(R u1 Z11 1)⟩,⟨(R u71 Z746 71),(R Z4868 u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1838 36),(R Z5717 u109 109),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2643,Z6757,Z2643,Z2643⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4068,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1047,Z5019,Z1047,Z1047⟩,⟨(R u71 Z2021 71),(R Z5847 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6882,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4462,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1302 28),(R Z5294 u117 117),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2215,Z6188,Z2215,Z2215⟩,⟨(R u126 Z3198 126),Z7145,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z564,Z4724,Z564,Z564⟩,⟨(R u91 Z1590 91),Z5540,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u126 Z2390 126),Z6484,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3564,(R Z7398 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3839,Z7845,(R u65 Z28 65)⟩,⟨(R u1 Z814 1),Z4923,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1919 u109 109),(R Z5748 u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2664,(R Z6786 u80 80),Z2664,Z2664⟩⟩,⟨⟨Z295,Z4116,Z295,Z295⟩,⟨(R u88 Z1103 88),(R Z5047 u117 117),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2071,Z5960,Z2071,Z2071⟩,⟨(R (R Z2925 u118 118) u128 128),Z6900,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨Z470,(R Z4575 u117 117),Z470,Z470⟩,⟨(R (R u91 Z1390 91) u92 92),(R Z5344 u109 109),(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,⟨Z2239,Z6268,Z2239,Z2239⟩,⟨Z3326,Z7175,Z3326,Z3326⟩⟩,⟨⟨Z606,Z4771,Z606,Z606⟩,⟨(R u65 Z1695 65),(R Z5568 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6632,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3619,Z7499,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3877,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z875 20),Z4947,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1952,Z5772,Z1952,Z1952⟩,⟨(R u114 Z2703 114),Z6813,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4283 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),Z5206,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2123 121),Z6032,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2961 121),(R Z6940 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z489,Z4616,Z489,Z489⟩,⟨Z1450,Z5375,Z1450,Z1450⟩,⟨Z2255,(R Z6333 u80 80),Z2255,Z2255⟩,⟨Z3422,Z7273,Z3422,Z3422⟩⟩,⟨⟨Z653,(R Z4795 u117 117),Z653,Z653⟩,⟨(R Z1760 u100 100),Z5606,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6684,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3675,Z7624,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4010,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 (R u20 Z978 20) 28),Z4984,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨(R u7 Z1984 7),(R Z5811 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2787 62),Z6861,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4392 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5265,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2177,Z6104,Z2177,Z2177⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7054,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z541,Z4666,Z541,Z541⟩,⟨(R u62 Z1509 62),Z5398,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2284,Z6404,Z2284,Z2284⟩,⟨Z3458,(R Z7306 u80 80),Z3458,Z3458⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4834 u117 117),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u36 Z1822 36),(R (R Z5628 u109 109) u117 117),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u114 Z2602 114),Z6727,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3735,Z7772,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3808,Z7825,(R u1 Z16 1)⟩,⟨(R Z754 u80 80),Z4874,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u36 Z1844 36),Z5723,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2647,Z6762,Z2647,Z2647⟩⟩,⟨⟨Z247,(R Z4091 u109 109),Z247,Z247⟩,⟨Z1054,(R Z5025 u117 117),Z1054,Z1054⟩,⟨Z2030,Z5866,Z2030,Z2030⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6886 u80 80),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4536,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5308 u117 117),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2222,Z6212,Z2222,Z2222⟩,⟨(R u63 Z3230 63),Z7154,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z576,Z4738,Z576,Z576⟩,⟨(R u28 Z1612 28),Z5548,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R Z2396 u109 109),Z6576,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3583,(R Z7463 u80 80),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,Z7849,(R u65 Z32 65)⟩,⟨(R u1 Z830 1),(R Z4929 u109 109),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5756,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u36 Z2672 36),(R Z6791 u80 80),(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u7 Z304 7),Z4246,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5052 u117 117),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2078 u100 100),Z5976,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z2940 57),(R Z6917 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z477,Z4584,Z477,Z477⟩,⟨(R u28 (R u20 Z1405 20) 28),Z5349,(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,⟨Z2243,Z6281,Z2243,Z2243⟩,⟨Z3337,(R Z7195 u80 80),Z3337,Z3337⟩⟩,⟨⟨Z620,(R Z4776 u109 109),Z620,Z620⟩,⟨(R u65 Z1703 65),Z5578,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2454,Z6648,Z2454,Z2454⟩,⟨Z3645,Z7558,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u114 Z909 114),Z4966,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1959,(R Z5783 u117 117),Z1959,Z1959⟩,⟨Z2732,Z6822,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z329 71),Z4295,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R Z5231 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2151,Z6048,Z2151,Z2151⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6966,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z493,(R (R Z4633 u109 109) u117 117),Z493,Z493⟩,⟨(R Z1469 u61 61),Z5380,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u36 Z2259 36),(R Z6344 u80 80),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3428,Z7284,Z3428,Z3428⟩⟩,⟨⟨Z658,Z4816,Z658,Z658⟩,⟨Z1802,Z5612,Z1802,Z1802⟩,⟨Z2507,Z6704,Z2507,Z2507⟩,⟨Z3707,Z7628,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),Z4024,(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,⟨(R u28 (R u20 Z985 20) 28),Z4989,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨(R u7 Z1992 7),(R (R Z5819 u109 109) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 Z2827 63),Z6867,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4405 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5270,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2186 u122 122),Z6124,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3071,Z7064,Z3071,Z3071⟩⟩,⟨⟨(R u28 Z549 28),(R Z4696 u117 117),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u62 Z1516 62),(R Z5408 u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2291,Z6432,Z2291,Z2291⟩,⟨Z3475,Z7335,Z3475,Z3475⟩⟩,⟨⟨(R u7 Z707 7),Z4850,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1826 36),(R Z5634 u117 117),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z6732,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,⟨Z3741,Z7799,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,Z7829,(R u65 Z20 65)⟩,⟨Z777,(R Z4885 u117 117),Z777,Z777⟩,⟨Z1879,(R Z5730 u109 109),Z1879,Z1879⟩,⟨Z2656,Z6766,Z2656,Z2656⟩⟩,⟨⟨Z270,Z4096,Z270,Z270⟩,⟨(R Z1073 u117 117),(R Z5031 u109 109),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2044,Z5890,Z2044,Z2044⟩,⟨(R (R Z2900 u24 24) u64 64),Z6892,(R (R Z2900 u24 24) u64 64),(R (R Z2900 u24 24) u64 64)⟩⟩,⟨⟨Z452,Z4548,Z452,Z452⟩,⟨(R u91 Z1379 91),(R Z5332 u109 109),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2226,Z6228,Z2226,Z2226⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7163,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z594 u80 80),(R Z4743 u109 109),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u1 Z1663 1),(R Z5555 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2407 63),Z6592,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3593,(R Z7479 u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3863,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z847 65),Z4935,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1928,(R Z5761 u109 109),Z1928,Z1928⟩,⟨(R u36 (R u20 Z2676 20) 36),Z6801,(R u36 (R u20 Z2676 20) 36),(R u36 (R u20 Z2676 20) 36)⟩⟩,⟨⟨(R u7 Z316 7),Z4262,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),Z5197,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2082 u100 100),Z6000,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6924,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z481,Z4595,Z481,Z481⟩,⟨(R u28 (R u20 Z1409 20) 28),(R Z5365 u109 109),(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨(R u36 Z2247 36),(R Z6296 u80 80),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3375,(R Z7201 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z628,Z4785,Z628,Z628⟩,⟨(R u36 Z1723 36),Z5584,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2472,Z6664,Z2472,Z2472⟩,⟨Z3654,Z7605,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z943 u27 27),Z4972,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1968,(R (R Z5792 u109 109) u117 117),Z1968,Z1968⟩,⟨(R Z2741 u61 61),Z6848,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4300 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u88 Z1217 88),Z5238,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2161 u46 46),Z6068,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7012,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4642 u109 109),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1485,(R Z5386 u117 117),Z1485,Z1485⟩,⟨Z2269,Z6368,Z2269,Z2269⟩,⟨Z3445,(R Z7293 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R Z677 u46 46),Z4823,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1813 u100 100),(R Z5617 u109 109),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6714,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3713,Z7662,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4035 u117 117),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1023,Z5009,Z1023,Z1023⟩,⟨(R u7 Z1997 7),(R Z5829 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2838,Z6874,Z2838,Z2838⟩⟩,⟨⟨(R u1 Z392 1),Z4414,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5277 u109 109),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2194,Z6148,Z2194,Z2194⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),(R Z7074 u80 80),(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u28 Z554 28),Z4702,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1553,(R Z5413 u117 117),Z1553,Z1553⟩,⟨Z2310,Z6448,Z2310,Z2310⟩,⟨Z3505,Z7374,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z716 7),Z4857,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1830 36),Z5645,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2620,Z6743,Z2620,Z2620⟩,⟨Z3759,Z7808,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,Z7834,(R u65 Z24 65)⟩,⟨Z782,(R Z4898 u117 117),Z782,Z782⟩,⟨Z1894,Z5736,Z1894,Z1894⟩,⟨Z2660,Z6778,Z2660,Z2660⟩⟩,⟨⟨Z291,(R Z4107 u117 117),Z291,Z291⟩,⟨Z1082,Z5037,Z1082,Z1082⟩,⟨Z2058,Z5934,Z2058,Z2058⟩,⟨Z2910,Z6896,Z2910,Z2910⟩⟩,⟨⟨Z459,Z4562,Z459,Z459⟩,⟨(R u91 Z1386 91),Z5338,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2233,Z6244,Z2233,Z2233⟩,⟨Z3320,Z7167,Z3320,Z3320⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z4748,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R u1 Z1678 1),(R (R Z5562 u109 109) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2432,Z6612,Z2432,Z2432⟩,⟨Z3606,(R Z7488 u80 80),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z854 65),Z4942,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1948 u46 46),(R Z5766 u109 109),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u36 (R u20 Z2686 20) 36),Z6806,(R u36 (R u20 Z2686 20) 36),(R u36 (R u20 Z2686 20) 36)⟩⟩,⟨⟨(R u71 Z320 71),Z4276,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u88 (R u71 Z1158 71) 88),Z5201,(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R u57 Z2095 57),Z6016,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2957 121),(R Z6932 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z485,Z4604,Z485,Z485⟩,⟨(R u28 Z1413 28),Z5370,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u36 Z2251 36),(R Z6320 u80 80),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3386,Z7226,Z3386,Z3386⟩⟩,⟨⟨(R Z649 u109 109),Z4790,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u114 Z1755 114),Z5601,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2481,Z6676,Z2481,Z2481⟩,⟨Z3666,Z7615,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3986,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z966 u84 84),Z4977,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1975 u118 118),(R Z5798 u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u62 Z2774 62),Z6857,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4306,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u88 Z1228 88),Z5258,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2169,Z6080,Z2169,Z2169⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7035,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u91 Z525 91),Z4656,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R Z1497 u94 94),(R Z5392 u109 109),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2275,Z6384,Z2275,Z2275⟩,⟨Z3451,(R Z7300 u80 80),Z3451,Z3451⟩⟩,⟨⟨Z687,Z4829,Z687,Z687⟩,⟨Z1817,Z5622,Z1817,Z1817⟩,⟨(R u121 Z2548 121),Z6723,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3719,Z7682,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4044,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1034,Z5014,Z1034,Z1034⟩,⟨(R u71 Z2013 71),(R Z5835 u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2848,Z6878,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z415 65),Z4450,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R Z5285 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2210,Z6172,Z2210,Z2210⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7078 u80 80),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4714 u117 117),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1574 u27 27),Z5518,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6472,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3521,Z7382,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z723 7),Z4863,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1834 36),Z5710,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2635,Z6748,Z2635,Z2635⟩,⟨Z3763,Z7812,Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38487 ok38487)
