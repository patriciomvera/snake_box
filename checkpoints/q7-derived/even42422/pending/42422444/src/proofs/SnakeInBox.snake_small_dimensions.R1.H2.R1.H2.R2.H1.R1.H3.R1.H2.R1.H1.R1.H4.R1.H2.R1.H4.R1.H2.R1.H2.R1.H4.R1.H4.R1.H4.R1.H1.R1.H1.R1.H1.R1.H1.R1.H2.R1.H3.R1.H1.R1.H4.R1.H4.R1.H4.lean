import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s13342 : Store4 := (node (node (node (node (node (lf 155653) (lf 105564995944592) (lf 7986798647) (lf 119853613269078)) (node (lf 1302673) (lf 864796144030826654) (lf 3375425) (lf 828753600833699860)) (node (lf 50031738724379) (lf 6376005711) (lf 1008900883591462956) (lf 8781650074967428808752)) (node (lf 3422871587) (lf 69825498701915) (lf 7527136367765052981292) (lf 3422871587))) (node (node (lf 7158066364012550996100) (lf 11437512784544503578646) (lf 14093884496544902398014) (lf 123153758863456)) (node (lf 5435957261) (lf 1597507) (lf 3244369) (lf 8191102048734865047574)) (node (lf 18143888236565) (lf 14027448525) (lf 981896878281670732) (lf 18143888236565)) (node (lf 819750800901554310) (lf 53332555735073) (lf 94566456688684) (lf 819750800901554310))) (node (node (lf 1237127) (lf 11585104751532957909034) (lf 3244303) (lf 828753600028393480)) (node (lf 10134659219) (lf 1777863) (lf 3408241) (lf 6125039693076896153626)) (node (lf 2214846487) (lf 14497235092) (lf 9060728952) (lf 2214846487)) (node (lf 11879686315) (lf 1949866) (lf 8043699252721969889338) (lf 11879686315))) (node (node (lf 42334217805837) (lf 12684992669) (lf 3522861) (lf 7453151215494289850380)) (node (lf 86871553228934) (lf 14698504387) (lf 3375485) (lf 855785095410728998)) (node (lf 1318945) (lf 104576584825608357357961242) (lf 864776898415689756) (lf 1318945)) (node (lf 16040452267) (lf 1007667) (lf 918839885153534016) (lf 16040452267)))) (node (node (node (lf 1138821) (lf 3959873587) (lf 25233924214) (lf 123153356161110)) (node (lf 1433739) (lf 175926222913568) (lf 3522881) (lf 999900282278887444)) (node (lf 102815008792731) (lf 6375989319) (lf 100064618659894) (lf 111063023042628)) (node (lf 1466531) (lf 69825364451415) (lf 8043699245025388494892) (lf 1466531))) (node (node (lf 1409392645) (lf 7010591510958326464662) (lf 3318163) (lf 630578719186059272)) (node (lf 5436219409) (lf 13624729795) (lf 3359067) (lf 891813891356016662)) (node (lf 10478164982626875818004) (lf 15101206673) (lf 9060679766) (lf 10478164982626875818004)) (node (lf 1400875) (lf 12986944728738332016672) (lf 8265060179407863906358) (lf 1400875))) (node (node (lf 73733) (lf 105015911211163) (lf 3408153) (lf 891813890416492552)) (node (lf 10403111059) (lf 14564335753) (lf 3539313) (lf 8191246166121964421146)) (node (lf 6375596059) (lf 47834326425623) (lf 7527046286976412385308) (lf 6375596059)) (node (lf 846773498580123788) (lf 7315497005) (lf 981886979388653626) (lf 846773498580123788))) (node (node (lf 95118293082253) (lf 69823350956063) (lf 3473717) (lf 7674521151578461880332)) (node (lf 2214780949) (lf 44535388921869) (lf 3473789) (lf 936849888703545382)) (node (lf 6510092321) (lf 122060489244874) (lf 8265123215508996046876) (lf 6510092321)) (node (lf 1450033) (lf 2023603) (lf 105561572687936) (lf 1450033)))) (node (node (node (lf 1138823) (lf 12550824099) (lf 1007707) (lf 8456699990)) (node (lf 1695879) (lf 141300197744817) (lf 3211591) (lf 7674755343157132083220)) (node (lf 120409073885339) (lf 16040730831) (lf 102263641784378) (lf 999917876880851032)) (node (lf 11544051844) (lf 1008928926708908190) (lf 94564845797420) (lf 11544051844))) (node (node (lf 1122437) (lf 9076653869361651826838) (lf 3514795) (lf 7969660047360073564168)) (node (lf 14026940557) (lf 1459208065340948484) (lf 3539291) (lf 1071957876451164182)) (node (lf 103914654638229) (lf 1794259) (lf 119856096542810) (lf 103914654638229)) (node (lf 12550774955) (lf 141302345490641) (lf 981884782378696758) (lf 12550774955))) (node (node (lf 221195) (lf 855787295844155546) (lf 3293467) (lf 1071957875511640072)) (node (lf 1220629) (lf 99739700883462732043010058) (lf 3408249) (lf 828759099197227040)) (node (lf 10805829783) (lf 66526963769431) (lf 774704906270769180) (lf 10805829783)) (node (lf 4228243499) (lf 7449976913) (lf 8265123232001670463546) (lf 4228243499))) (node (node (lf 112711552835717) (lf 106115691405495) (lf 3424567) (lf 936849886958714892)) (node (lf 5972959255) (lf 114912724082829) (lf 3383707) (lf 8191246172719034187814)) (node (lf 123708011454623) (lf 6510321755) (lf 85770363666460) (lf 123708011454623)) (node (lf 401453) (lf 8523817079) (lf 1008911877701107776) (lf 401453)))) (node (node (node (lf 1597579) (lf 20669939732) (lf 2105533) (lf 119854821326938)) (node (lf 7600842271574581133446) (lf 141300197695649) (lf 3195211) (lf 828750302432985110)) (node (lf 8043492070650799079562) (lf 16040845519) (lf 105562176667712) (lf 8043492070650799079562)) (node (lf 88859811120685952352403462) (lf 122610177917086) (lf 981879285223211052) (lf 88859811120685952352403462))) (node (node (lf 1105927) (lf 12886417590) (lf 3244301) (lf 8191029983444245594120)) (node (lf 11879587985) (lf 13893165251) (lf 3440993) (lf 8191246163922941165590)) (node (lf 846764701413228684) (lf 14698569875) (lf 123154362990688) (lf 846764701413228684)) (node (lf 1417261) (lf 61029808365639) (lf 100064014680118) (lf 1417261))) (node (node (lf 1269899) (lf 12685107373) (lf 3457321) (lf 7674755336560062316552)) (node (lf 85771907383428) (lf 13758980291) (lf 3506553) (lf 1071957877122252832)) (node (lf 14966579355) (lf 1843417) (lf 8043618171436002656284) (lf 14966579355)) (node (lf 12819243183) (lf 202317522370608) (lf 1008908579166224442) (lf 12819243183))) (node (node (lf 7527046280383705464964) (lf 106115691372703) (lf 3211583) (lf 8191029990041315360788)) (node (lf 5972860937) (lf 13960323212) (lf 3539327) (lf 936849889374634032)) (node (lf 1008894837821505680) (lf 6510321693) (lf 7527109346167288709164) (lf 1008894837821505680)) (node (lf 106114751766673) (lf 8523800679) (lf 981896877006602316) (lf 106114751766673))))) (node (node (node (node (lf 548883) (lf 1466419) (lf 7986667575) (lf 119854821228630)) (node (lf 1433745) (lf 1581121) (lf 3408193) (lf 828759098391920660)) (node (lf 85231410240267290920763402) (lf 7449747535) (lf 837769595309211702) (lf 891817192172601406)) (node (lf 6644097059) (lf 69825498701911) (lf 8043645201829859950636) (lf 6644097059))) (node (node (lf 1089541) (lf 105015777091751) (lf 17248821441) (lf 123153759010912)) (node (lf 2214731785) (lf 4765294659) (lf 3342673) (lf 828759098526138390)) (node (lf 18143888236557) (lf 15101206735) (lf 1008918476045942860) (lf 18143888236557)) (node (lf 3288653833) (lf 53332287299617) (lf 864791189785149494) (lf 3288653833))) (node (node (lf 1368199) (lf 11585104751532957909018) (lf 3260687) (lf 828759097586614280)) (node (lf 10403094675) (lf 14564253833) (lf 3441009) (lf 828753601236353050)) (node (lf 6375612447) (lf 1720468) (lf 9329164408) (lf 6375612447)) (node (lf 11611234445) (lf 1654954) (lf 8265060181606887161914) (lf 11611234445))) (node (node (lf 80999653353768227677749252) (lf 1564735) (lf 3375413) (lf 7674512144379207122956)) (node (lf 100065692762246) (lf 8043708269824413548682) (lf 3391869) (lf 101166210383910)) (node (lf 4362346525) (lf 104576584816600607743361050) (lf 918820093944234012) (lf 4362346525)) (node (lf 12819226791) (lf 679987) (lf 981890277923536960) (lf 12819226791)))) (node (node (node (lf 1204357) (lf 12550856883) (lf 206716307161176) (lf 123153758814294)) (node (lf 1695883) (lf 106115691421881) (lf 3547567) (lf 909808493555908628)) (node (lf 120407194837147) (lf 7449731143) (lf 100064618807350) (lf 114361557975108)) (node (lf 11476983971) (lf 69825364418639) (lf 918828890037256236) (lf 11476983971))) (node (node (lf 4630618117) (lf 9076653869361651925158) (lf 3350935) (lf 7453115184498247565320)) (node (lf 9731940489) (lf 14161633475) (lf 3391835) (lf 936849887629803542)) (node (lf 88521223397525) (lf 1008921229322190992) (lf 9060728918) (lf 88521223397525)) (node (lf 11745468587) (lf 12986944727638820388896) (lf 918834387595395126) (lf 11745468587))) (node (node (lf 139273) (lf 102816351084699) (lf 3490073) (lf 936849886690279432)) (node (lf 12013723795) (lf 1777801) (lf 3359091) (lf 8781650062872800903194)) (node (lf 4228112407) (lf 52232641372183) (lf 8043555121041219354652) (lf 4228112407)) (node (lf 1433647) (lf 1957999) (lf 1008908577555529786) (lf 1433647))) (node (node (lf 112710479126669) (lf 69823216705591) (lf 3506485) (lf 828753600296828940)) (node (lf 1543675913) (lf 42336231399437) (lf 3506557) (lf 972878685722574886)) (node (lf 53330676293649) (lf 122060489244826) (lf 981870488727535644) (lf 53330676293649)) (node (lf 3288719405) (lf 1728691) (lf 8265123235300205346880) (lf 3288719405)))) (node (node (node (lf 1204359) (lf 12550824083) (lf 1007675) (lf 1008926170144309338)) (node (lf 1433759) (lf 141300197744801) (lf 3227975) (lf 8191327227616722354196)) (node (lf 120409073901723) (lf 13893198023) (lf 1008908580172857402) (lf 1071978764487606340)) (node (lf 6912532515) (lf 123160269373598) (lf 94566053756972) (lf 6912532515))) (node (node (lf 10000375941) (lf 9076653868811560468630) (lf 3383707) (lf 8191020976244990836744)) (node (lf 10805715081) (lf 56630687883331) (lf 3318163) (lf 7305766419586253045782)) (node (lf 103914654638221) (lf 1728707) (lf 119855828156506) (lf 103914654638221)) (node (lf 12550791339) (lf 141302345490593) (lf 981884782781349942) (lf 12550791339))) (node (node (lf 352267) (lf 846779546229620890) (lf 3440925) (lf 909801896486141960)) (node (lf 237589) (lf 12175202411205714526218) (lf 3424633) (lf 891813892027105312)) (node (lf 14966595743) (lf 6510288983) (lf 8043600157037493141532) (lf 14966595743)) (node (lf 4228243495) (lf 7449747505) (lf 981886980193992762) (lf 4228243495))) (node (node (lf 112711552966797) (lf 106115691405487) (lf 3359035) (lf 8781650055176219508748)) (node (lf 5972877321) (lf 13960323274) (lf 3408255) (lf 8191327237512327004198)) (node (lf 106113677893777) (lf 6241869901) (lf 7527091331768779194412) (lf 106113677893777)) (node (lf 4362477613) (lf 8121147495) (lf 105561170165824) (lf 4362477613)))) (node (node (node (lf 1335443) (lf 2523156) (lf 2097340) (lf 119855223980122)) (node (lf 1187857) (lf 141300197630113) (lf 3244363) (lf 7969714098252183502870)) (node (lf 8043618172539944263818) (lf 1712209) (lf 105562176798784) (lf 8043618172539944263818)) (node (lf 100617059360931) (lf 1843297) (lf 1008900882584829996) (lf 100617059360931))) (node (node (lf 73735) (lf 1573049) (lf 3326221) (lf 828750301493461000)) (node (lf 14027071633) (lf 113263053914246) (lf 3490145) (lf 7674755344256643710998)) (node (lf 846763051944411276) (lf 14564352149) (lf 123154363039840) (lf 846763051944411276)) (node (lf 26941055131661) (lf 61029808136231) (lf 864793388808405050) (lf 26941055131661))) (node (node (lf 1400971) (lf 12685107357) (lf 3391789) (lf 8191327221019652587528)) (node (lf 5838659603) (lf 14698520779) (lf 3539321) (lf 8191327234213792120864)) (node (lf 12819095703) (lf 1794139) (lf 8264979100320919928860) (lf 12819095703)) (node (lf 16040468655) (lf 202317387923504) (lf 102262635282490) (lf 16040468655))) (node (node (lf 81605370723245044590002182) (lf 105015911309487) (lf 3277119) (lf 828750302298767380)) (node (lf 5972959241) (lf 1695823) (lf 100064618266635) (lf 972878686393663536)) (node (lf 1008911880453079196) (lf 6241755165) (lf 8043618180232095678508) (lf 1008911880453079196)) (node (lf 105564995961004) (lf 8523800663) (lf 1008918474770874444) (lf 105564995961004))))) (node (node (node (node (lf 77978150488493595035746308) (lf 450611) (lf 2023606) (lf 119855223881814)) (node (lf 1695889) (lf 175926223028272) (lf 3440961) (lf 936849887495585812)) (node (lf 85232590831888008332066826) (lf 5302214727) (lf 864791193073483830) (lf 972881985465417790)) (node (lf 1368227) (lf 53332690001951) (lf 864785694508711980) (lf 1368227))) (node (node (lf 872488965) (lf 135802505339063) (lf 17248813248) (lf 8456700006)) (node (lf 5435957257) (lf 5033730115) (lf 3359063) (lf 855785094336987158)) (node (lf 18143888187405) (lf 15101206733) (lf 119855827861590) (lf 18143888187405)) (node (lf 19864616998) (lf 12986944728738600517712) (lf 8043645207327418089526) (lf 19864616998))) (node (node (lf 1630343) (lf 11585104749883086422042) (lf 3293455) (lf 855785093397463048)) (node (lf 12013707411) (lf 1630345) (lf 3457393) (lf 8191102050933888303130)) (node (lf 2080595991) (lf 1769620) (lf 6862963500321660567580) (lf 2080595991)) (node (lf 11879686285) (lf 893005) (lf 918836586618650682) (lf 11879686285))) (node (node (lf 81000833945388945089052676) (lf 69823350956091) (lf 3391797) (lf 675616914483101708)) (node (lf 100066162565254) (lf 1679437) (lf 3416479) (lf 891813892429758502)) (node (lf 6509830173) (lf 104576584825607806998102042) (lf 981870486714236956) (lf 6509830173)) (node (lf 16040452263) (lf 13651140118577370775602) (lf 1008911876090413120) (lf 16040452263)))) (node (node (node (lf 1335429) (lf 12282388643) (lf 25233924184) (lf 8053899350)) (node (lf 1302663) (lf 141300197744825) (lf 3227973) (lf 936830091722784788)) (node (lf 102814874558611) (lf 14027448523) (lf 100064618856502) (lf 999907981276201030)) (node (lf 1417379) (lf 123710025195727) (lf 918828890439909420) (lf 1417379))) (node (node (lf 9463472261) (lf 9076653869361651925142) (lf 3449251) (lf 7674476113383164837896)) (node (lf 10805715085) (lf 115462278529219) (lf 3440987) (lf 972878684648833046)) (node (lf 86322065875085) (lf 1728595) (lf 1008926172627337306) (lf 86322065875085)) (node (lf 102815948431523) (lf 141302345490649) (lf 100063611895862) (lf 102815948431523))) (node (node (lf 79174032212100) (lf 855787295844221098) (lf 3195163) (lf 972878683709308936)) (node (lf 14161207443) (lf 118761216065672) (lf 3252619) (lf 828753601639006240)) (node (lf 6375858207) (lf 103367511432038939215151126) (lf 8264916049926136627228) (lf 6375858207)) (node (lf 3288719403) (lf 8523735143) (lf 102262635151418) (lf 3288719403))) (node (node (lf 95118293049477) (lf 96111964126363120197550110) (lf 3522869) (lf 101164465553420)) (node (lf 5972877333) (lf 51132727140421) (lf 3539325) (lf 999900283486847014)) (node (lf 106113677910173) (lf 122060489179290) (lf 1008892086491807772) (lf 106113677910173)) (node (lf 401455) (lf 16510501042) (lf 981890279936835648) (lf 401455)))) (node (node (node (lf 1335431) (lf 2523186) (lf 893021) (lf 1008926171352268890)) (node (lf 1695903) (lf 106115557105825) (lf 3342663) (lf 6125012669280108625942)) (node (lf 120409073868947) (lf 16040714443) (lf 102263641915450) (lf 8781650087062056714310)) (node (lf 6912598055) (lf 1008928926708908190) (lf 8265123224305089069100) (lf 6912598055))) (node (node (lf 1155205) (lf 12886417590) (lf 3178765) (lf 828744803935240200)) (node (lf 11879456905) (lf 56630687948871) (lf 3375457) (lf 909809593067536406)) (node (lf 103914386137229) (lf 1728659) (lf 119856096591962) (lf 103914386137229)) (node (lf 12550758563) (lf 141302345441441) (lf 1008906380142968886) (lf 12550758563))) (node (node (lf 614411) (lf 855786745484361882) (lf 3309863) (lf 936823494653018120)) (node (lf 10537312403) (lf 120410416455883) (lf 3449251) (lf 972878685319921696)) (node (lf 10671579287) (lf 8120901719) (lf 8264961085922410414108) (lf 10671579287)) (node (lf 7449600047) (lf 7315529777) (lf 981886981401952314) (lf 7449600047))) (node (node (lf 6346382602072256233604) (lf 106115691405471) (lf 3391803) (lf 828744804740546580)) (node (lf 2214764553) (lf 114362968260748) (lf 3441023) (lf 8781650069469870669862)) (node (lf 123705863938193) (lf 6241869853) (lf 8043600165833586163756) (lf 123705863938193)) (node (lf 532529) (lf 8121147479) (lf 105561572966464) (lf 532529)))) (node (node (node (lf 1597587) (lf 1499191) (lf 14093884496544902529118) (lf 119855224127578)) (node (lf 1140957193) (lf 7121298999747529801888) (lf 3178833) (lf 8191075027137100775446)) (node (lf 8043618172539877081226) (lf 6510223437) (lf 105562176946240) (lf 8043618172539877081226)) (node (lf 95668720124038) (lf 53332690018385) (lf 94566053888044) (lf 95668720124038))) (node (node (lf 581639) (lf 1531963) (lf 3162383) (lf 7969714090555602108424)) (node (lf 14027202705) (lf 14564335815) (lf 3514795) (lf 8191327228716233981974)) (node (lf 846764701413179532) (lf 1769682) (lf 9060679782) (lf 846764701413179532)) (node (lf 1351139265060642858) (lf 16040681643) (lf 8043645209526441345082) (lf 1351139265060642858))) (node (node (lf 1663115) (lf 12953559213) (lf 3440941) (lf 8781650052977196253192)) (node (lf 5838725143) (lf 13893198019) (lf 3187075) (lf 828755801064947750)) (node (lf 14966579351) (lf 52232909840411) (lf 864776896133988380) (lf 14966579351)) (node (lf 11745452199) (lf 1007735) (lf 102263038083130) (lf 11745452199))) (node (node (lf 1187979) (lf 105015911309471) (lf 3309887) (lf 7969714097152671875092)) (node (lf 1261056276323024916) (lf 5436465227) (lf 9060679691) (lf 999900284157935664)) (node (lf 1008911880453079184) (lf 1826911) (lf 8264979109117012951084) (lf 1008911880453079184)) (node (lf 97318457409680) (lf 8523800631) (lf 112158239932492) (lf 97318457409680))))) (node (node (node (node (lf 1106053) (lf 483379) (lf 206716307161176) (lf 123152148201558)) (node (lf 1302667) (lf 175926223028256) (lf 3473729) (lf 972878684514615316)) (node (lf 85232590957989897477251082) (lf 6375989323) (lf 100064618528822) (lf 999903583229689918)) (node (lf 1400995) (lf 52232909938767) (lf 864785694911365164) (lf 1400995))) (node (node (lf 4630585349) (lf 105015642841239) (lf 3195139) (lf 122058139721822)) (node (lf 5436088337) (lf 5033746499) (lf 3424599) (lf 101165136642070)) (node (lf 51129505521685) (lf 14027432081) (lf 9060532310) (lf 51129505521685)) (node (lf 19864616968) (lf 12986944728738600517664) (lf 8043699250522946633782) (lf 19864616968))) (node (node (lf 1122313) (lf 103916399648923) (lf 3326223) (lf 101164197117960)) (node (lf 14161191059) (lf 1777873) (lf 3482023) (lf 999900282681540634)) (node (lf 4228112411) (lf 48934106488855) (lf 7084324429206577840156) (lf 4228112411)) (node (lf 12684992653) (lf 892973) (lf 918836587021303866) (lf 12684992653))) (node (node (lf 81000834017446539126980612) (lf 69823350956087) (lf 3424565) (lf 7453160222693544607756)) (node (lf 819742003734659206) (lf 44535388921925) (lf 3441021) (lf 909828290939273254)) (node (lf 53330676293661) (lf 122610245001371) (lf 85769960734748) (lf 53330676293661)) (node (lf 16040583343) (lf 2023635) (lf 105561170034752) (lf 16040583343)))) (node (node (node (lf 1597573) (lf 12282388627) (lf 1040507) (lf 8456552534)) (node (lf 1433735) (lf 106115691323553) (lf 3342661) (lf 8191246162823429537812)) (node (lf 120407060603027) (lf 14966989007) (lf 918836587893719098) (lf 936859785516154954)) (node (lf 1417349) (lf 123160269373646) (lf 981879282807259180) (lf 1417349))) (node (node (lf 10000343173) (lf 9076626847213796245654) (lf 3482023) (lf 828743704423596040)) (node (lf 11879456909) (lf 1459208065340948484) (lf 3490139) (lf 999900282413105174)) (node (lf 88521223348365) (lf 6107619411) (lf 119855827959898) (lf 88521223348365)) (node (lf 11611234467) (lf 123710025179297) (lf 8265123229802647207990) (lf 11611234467))) (node (node (lf 106507) (lf 855787295844221082) (lf 3277083) (lf 999900281473581064)) (node (lf 14161240211) (lf 1663051) (lf 3375481) (lf 8191102054232423186464)) (node (lf 10805829787) (lf 1777753) (lf 774704905868115996) (lf 10805829787)) (node (lf 4228259887) (lf 16040706222) (lf 102263037804602) (lf 4228259887))) (node (node (lf 112710479093893) (lf 96114251522628260181950494) (lf 3359031) (lf 909828289194442764)) (node (lf 2214780937) (lf 44535388872717) (lf 3359103) (lf 1071957877524906022)) (node (lf 123705863954589) (lf 120410617757850) (lf 85769960865820) (lf 123705863954589)) (node (lf 4362477613) (lf 2023543) (lf 981890280339488832) (lf 4362477613)))) (node (node (node (lf 1597575) (lf 20669939732) (lf 208915397443676) (lf 1008926171754922074)) (node (lf 1695919) (lf 106115288670369) (lf 3162443) (lf 6125039690877872898070)) (node (lf 6862900449933387776138) (lf 16040714439) (lf 102263642112058) (lf 8781650092559614853200)) (node (lf 6912663591) (lf 123160269275294) (lf 981879284820557868) (lf 6912663591))) (node (node (lf 1220741) (lf 1515702) (lf 3195149) (lf 7969669054559328321544)) (node (lf 14026940553) (lf 12027664488512300269574) (lf 3408225) (lf 936831191234412566)) (node (lf 846764701413228692) (lf 14698569923) (lf 123154362843232) (lf 846764701413228692)) (node (lf 6862972516324592599178) (lf 1013431976446263456) (lf 100063612026934) (lf 6862972516324592599178))) (node (node (lf 1155211) (lf 12953559227) (lf 3424553) (lf 8191246156226359771144)) (node (lf 10537312389) (lf 13893214411) (lf 3473785) (lf 999900283084193824)) (node (lf 12819095707) (lf 8120967257) (lf 819740902141902876) (lf 12819095707)) (node (lf 11879702699) (lf 202317522370640) (lf 981886981804605498) (lf 11879702699))) (node (node (lf 7526974222789667537028) (lf 106115691372719) (lf 3522875) (lf 7969669061156398088212)) (node (lf 5972959253) (lf 13758972044) (lf 3506559) (lf 101166881472560)) (node (lf 864779649745649808) (lf 6510321741) (lf 819749698234925100) (lf 864779649745649808)) (node (lf 106114751783085) (lf 8121147447) (lf 112158239801420) (lf 106114751783085)))) (node (node (node (lf 1597603) (lf 34638307581975) (lf 14093884496544902529086) (lf 123153356210272)) (node (lf 2214731789) (lf 9445602264933327044768) (lf 3211601) (lf 828753600967917590)) (node (lf 1286173) (lf 12396644407632502292496) (lf 105562176995392) (lf 1286173)) (node (lf 100066766635142) (lf 53332689952801) (lf 94566456541228) (lf 100066766635142))) (node (node (lf 1122439) (lf 34638576050203) (lf 3211535) (lf 8191075019440519381000)) (node (lf 1812127763) (lf 1712327) (lf 3285391) (lf 8781650060673777647638)) (node (lf 2214846491) (lf 14497235092) (lf 9329115238) (lf 2214846491)) (node (lf 1351139265060642828) (lf 1949898) (lf 864793391090106426) (lf 1351139265060642828))) (node (node (lf 1155085) (lf 12953559197) (lf 3457325) (lf 666609715228344332)) (node (lf 5838921751) (lf 14698537163) (lf 3219847) (lf 828759099599880230)) (node (lf 14966841503) (lf 104576584825608357357961290) (lf 8043645193033766928412) (lf 14966841503)) (node (lf 12819226795) (lf 974899) (lf 918839882871832640) (lf 12819226795))) (node (node (lf 1187975) (lf 864796144299262110) (lf 3350935) (lf 8191075026037589147668)) (node (lf 1269787) (lf 5436465223) (lf 85770967695388) (lf 8191327243009885143088)) (node (lf 1008911880453062800) (lf 53332690034775) (lf 837764096744439852) (lf 1008911880453062800)) (node (lf 105564995960976) (lf 7986798679) (lf 112158642733132) (lf 105564995960976))))))
set_option maxRecDepth 524288 in
private def p13342 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1f7623684db08151f6e10280d3042d1f6610282168faf112c3b947d58116021c02e8059072e0db23e9c4d108ca1dca110c4030441115602e805908a913d6263842f07ad11c623884f4885710bc26341dd88560ada0c5c1dd031606723e8c18503391f3e1fc841e82a702e40a980988f9b061c0db44ef89de133a32fc2e905ce197a397c1f30e5d1f2e1ec87c9885e135a3e3c35d05a11f1625784de8f87016c0ef80988f83055406480e68403098c0d4824c83f7080404181fa8f7f1d2424247bd84e2082c12647bb879a1bd23dcc1df05010cae058832a8f6f0dc41d3435f87120d7a3dac33106851ece1e2845e896f12dc1d247b182220daa3d7c34f06791eb61f8840a8f57035c1a147a986620da23d3c1110f4b0cc41b5416f82ea05bc04c47a384b2106a3d0c35906791e7e13182868f3b06c41e0479b882e0f74205479984ae106a3cbc1b10499091610382448efb1df420544ad888612b4269840a8f2b015c056809884df002c0c8411b847e09ba08bc0a100560bbc03340cf822e046c06783688f27056c070439186b60e4222ac33106dd0a6e02981d108a90a5614d829508351e46180843c8f17006c06c4771801605fa3a8c27f0502096c3a8428f86e2117a0ecc28f03b21e123a8c20b04a509d613a80988e4f057c39343a387460c7a39ac2a3056d1c9e0f3873489e3081c12044ed85de0192275c21508ca120c14241c7838e106a146c28d083513a63a0819089cf079c1e744e5806205fa271c489050d05260a4843c89bb079c140402f805e05fa26ac4df095e0e92118c0c101c108a611483e90461133602784cc8867103c21940a5814a0c7a265c40f0e4d12ce02784b2897b104c3b844bb806e06421b2c40f0ea10d7e208836485a710441af4067809e019a082c0510209018e027806280ab015416942b7807a0ada083c051020d0b4602a82d080cb013c032441d881e1072120c41304810d8e208836286c310441b0432988220ca2122c4130489090e2098242883f103c20f404d80820132253c4d5094d115e26a8456892f1394265445b89ca116a21ec4dd0879122e26e84968913122c2444477891611da236c48b08d911862458460895f12f425d44a3897a12ba1f2c4f107c911fe23f84a2891f11fc247441789da105a26fc4eb082d132e2718416898f13a420b445f89ce105a1f2c4cb07c9110e208878a8843103c21042e380ba0b8a03cc05700f1068602181a0833f010c0cf419d808606720dbc05b036d039e02080e680ef015c03b407580ae01d2070c04101c1046602c8118822f016408b4429898e117a213c17902ee0ebe211873c870f0e241c3842704dd0aee02282ba853f0ebc0a98396853b0a7c20c829c833310a40cc4399810202141cc407b888601ea222c02d007e1112266c49500cd1326264848b09120a2224cc4df093112fe042809703f912ce0128066891b02140ff447b810210fe04981fc887b10f403d442780f6110c25f847a800b001403d843f084d11f6060815c81c70104071415d808205740704103828e0144081426d808203041364451899a1232136c15101c1040e136810308fa12cc2284495892a01ea3c7c03503861e360c3819088ab08fc03d845502051e063c082888f170dc4197837f06c11e260f782888f0f0994142447589ca11d23b1c03f005e1d8a0e2c0af03891e1605c81fe8f07128c23f843a8f03134c24241c5838a07f23bfc4090efb105c26884e509c51dee2348459898e11623bcc081011a01323bbc0410182038a3bac3f1081112ae27284aa89a713542694753840e085a239c75308e510861fd838308411dce10382148ed302b43b444ef89e213bc3ad44478156111a3b8c2070ee1039602080e48ee308543a582428edf08543b6c759081110de26f8436886710cc2104495887a137421a444780ae00b403a442b892a01ec21584468883110403d4493899a124a026c02f00991da602b812f0ed1113e25f844e8ed70b2c19e444d89be113222ac44d087f137c21f411b80b2046a222c0ab009910a622a807b0852111208ec059019204723b4c03300e9131602181e3030a0672217c42f09891c9639284068ecf003c00f81908ecb107c219c4ef0866138627084168ec702cc026476180b20472393c3f10e4d1d2e3a584728ebf0de40b283a68ebb01ac17c4129820204a23adc3f108cd1d66268846589ca11923abc33106791d56198833e8ea710cc240475187fa10823a7c169050d11be278846e88cf103c210442d88ce0a1c21684848e9b13bc3a5c4f108c51ce610b844b882e1ce4233422181be0882218c431089512a627884a888e310b42388220894b13c4252445388a61d2626a84668e8f100c1a980df06991d1616d82f28e87101c25cc3a509a6135425c47418312061c129473185521cc239fc25904a51cf612e841a8e77021404a81788e731354273473783120fb239ac31901311a3e3498679068e1a3a0bfc03f009905ee0bf808102f51cce0ed83ce8e63017418982e28727108c20d438f872602541c7472f882e0a1427184e509051cb612f841a8e570d7c20b84a909e21382394c1bd082e117c26384e886530dc41b0432386460ca404c47278812107c392c4cf0e4713c4277472187ea0d54205471f86660cd4010471d878e07cc1ed471b86e210441bf832f06bd1c660f983c70379) (ReplayFast.packedGroup 6 0xfc40f1469b86620cd43b0414f829e1d82107c20f0ec119f6010810d10f919ee33d863b0ffe18ba25bc371096d19de19983428c7b016402d825283ff057c127410f821e07fa31bc1d703b60f02276c02b09d909be00d826e8c6318dc33e863101de19da31bc63d0c6e03d434d463d81d203ac31e4793845e1e4c115481d90ba180c1c18614885b10b410a46fb8c9a1bec0d186ea83c7207444a419d83c6067237ac7010dea068c32e428784ca0a1a187c30f0f7e1dca085c10b06d506fe1e481be914f08bc452c0cd07d9228e10688a283ef07dc1e048a3841e00820f2c1e50339228629d853306fe14aa19fc71f0042035419f485787d608aa429c2650481031606280c707d920d63b9826509e120ae28983830a2120063e9877483ef0f0c18a83cf03ee076c13081c90fdb10940e342ab832e187a0fbc3c3062a07dc1e7427f8082023413f822883ff0ce41b541f787860c54130841b002e07fc0c7818d011e020c15581f68d831b042604727847621fa1d8c4090eea214a155c05d05c20084087833906d60eb41d882bb106907fe03986b705b6076c0ff808102ea1fb2034c08f079d005e13081b10782005c0348111105609440f3815f0ea101a60348017052309840fcc425083501a603481b107860f0418a81f785c60aac3d0401783620f041e1805d075e0a4400b806983620f0c1e083150e661ada00bc1b107860f0418a806903f20fac130805d05c6005c13a8251021202640fb8857039109d61398274852301a4130811110560944400872683f30174130873f049a042408882730132005c17187ef05221ada034c26100d207e40e4489f806a01e244ec333067922561fc860c8e97020c040828089c311b43a5436186c2138238ec499093d080610082848887225422144ef87e213ba1d0c1f30e3a0e8414444ad86a212b244dc783063d22662458434912f01bc09e489581fe04da449c4830f11132626483da8e9f1d3c448c7bf042d11262328448911f0ae4156479f82d21e7a256c3f5095912d606680e2874b12d41d2488d83e20f621b0c4a906c1222e1c187f891130cbc1bf87468447088c12647b984a61ee4127488783e60f62442c49709e61072056c137027602b403c479b8f3611b410a83e107be1df20dec1f103790c3e0f7828485ab0c3c16a82f280230164008887c910721e41264881884a1fba2dcc3f107ee0fcc2dc487f81c208a202fc05f05f121f6127825100b621e243dc05900b6094243cc21104260082413c377104d1e6e26d879a90ef0ddc1b885a690eb0ab401044d5863a0ddc26a471b87e21f7a25bc37f096e1c6a439c2030429107e3fb841e8fd709c410587ea90e31f2c3ba486f81a2086a436c38306a21c922d4c5af06e616a239bc737032121ae40384f2890f1c642148487050921a61c1875e90cf00cc03a486590661032431c86306e60dc42fd48638c2a0ddc2fc48618e36184242fc32f0c1921761c483810c11216e42d861506ea15b242dc37106f215aa42cc06f05f1215e09683428fcb0f8c3f2485587e20fd4302485387e60fd4307485190a2158c1bb856c90a30dec1bc85fa909f0cc4426c037068512e625c87ac89d7099c275484b88da0f7c10a4849815a01d2423c3830839017e02f81be9023204420b484584ae082c138824e80ef00d403b4843840a0852271c4e309f1210639f883f849a055c08c407180e2072241ec833081520ee1e883a490730fec1c48432906f03641a144b7895612da3c0c78108151d2e1f1821489e31d2c278474d8e9a107a40dc40f10351fe61fc87f8906b05fc16648338d821342303c3890c0d20c63df8288848b09143a5877289df13bc20547cf879a1f3a417c14f0131206e24b84d10ee91f160b387c48537051c14d411b83a2046a276c0a109d90d7e197835e8fe70bf440d409f82b22052014c029013d12ce06487f2813b0274259482d82220db2415c36b07d6094a414c1e10131209e18e83a4904b103c263482389a610220cfc185033d208617183c28f930f6c3e4840c903f0fac117481d87fe0fd41fd862482530dd4094472587e21c9240dc2a505ce0b4240cc2d9077d205e24982b68e4b1c9420e47c58f8a0eaa40ac367023104ce1f383eb04650496099841a813f049404f80649027096c08c481188da086a3acc3f5081519662048759042d18b632c82eb0c59203e088820b049d1f763ee8752830711943ec4181830606041f246c188ca086a0a0c1410d81203616d83be901701cc17c4809854e0b42403c46504290126046807f02fa01223fec42d0ea50126020803f0ff90016024800489d70814275480583ea0a22401c2a3055d18e60228041007e196c31c83470cad2006048808d072d03c632680f10c691ff633d87fd0c5e010401f87ff81d218d23fec0410cf600fc31d467b8cf603bc07a86748cf719ec07586988ff703bc36b4633808200fc31c863f01d218ca344c64f0d5e03ac34447f9879a10723fbc2850feb122427c44b5896a1d1a369c0ef0da512d625284b48fe7055407047f188a2126a3f7c25b08351fb61308139027a030c3b047eb81c208ca3dec2570f791fa609c8137006601e23f3c2db05ed06ae0d583c08fcb0dc41c082d28d6f098403981c88cd3017402c836c8ccb1adc33482e70cc91ade17482eb0d6d1f8e3e283a68fc30f1c24b47df842e)) (q (ReplayFast.packedGroup 6 0xee617782e70cc10aee18b82ba87531cfc0ab824c872b0e543ea8098874f0d641a2438b8716148c1b8852087170dcc1bb852c869b095c31e4349840e1a1a195c3790f890c4e13584328617099c32242f180b6016412b8250822b00740d882130f3a0f0c39f8315022a0b8a15bc05b00ba0f0a159c379092d079e0f383c085630c54273429787ee1db4421427f83621ef2117c77b034908ae115822f02b6229c07041538632054a134c2db105907fe0ac81fe84830fd41bf874283b70a9402a87f1056100b601687fe833309ac1048240832b0f9c42b40f181e203ec07786ac818b031406c419384be04e20c1c6e5043e1c0a0c0c48f087505ae18982a9057503763e781f50fed036e0ed848d0e6502a616d836e813f1c7c19e407b871601ea048c2e106d101a6178832a80970c1415382b68093032404f40398dd6087c382401381a21ed2002c04901b605ac002829700720d3c3ac84d108ca02340218013047608dc3f587730a29012606d816b000a0a5c01c834f00d21d642688465012202341cb8043002608ec11b87eb00921dcc28b4049869e1d64267872309a211941fa804500860104207838308421c9413183cb0466080c02483bb0c921ae407582168093011402180410de21a841dc834907c900e61a780690eb2133c3918091011a0e5c020803901ba037c357804b0662065201cc34f007201a41fa8091011a0e5c02180410026012428687eb045e145c1f582b30fb901263ac84cf0e46011402180410706108438686ed04c6064c1148508807301a43ac84cf07ea02440468397008a010c02080390306012429b84fb0a1a1414313872509de1abc38686ed0152075418582690692064c0c0819880930fd410287df01a2012206ec043070603742104183811e010c020818304fd0a5e002816b069e036c14b80d1069a14ac1f8808d0086004c3d687dd09a2144423287eb0fb2141a1a6c52b00d20d3c02180410a321c6c3d6834d0406136c11984890f3d0a5e0b580050a5602440468397075201a41a782970f5a058426c84af074e0dc43da852487531ed4025434d8a0e081428c834d0e9d0a5e0208633052e19fc0778678852f03ac07a869c850f0fec23884208307082c117416b830605ac048808d072e0a5c020803f0d7a196c075869283070a1c034818306a614a20c1c18302d6024404683970a5201a40228041070618e435e80eb0d1d060e0b58182852f1d5402541838a5601a4020803f06a618c40b085410eb21364257875500961edc299416b8026001c06881830a5605ac06c85410a560244046839700d201041fa87dd0eb2145c26c87a7095e012c29986390d7a0dc407783a683070244046839701b601a43ab804b052e14a41d48507094a060a06ec0dd0dd9060e068875b030613ca252c3a90a0e0d5c32b43a987e2034402180410752098c119820b0a220d5c3ee43a986ae13ba14bc7570096024404683970c7201a403f804300820ea41a986f30d7a03bc36d817d052e068c37f43a9808a01043578711068e1c3206dc0db000a0a1e1ab8068846b1fd4143416b86a601a206dc0db02d608d4048808d072e1474034807f02fa05a411d86d6846b05ac29c806882d7036c0b5823500d214641c1851e82d701a40b483ef0816136c24488048153136c24484d9095e05ac1d480a905110d3628c82670a0d08d606d807f011a05f40488041007e0e5c1a6823508631abc3fd864e869b0d3404680db0086004c27782630e4d0d3606d807f011a05f403483ef0122010c01f851f072e05a4367863f03461e0215ac25b049d036e1f78069000a10c415a853b01b614ac2998371065e1c8425684d1099e136407f8465094a12bc3a3834d074e143407488450ea6145a06dc53b056a10c4034800501b61c941e6852681b713bc39281d505060fbc202821d01b60f3429740db8e421364257875f099e1294268846506e20cbc25683a7069a036c074875302050ad6034800506ae02440468397086201a400283e7056a14ac39084d109b21194257875f09fe1ec427e465780860104379821f0d790ad6048808d072e0f9c00283ef0026001c20584d1099e119439182b508621dcc3fc85148c93011401f86570776197229dc3e70f5d10c6034800507de0f9c29d852b086220ac103835705661f7a29dc069070600141a883e70eb21344232843109fb145c15987528863012c1be83e70026001c15ac7b1106d06561a8875909b210c42688465032a0ace0688342832b03f43a981650a2e1ec427f419387761c9206ec041043e1aba025c06911420e0c1c08524800b00140348091011e0234021853d072e150429c83cf0f75001629d852909fa01a4048808f011a011401f80390a7a0e5c2a08539079e0f340c9819501b6037438a865d05660ad402580048a7701a4048808f011a011402180410a7a0e5c29c86a10d720eec1e786be8a7315041c185288a6f141c1c1850c8a2719041dd86488a0309643cb40698a02024403445018a7214dc29d83f30812134423283cd10e21dcc280879d0a2521c60f883c710e1046e0a3811a912301cc17b483190621d4a229c37308bd04a609484530ea5054e0ed81528d0f2244143464d8d0e193407586ac86cb0e041b2487d84ca107a3a8c05700ba0bda112c22507d9004612d805900b6021c044875100211ffe055807883c7) (ReplayFast.packedGroup 6 0xd5c1aa4403880616b41ff85b688071004201860c8a8307c43274533878e0f142c5452f8ade0dec2fe448d891a0082114c229049d123624685328a5714bc01043b98632192a0d6c1ad05e50cae18e832a82c705a40b1856c865314ac19440078772001c07586348a7b19a4246836a8a5f14bc0df451b881e22121c0c3810a3514ce17082ac85730aa415c864a8a5705940b185f08a53189430f83830c19147e0db84ac8a3b0e3c1f2871087030e0430d837f0c1d146e1c0862087cb2074299865f06fe18420dfc2d90785018603081be87730ee41f2868a845312cc11440f38dd603cc34f44ad895a0f0210fc7070d5e087c37641798106024c0bc443f887e05e228bc0d70f690ede1cc83b682df05bc29d45158a2a0dec1b9854a8a2b15241ba858887eb0fd41a8877c891f15541ba85ae88ab21dc2d443a9831a063c002438b88aa0e2a0d6c16b0599046612c8211035a094c1d48118833306a40cc424186a209021d1c0a7074511d6113848e848f0cec23a4071848e01c2273c14309cd0e8e17f83a289bb104c3eb445390f6114a0abc15709b907fe01b83448227044c28a836d07d607fa28ac11306dd144615e82ac8703145c1c0860686ab0d542e5428784ae0a1a1cbc035006e04f201cc09300710a36211872c85170a2c14641c98316145203bc07703910b5616a83968a1b099441c450b85c6007c0db427d84be04f213dc27b04fa0262283c35506ae182a282c7730f7e1e1a281c3c5008108ce259823289e70354010427984f202621b2c4af0ebd0a1e13a8452848709ac1b283810202090c27940df81be0a1a267c3790efd03f60b2835301f911e623c84cf05d20b9c33644cf8e120bbc3374007800e18b417382ef0c5511e6338870f05d61c2a047c08f027509061b88240800b001423c4255800a0952246c0050cc908960028224862f001418b4071800a01c223ac0050c790e560028394813f001404f4453800a220a0a9c00502a50046002801084eb001413a433f800a0cfa1fbc00511450d260028878864700143e1430b800a1e520b7c00502dd02660028098853b00141914021800a0082140c0050e3d080e0b388048307058c144414f82c6034c3fe40cf819e0db2098c033068504ae18c8396812300143328091004103b60d48510811f053c09e408d88221caa03fc00500ae027a01cc48d01c1001e31c8628800b001c0024015846e0a72003c007075e00e2003c007002a064201cc23b0071011612d880e80870d6c17140418822114a01fc20507ed00e62678041007e00e42a0807f01e2010c28580450a51010e02180410452098c23a853c808b133c047808d043a099c14080448073010401f8039086601fe1ac80048073023c046807f008601040be835901da0874140812b00721ab2095c08f011a03b410e8281099e0d54020803f0a560c2c13380f30d4903b6046807f02ee010401f817d06b203b4095813101a2058426781830a1a0fc41a485030f72080c3ef83550a0d060e046807f008205f41ac80430caa0cf2022c041008a1a941a38704808b0114021804103061aca267c51d0a3608ec02180410cc6134426784650e46210c282822904c61f3c28f42fd85d2027212ac059105d083e1b3820f04aa1d82033c2fd05d20c7c3c1806688f31c7c1a1411b828e046c11f8479089a041a332c339066e008231ac6650c6a199c17786ba8ca713f418a879c8a4f1d4c2ec4145881e104c2ee4141810a194a09fc141027e051434b414182821a5212ac52704a9052602881488cb31f4c20344e384ae0932112c8a3044911d627187ce87c70cd406c43298ac205a42b6424388ea12ac12183e306510fde1fb865887b70c741ed466387e61022330c31505c5074e16482f883a3074c0e886dc891f032c247465f903a187232ec3c7110d196e1fd8846860b0c14404465785ce0152034c2ff0e690066186806880130064004411d82aa0472008c25b0cf900260048010862f0efc1e1831710510c1e18382e7073e1fcc38e80a48cab0f9c40f44f5879a13d2038c24b00e221e2189c3830625194e040839687af0f141eb422184120882327c7cb0811132e1e684ca8c9b0f1c22f41bd878e06f2077c6d90d6203bc328464b87860efc0f083ce8c9302e40be40fd81be03f2322c6cd0d3e03bc32042af86fa1e920c0c02b055e0604032463f86a21d62210c265084118f606b887480eb02c43f38035038601d231cc65505d2194a31ac6650d6918ce21187988c631cc41668627861a0b8a300c3070f8d14ee09c8033026d14e601b80350275112612c81b1022a005c42041198186046207ec0d301fa11243ec45378bf20f242cb4533903a188a297c01f036e078440c43d7863a0f5a296c37b0f65149e409824c8a4b007400780d88a47166c18e858a8a430c9417c45198d561a14075864a8a2f18041c18612841f082c10740ed8c9a03b433a80f90c6903b607980ed0c5d14560f283c0886703c4219451187960f02284c44b108513fe1e582cf077d13f60d883c281630b6c1e1407580ea02c43a244fb816201d2277c81d08390536180814d0879139e0538790895b0f3c18a83c2894b0f2c1df448f82b6039a02ac2fd054a0152246c0cb1149014e02981d1088111c60418085079d10ce36a863b01e61a621d4c25907510f9632f868c87730ee434882eb0cc5))) (q (q (ReplayFast.packedGroup 6 0x1ba201ec04f007a02dc3748301013602d427382ae816b07a405b86e90602082432080b50dbe073c0e686e10dba0da4250849f092612641de86e7054e0ba4025860105a20d2c361835b0d3e092408e4369816e1ba404d831f05d20ef43734209808e058410441e98dde0da436f80b5017202040f44369816e0f4c37440bb87a602ea195c0b70dd202bc36f83d308e21bba173c2e70dd902ee05d86ee85cf0b9c189c16b0dcd0b9e05b86e906020b9c24f8499016e1ba432b86e285cf02dc374809b063e0b9c37142eb89661b0a0a4c641004a00ec36f804f016e1ba4180809b01060ba4033831f037206ec24e86dd029205343e686c304921b82157c49d063e0a1617786e284e71a043738267823e048c36180c31029090e0dd80bb877a1b7205bc0b70c8202ec36682098102078a0f7c64501ea11f434041e98c821b340f1c64501ea066611886808227100413383cd083d037e0f984ea819f01d406a84fb056e19ba03ac2b7075101060d1862e802701042ed807504b2106c009842500ea14fc25c40778c6e01da047c3c5065501d603a856f011e0dd430c86070a5d023e00985f300ea15bc2ce81ef030616742418465042a0f843f040758082176c03a8013110101d602085db04b6004c2f9853f00ea098c31282670b6e082c12681b506b20cfa03ac0750b3a189400985f303e60a1424087230082176c04786190c1a0e240f1408f8cca1e9a03ac04101bd01c611d822a8083189400985f304ca01d40f48773106a12f42318749035203fc39180410bfa01c435b81f30b3901d600985050be501061e280410c320abc0f14071802617cc132814f0add004e067808f0bb601d4009825d0a0206c43ce84fd037e094418a873300e1004e08981990bfa14bc1e2844b033215bc00987db0b6d066603a808f01bf005c2ed40cf811e176c03a8273036212b2047c07504ba023c2b783690826004c2db862507fa09ac0678765082e0f2c23b81990781033e312808f0ade01d412e80130b6e0f142fe80cf0c32090c175408f8c4a0a3430f80130b6e09ac10480df0c1901d604780750ade187c00985b7022616741e3837908be1d243ed422183e210aa047c6330bb601d400985b70c1a15bc3ed846308de023c1104075851a01d212fc3c908bd044e207862480eb167403a85fd0792193c00985b70c4a02a6207850880eb167403a83c70c3e004c2db8625081e02a422f85db094e044c30c88890c1902a6189860c811f09ac31240758c3e0dc404740138726187c03a801302ca176c10384130e720dc4327808f8152186203ac075011e0a3430f408f811e0d4c306408f8736189420a801302ca176c3a9846308d61c8c257860d0a5220ec32d401380ea097c0b285db082603441c9861f00261864306835306fe110c1dc85fd011e0f1c2ce444386fe0dc426f87e30946058422143b982ca176c20984d487270a3403ac0750bfa0f140b285db040e14bc2b78413072501d60b2856f0bb60ee40d48245020201d430c43b98ee6118c25483c301620b3c30c83750202217c1b1439381a61ce21b4c37905d70e4c30f42a5854a0bac300889900c90036006878a86470d6c1c7427f8812134c3bf864d0c3509c62fe87f90bfd08a60b98098833b0ee41b4416584ae1ef40da820b033a09fc138822902ca0f9c1914621872e0642191c84d032108a61388257041608a2140c0d70501057e0af832289e30f1c4464421882e212c3bf423589e21d4a119c18f04b206c43ce84fd037e0ac42294223846a10820b2c257044504a60698165025108be0f88197045e210a111c20b044608ca2a0c3c70a821884446466f831e0634010466d8c32065c2d8442b878e10ac07687288cd30f0c31587cc84d3192c0e4c269077d066e0c5819b0391151e0fa85468c931924049878486230c441e7422b87ce08aa333c33b05990c2637283090dd919961be81e2897306341fa87a0857305ac15c82bb077d06760c5819d04990fd60c7828087a3103c1fa886d06a20f4425c4663806a212232fc331109e1cda215c3c708562232262c1850391023e40588910636023a116c793098a1f441168655812603820f1c1e308cd194e16e888e8c9f187c1bb85fc84570fac115448d8f6a035c06a848c89f70b64448433f913a0cfc06b834480bf0c6c02f44f5881e13d225bc03509f5023e16784b680db01b404743e3867a0f8c1a2463d85b20bca1dcc3b9077d18e616c80208227096c0894091821e02422d4c3270eb909a616b85a8825720641e081b50041044e16d880d04d2044c09542d585aa0042305c7c101ce084c15a448f858e0cf216ac1b508a5056624783790c1502a616d83310f5202a40ac82d48c6b18d41b883750a9918d62ca83790a95182e1b8855287570d5c1d544858906121430584968c5b103c22f45d18f6a174226ac3c509a90c4e1fd8312848f0354123407f806601fa048c669012118ae04b864a80e30164038462989fa194c171462187be201c26043db83e20f6a30dc3c50b1908ce1058233049d019e05080668c1f0f1c1e28580811f002c06b808e8337066c25640cf85b6203427e864b06320254067460b87ba208a303c2db101a192c2d4c31105e5088e0c582228b130d4c43441d3888a074a2b6c1f50ad915061e385408adb07c42c245558aaa15ac1b985628aab0dec1ba85f886ab) (ReplayFast.packedGroup 6 0x3de053821a805f00bc22440f3836208cc03b40e988e61e1a066c6cb0d8a0eec3644069866a0cc419980cd0c5201a401040e585e60be403780ca81c31a0c35180eb0c85036613b8278819b007c0d780c88197017431c40c9878219841e140c780620b3205dc275049d02e622287630ef21a6c09c40b78d8213c2030c1f100c102d63a9805481671dcc02a40a781a201d2051c0a50146004a052c37907060f42051c88b09ee12bc2c44077878212b4238807681430d4c1d2409d837e114c0ab83c0813704d420d409189720152041c74909a608541ef840880f705a4111402f856e00ba01ec34d007901b6199865280d30984036404f87e6013a033c5b9080501961e283da80c70aac2da405f8e3203b432e405b812e0b8a02cc3250f420d6417c833110ce1da41db40558bb201542ad80d300b101562e583550e421344269845b00b2034402a85d080b3172c419872080ab140c2e180cf0afa07c41e3805f0f91014e1d38359001700dc005405187ce0fac19a822c809f0fe41ff8610809b0dec12f404b8ece1e3441040498ece0b8a023c57f0b4209942c2403d84ea138a01dc5f50c46059c2b840398eee12d41a1402f89fa06340c7811505c20082015c37d012100a601980c3025a0362013c197000100962898650800708c407080cd0681000600186cd004e1904000802880170364063833c8003000416386e88003000401580030d9a00bc012800b02ed0096012844500061b340a8864106b203ca005c02f0056009400186cd000205c401c864100761da44248681001603ac070869e807700940178423038d00e62138446805f000c366802b0e7605ec0bc82950dbe0f4c1e786ee8057009400186cd025e1a04015864101d61a7c0a880e504560d0a015c445004b009437140298dd603cc07c826d0d01009633582ef0636000c36680270052009404481d900561e12012c0030d9a009432082ef005e06e408b843b08fe02941cd864900060a54366402f80061b340ec86e1004a190401d80a1009e0004017811f09da10d424581fd08f6072c0eb843d029a052c0a386ed0cae1a7c36186e70192083c3e0402f80061b340ec86e1004a190401d82ef0142013c000802f093e127424c81fd039610f40a6814b028e1bb432b869f0d860124373402f814a0e6c21f402b8dc2016402d805d05e21b0c36e82f5047e143a014c0270c8219ac36f802b08a2009c014866a80570bbc21c849b013a0f4c0dd86ef0dba0ef402a86e680531904177802b00061b34014868110061b9413682c101e500a607c86eb1006019a013c031004d009618183010dde054c37640038002000c32080250d3e03a40178680804f00040bf40258966000c3208001004a1a0407b86eb0ee21b8c36186810242057437682c905861ba418480a7073e00f4222866a804b000c32080010099000e0b0804701f61914375804b0dda000c25986c302d61b8c37382bd06ba0c1c3744003804a011c0b0804b0dda03d434086450182028c37280290d8600e400187a50dc6009c15180d90a4a00cc3358123054a060417786e705ca189c374400382b60ad406086e301c608740ca810b0dca0a8c013811f02b61b8404a80930d860c243768143014600ec0b080030cd604e402882a50302098403486e705ca142a001c11f02b61b840498143014600ec001805300d1000e3708143014600ec0018053830e019201cc04702c2078a014c04702c212cc3224025808e058402586ed0c8a028c1f480290cd6009403d821d044e082c10686e301061b94184803905d6009437681430146048c15286e70dc20094376803b00a6018c034c6dd03a201a2031c04f036e0ef40dc86ef00c6075424a408389661b0c09182a5062501ee023816101ea1a043bb864480a71b8c028c6e1004a013c01d80010e6a124424984370882018c0e781b903fa1b7a014c04702c2012c07a86810c8a028c01d802900a21dda001c6e50dba0a6c0298003102d01460aa86c300a2056c37080930066015c376814301820874105820d07ee0364150811f0a7a019436e81d1047e01a42e4835d0dce0aa4372830903b901a611f8051070e08fc02881070236113c03d4065838606da01ec2ef113613b2014c64501960382000c0290c820004375808101e603e40cc402980520b14372402980021bac37180b30d9a02ac33580b70dd20bbc01583a3094211444014001807a0b04372832b0cd601a437180b70dd20bbc05986cd016e1ba417f809b010205041cc839b06b60c7c24f844d093210dc032830500520004373868106ce099c23e86c3027e0412034c03d010a01a414f86cc80d305840254065813602040148065060a09ca025c6cd03de190201ec0b70dd21bb401e839d0dd6012c033c2c10dc9012e05b86e90dda0c7402586e70102020c04280b70dd20e7c366830b0cd602e436f8067037602ea033c0810106021405b86e9073e1b34185866b01661904012803b01721b7c180809b013a10e424981ed099a0e1403486e2809702dc374839f0d9a02e436f808101060214185866b0166190418082a705d207c417e8439086a124c245804b06fe0b4201ec0b70dd21bb417386e5065619ac01e86cd016602e432086df004a02d4373814903d6019a05ac0b30c8202e436f81e9016e1ba4180809b016a0c7c24f84370486027205ac0b7050a)) (q (ReplayFast.packedGroup 6 0xa541f280e1080e19641ea84d3029a0152006c607071e00340688003007200140178067080a16a411b818509ca06241f6833b035a0c6c15f802907ca004c28e86af0e1a0d1c08340298812134426c8465095e02d407883710755003602c80d701aa001402b80730a550016006802900a216a43a8825b00060d0c33b833500c6001407d814b0e8204ac13a815680c70d0c1f585a904b621640378897064204ec084825502fa06cc01e4051801a1d4406a80d700a20cfc140802105b2144431e405981ae035406582f680a3035c2d4875104b6000c00f80fb029606d43a08275013900a6006801b84b60e9c192852101aa03940148740801b181c0068359074e0164290811900fd0036006800300361e8c20283b109a21194439821b07da03440ad401b8832006c0bf819103fe00d416382f8801b181c42d802f0822000c0cf8237002608cc0008107022a018c07e81608007000c11d80508007003400182c703fd000e006832706421d4406c807103221e340c282c7067a04cc00180930959014600682c700a20cf2038c00d0ea206341fa848e801b003417c8445035a0d6403a802900e2211403a80d105e60b3c40587450135028e231846b0e4612bc20e875f0ae1026e017809b10b6028c2938609065e0292051c85b005e028c19780a50435028e2b381290b99026e41983b080e3003417c8445035a0d643f6400d8e8a01c405483430782003417982d7066a0144262828b026619541e7407181520f0417c84450ea20bcc16c82bb059a0d64051866707da0fbc1a783cb01a20b3c01788650436118c39184a909de2184311400d85f201c41a187a109760034212809a80e302a417982d905f211141e080a705f21d4401a8005030a01c2054c78f05f1029e15d8666814b00bc231846d0952136c16983b107c9028e1f5813107ed020e0cf802680f7061c064406586f604ba026c2b1033900fe132830e805f00bc032803f07621344232801700f601343b985bc80f707d401f83b109b6122414484d708b2069c01f83b109a2119407a821a80cb013408e8065007e0ec426d8489009a160c40284d708b21344232821b01ea069a026c04d00cb020c01f404d807e0134032857b02ca0a5c2ba405b81921f3402d866880cb00fc400811a809b00fc01780cf0236005c146877509ae10bc40085c100aa0f5c1e685d2807f013401780170baa081c026802f007e019443183af0bda07dc08d81f5035203a442940658baa00fc0b585f8809b01342ea811b005e019414685ed0b2e004c1e683f902e1019608d8597007e14dc2fc861510c620942178064809b00fc02581a90236165c00983cd024617b40b2810a80970f0c06482dd001e012a01fc02f019e165c1e3811b0a62004c2d480fb03e20f341ec84c10986119422b81a50cda00fc3b985d4807f096c105827b049a0ad40d98109013100be029811b009a00bc01f855f0146178a017c02f009a02942ac811b00f61592052c11b02ce02940c085d4814b081c132842c809b00fc01780550bd615a408d8265029d00be026802f007e02942d281590b5e16c41018483090a11941e380f70ae9029614b803f009a17b430a81670406054424180f90b2d01360178553052e15aa017c04d0ad60134052820b005e165a052c11b081e00fc2f681050c29013601f84250f46046c02685950a9602942c7404d82360ec426d848909ae10bc01f804d0abe15a41d0813e809b013420783b109a20f1c159404d8762135c21785eb078e05dc309403f807e02a41d884d108ca0654026877302ca0152026c0a70152046c207803f0762134c0cb880102ca17042ac804d0af5065e02c80a7875e065405483b109a211940cb80a70169065e0b2803e832b00fc0b280a902362004054811b0ab2060605285c881530604211873d0151060630a856b0236028c30140a98236060405480590aa902a62cb83c70c5a1d24054803e8303165c1e3803f10b618b43a480a98ee605942ea403f807e02a408580128153046c01f81810bf20f142aa80a90b61060601f85b1014e046c1fe803f0b62081411985d504d606040d483c107961d3410b418184d608d201fc03f0302046c1f8840f032a1d4403a818d07ea034419e834f107906563bf83c5052e169a01fc18100ea0ebc068803f02b1060608d8053052e0fc420785530b5e15d41e384ce816318d428a805980b20e9a00dc01b036a08443a080b1107d03ce12c801701e505fe12c80f282ef0f34443417183e621f2076c4f101da06f20b5c3c509b900be119802e82c308842bb415d88220d820adc345058e12d40e982370cf6198c17c4155878a04ba0a9c01302a6045e08b83b082a7020c2c8415190861efc3c4414d88220a3a0a5c25b05a905261e384dc81430dfc050414786660ab209fc3c7027d050e1e3861a827f0ec426884971036104408d4121851a014a041c54101060f2c22e8120825f10841ee83e10edd04b60f881f50b0d048609083c082471974260845b037904860d481bc823b07c40fa85828237187408d885508121344232886f074d046e08d8599078e185c2838855081a0a5c3cd865909ae136c2d985d7085e12240b283a10bdd046e29a84b90c2e181431f811781f21342082c3c702ce041208ac557045e153a085c5b1045e165a083c0270b590416159889281f70b5c0e440f988ca) (q (ReplayFast.packedGroup 6 0x741e38003002a0a3400c801101fe00240248411082e13840ae40158012007412d8003002e0dcc031804d01be01a41058015004203fc25884f900ca0d7c1c483fb059e129420e402183e61224230802e802f1fbc21280090822005c0688810802f1fbc0048017056e096c33b8035015a04340104035868a0ed41cb4019802e03241c58018805f080438c4021804206d4016c3c10786009618a8042803b005c12d801d00a60154049801301ba044c13180350416093c1268109021a062c393401d851a0024001801700ae0dc44408165006a0244014832f0141006600787ab04b602cc058874109e602b200ac1f304a6093c0d48263090d002605980088023005c12d8011010a005407d87e8802b0adc12d841b002a0254422828301a61d04004811f047a0a4c14a82990c160efc18c81a100921abc37e87070d8e087c05f81cf02050056042801704b60b5c16e87e90526093c0a583eb0f550046422801701a6096c00482b7019e04e429d864b00320044040806b01560e44021801d002a093c145804901ce10c200dc0ef000200941dd86d30d51005612d8017056e034c06781390a76192c00c8011015600240408391015e0054145804908ea10c200ac8450029004612d874100f2027c10980e48013004402e807d010e02240458009018e0a341ca401184b6106c00d828d01461d04058801107d602a412782530042077c0b7401184b602c43a08017005e03141d683b3017a04e409b853b005a01e400880210e9603041128432814702d4051401b84b6106c069801b0176031c18c83be81a7096c0d981e704a1006e058825b0e82034c29d801106920084129801b0282057a069c425019f05b411440b1816202e406240cb863a0112063c0b3018d020e18680428093020c022837f009103261b8837300b500be1b5802e818f0db401740c586de00ba05ec2db005d02ee16f802e81730b8401740b5871a00ba059c111005d02c619b802e81530ce4017409f84ae02ea03fc00300fe027c19887a080ff000c03f40a38f4e00ba005c00b0145029e0058328808f002c023403b801600ea009c00b002502960058270813f002c2aa409d8016058a04dc00b0a65026600581448127002c2b640918016148a041c00b10b901fe005885080f7002c2a1407580161732039c00b0c1101c600585be80df002c2f84069801616aa033c00b0b15019600585f680c7002c2f0405b801617ea02cc00b0ac5015e005859a80ab002c2c2405380161682028c00b0be9013600585fe8097002c2ee404980161842022c00b0c45010600585c48073002c2bf4035801615da019c00b0ac100ae00585708053002c2c940278016159a00dc10f005d003e198802e801700d415b800f019e01a400d83f1031a063c00584091002134423284ab004e015404f834305820344123848d04320b3c3f2802e804f003c011c2b70971006e0078035019e0adc00583b109a211943b985c70b9e02441d884d9095e003c01a818d031e0d4418e8827048200ac017400f8006003c0058767080a197c02d400f801600d400d800f0a2e000c02d401b806a0ec426884650016066c001876704de016c3c68331078212b40268471012601e400d828d0e5a02cc43f8357053209f40688864803709bc0cd8726801700d4005825b0836005c15b80330ece00a4084801b009606d40d9878d0c420a740188175076a031c318831680170adc013802f00460d3c0054027806a005c0194023806a005c15b802306b600e426280270052000c005804b0572101416382cb046e092c1f68667000201043414027806a05944404023806a096c011816503f1008e0688035002e096c01382cf07860efc315864b0f1e1e3418882fb004600c402280490f82106c212829908f2076c35380eb0c8d01160688027059e09a40224027804e012601a80170051009e024835b006a005c15b8039098a096c07f810d0212106c3b3842505260a640b28173029616e407384e508161bec26882c7095621643d5838f065a1a241b18381004e1152024c035002e0adc12d8767008a1fbc09e889701f616a4212878f050d011601a835b002e096c02581b50c4100e601a8017056e11ec25f8637013202f40e282f9006601243254035822e000c01c8801081e00d41d884d7085e134422d84d301da0a5c02281550a5a0ddc2a686330a8901162bc81650ae500e61d884d7085e134422d8003028603b42a880650b1900d61d884db0912135c21784d108ca116c0768035025a15442c3859f0512085410d83f307c2049c001827e806b0ec4268845b09ae10bc07684db091200d41e280030c1e15240fa8182806b0ec4268845b09ae10bc076881b006a181c05840358a2a0cc4426878d07820f2c1ec854703ea0dec2c04033822200a612d853909d1007e3da802e801b1e94017400b800607fc04f801f00f500162f380030bbe002c1d884d108ca00143b985bb02a6134c2f484cb0a06098c022802e801708e42d1808302a500162ae80530bca0d5c20684d108ca034c10d40038006001400680390016101411b82cb058e0be401a878f018a12b40bc867a801700140058344801b0e9c290803306b20f8c002c005001a0e9c29081350f420c941ac80b9035900360018039000a181c017800d068a0d3c033823705960b1c33d82f90a3204941c784250d12) (ReplayFast.packedGroup 5 0x2008c00240018002001c14880048003001c0028013031a000c11d80a702f60f3436c80db03ca11c4368800109ca068c31d40038006001403d84b90089000e002800707360a440028007000601340c680f300a201ec01583f501320cf41a7808e800b001c00280090006018a004c005000e00241bb806f06e6003c3d04009800a001c02a800b0066001c004802e8017001c028840f07920dec263842900c10016002800f0f42003403f800b01360044048801b081e105c244809d0f110046009800b001a026c03f84f5000e014c01d802c801b001400f800b0012026400380d1000a003c11d809303f61e8437b8017091e1be4176803480170074002c0050006026a002c00500320e9a002c411000600340028009002a0cbc024800b002100560398105004d0046263842f011a13fc32e400d8052019c029832f06e60e241fd8010800b001402580530ee611a4214842f00bd0016006800500ea0fec19783890023146c27f808c800b104400382650a1a0012006c007001a00a401c804707f60e24233820710d500361b9803f00060102005c00900fd001e15c8007075e0634001825d001a0adc1fa80f301320d0c19e80d1069e002c33781470172032440880490042086c231846b0e4612bc41380a48017063415b83f5067a0d3c06880f301320f2c0018013009e0354061807f00ee0ef4408821b018a0084024800a801b001c15b83a9000e0ebc001879d077e026400680c9064601241e081c10f1e06a40c682b707ea063c26281ab00261dac00880d50cde01b4067819301fe091437a83cd009500460688837018620441e280cd0022040402c400d831a0adc1fa8003003e02e419e80d10cde0d3c06a80c300fe0034408821b06fa0084008846b06ca005200dc0cb0099001e0018013000e0f2c1e082b9077e13143b3826f0f1a061c01b8031074e007c02180970a3e00240b2873b046e038c00d40078242016c3b384710006001c0c8878d0786062418a8025007a007c04c80d1006a015c1bb80b700cd015e05b8056806b026c4084007800611c444f826f0ece026c01b8031003e104406480250c5619a4325831102ca025407380070069016e02d878f0781016e3b3800307820efc3c68037074e007c02180490646020c25f87170e2619cc38082ef000607c403340358a1201a2017c14900e1007605e83bf0786078400e82f70f9a002425b402d83e61322010c3c500b5007605e82f28033000c01b878d0ece00b200bc0670082016c031816903e620c200ac16b00b100461e28040800b001439780288013)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13342 : (runProg 6 (evenMask 217) (s13342,get4 s13342 0) p13342).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1.H4 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h12 h20 h26 h28 h30 h56 h64 h76 h84 h90 h100 h106 h107 h110 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u98 := (R u114 (R u106 (R u100 Z1752 100) 106) 114)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u116 := (R (R (R u114 (R (R Z2607 u98 98) u113 113) 114) u118 118) u122 122)
  have u82 := (R (R (R u114 (R (R Z2611 u98 98) u113 113) 114) u118 118) u122 122)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u114 (R u100 Z2695 100) 114) 116)
  have u124 := (R u116 (R u114 (R u100 Z2706 100) 114) 116)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s13342 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1234 u84 84) u120 120),(R u57 Z3033 57),(R (R Z5791 u107 107) u115 115)⟩,⟨(R u71 Z320 71),(R Z1604 u127 127),Z3614,(R Z7097 u28 28)⟩,⟨Z609,(R u7 Z1986 7),Z4226,Z7731⟩,⟨(R u1 Z825 1),Z2404,Z5236,(R u1 Z825 1)⟩⟩,⟨⟨(R u65 Z34 65),(R Z1364 u28 28),(R Z3234 u64 64),(R (R Z5846 u115 115) u127 127)⟩,⟨(R u7 Z338 7),Z1659,Z3691,Z7224⟩,⟨Z653,(R u100 Z2057 100),Z4524,Z653⟩,⟨(R Z969 u115 115),Z2469,(R (R Z5312 u124 124) u127 127),(R Z969 u115 115)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1469 u30 30),Z3385,(R Z6808 u28 28)⟩,⟨(R u65 Z415 65),(R u116 (R u100 Z1852 100) 116),Z3827,Z7294⟩,⟨(R u7 Z710 7),(R (R u106 (R Z2186 u98 98) 106) u122 122),(R (R Z4730 u124 124) u127 127),(R u7 Z710 7)⟩,⟨(R u82 Z1103 82),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z5534,(R u82 Z1103 82)⟩⟩,⟨⟨Z267,(R u126 Z1546 126),Z3534,Z6895⟩,⟨(R (R Z541 u76 76) u107 107),(R u117 Z1914 117),Z3873,(R Z7588 u28 28)⟩,⟨Z758,Z2318,(R Z4989 u124 124),Z758⟩,⟨(R u71 Z1171 71),(R u57 Z2944 57),(R Z5606 u124 124),(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u57 Z1248 57),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5800 u107 107) u124 124)⟩,⟨(R u71 Z325 71),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3619,(R Z7134 u28 28)⟩,⟨Z628,(R u7 Z1995 7),(R Z4350 u115 115),(R (R Z7742 u28 28) u98 98)⟩,⟨(R u82 (R u65 Z845 65) 82),Z2413,Z5260,(R u82 (R u65 Z845 65) 82)⟩⟩,⟨⟨(R u1 Z40 1),Z1388,Z3326,(R Z6723 u98 98)⟩,⟨(R u7 Z344 7),(R u65 Z1698 65),Z3733,(R Z7250 u28 28)⟩,⟨(R Z675 u30 30),(R u100 Z2074 100),(R (R Z4614 u107 107) u124 124),(R Z675 u30 30)⟩,⟨Z1023,(R Z2479 u64 64),Z5457,Z1023⟩⟩,⟨⟨(R u20 (R u12 Z155 12) 20),Z1487,Z3433,(R Z6841 u28 28)⟩,⟨(R u65 Z424 65),(R u100 Z1862 100),Z3832,Z7380⟩,⟨(R u7 Z720 7),Z2204,Z4926,(R u7 Z720 7)⟩,⟨(R Z1126 u118 118),(R u62 Z2792 62),(R Z5551 u107 107),(R Z1126 u118 118)⟩⟩,⟨⟨Z287,Z1563,Z3568,Z6912⟩,⟨(R u12 Z547 12),Z1928,Z3877,(R Z7592 u28 28)⟩,⟨(R u12 Z777 12),(R (R Z2342 u110 110) u125 125),Z5029,(R u12 Z777 12)⟩,⟨Z1182,(R u121 Z2957 121),(R (R Z5624 u107 107) u127 127),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u121 Z1279 121),(R u62 (R u57 Z3130 57) 62),(R (R (R Z5816 u107 107) u124 124) u127 127)⟩,⟨(R u71 Z329 71),Z1641,Z3644,Z7158⟩,⟨Z635,(R u71 Z2013 71),(R Z4386 u107 107),(R Z7763 u28 28)⟩,⟨(R (R (R u82 Z911 82) u84 84) u90 90),(R Z2449 u107 107),(R (R Z5280 u107 107) u115 115),(R (R (R u82 Z911 82) u84 84) u90 90)⟩⟩,⟨⟨(R u82 (R u65 Z64 65) 82),Z1392,Z3337,Z6744⟩,⟨(R u71 Z364 71),(R (R Z1735 u36 36) u50 50),Z3741,(R Z7256 u28 28)⟩,⟨Z690,(R u121 (R u106 Z2115 106) 121),(R Z4644 u124 124),Z690⟩,⟨(R u117 Z1058 117),Z2488,(R Z5486 u124 124),(R u117 Z1058 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z1497 u125 125),Z3447,(R Z6847 u28 28)⟩,⟨Z440,Z1893,Z3859,(R Z7434 u28 28)⟩,⟨(R u71 Z736 71),Z2248,(R Z4936 u127 127),(R u71 Z736 71)⟩,⟨(R u7 Z1143 7),(R u56 Z2881 56),Z5559,(R u7 Z1143 7)⟩⟩,⟨⟨Z292,Z1580,Z3575,(R Z6996 u28 28)⟩,⟨(R u12 Z553 12),Z1954,Z3881,Z7615⟩,⟨Z794,(R u62 Z2351 62),(R (R Z5056 u124 124) u127 127),Z794⟩,⟨(R u56 (R u20 Z1195 20) 56),(R u57 Z3019 57),(R Z5636 u124 124),(R u56 (R u20 Z1195 20) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R u126 Z3203 126),(R (R Z5830 u115 115) u124 124)⟩,⟨(R u71 Z333 71),Z1651,Z3663,(R Z7192 u28 28)⟩,⟨Z647,(R u71 Z2023 71),(R Z4434 u107 107),Z647⟩,⟨Z943,(R (R Z2453 u107 107) u127 127),(R Z5291 u127 127),Z943⟩⟩,⟨⟨Z88,(R (R (R Z1445 u76 76) u84 84) u124 124),Z3375,Z6761⟩,⟨(R u71 Z368 71),(R u100 Z1792 100),Z3760,Z7275⟩,⟨(R Z702 u110 110),(R u121 Z2128 121),(R Z4666 u124 124),(R Z702 u110 110)⟩,⟨Z1076,Z2625,(R (R Z5502 u115 115) u127 127),Z1076⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u126 Z1535 126),Z3512,Z6869⟩,⟨(R (R Z487 u76 76) u90 90),(R u117 Z1903 117),Z3863,(R Z7452 u28 28)⟩,⟨(R u71 Z746 71),(R u106 (R u100 Z2279 100) 106),Z4971,(R u71 Z746 71)⟩,⟨(R u71 Z1163 71),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z5570 u124 124),(R u71 Z1163 71)⟩⟩,⟨⟨Z296,Z1585,Z3608,Z7050⟩,⟨(R u12 Z561 12),(R (R (R Z1976 u98 98) u110 110) u118 118),Z3886,(R Z7692 u28 28)⟩,⟨(R Z806 u76 76),(R u62 Z2364 62),Z5224,(R Z806 u76 76)⟩,⟨Z1222,(R u57 Z3029 57),(R Z5730 u124 124),Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1235,(R u57 Z3034 57),(R (R Z5794 u107 107) u124 124)⟩,⟨(R u71 Z321 71),Z1606,Z3615,(R Z7118 u28 28)⟩,⟨Z620,(R u7 Z1987 7),Z4314,(R Z7734 u28 28)⟩,⟨(R u1 Z827 1),Z2407,Z5239,(R u1 Z827 1)⟩⟩,⟨⟨Z35,Z1372,(R u126 Z3306 126),(R (R Z5852 u124 124) u127 127)⟩,⟨(R u7 Z339 7),(R u1 Z1663 1),Z3696,(R Z7238 u28 28)⟩,⟨Z654,(R u100 Z2061 100),Z4528,Z654⟩,⟨(R u20 Z976 20),Z2472,(R Z5434 u107 107),(R u20 Z976 20)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1470 u30 30),Z3386,(R Z6829 u28 28)⟩,⟨(R u65 Z418 65),(R u100 Z1853 100),Z3828,(R Z7322 u28 28)⟩,⟨(R u7 Z714 7),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R (R Z4732 u124 124) u127 127),(R u7 Z714 7)⟩,⟨(R u82 Z1108 82),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z5535,(R u82 Z1108 82)⟩⟩,⟨⟨Z268,Z1553,Z3563,Z6896⟩,⟨(R (R Z543 u76 76) u107 107),Z1919,Z3874,(R (R Z7589 u28 28) u98 98)⟩,⟨(R u12 Z770 12),Z2320,(R Z5010 u124 124),(R u12 Z770 12)⟩,⟨(R u71 Z1172 71),(R u57 Z2947 57),(R Z5617 u107 107),(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u121 Z1274 121),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5801 u107 107) u127 127)⟩,⟨(R u71 Z326 71),Z1633,Z3620,(R Z7146 u98 98)⟩,⟨Z629,(R u7 Z1996 7),(R Z4362 u124 124),(R (R Z7743 u28 28) u98 98)⟩,⟨(R u65 Z849 65),Z2418,(R Z5266 u124 124),(R u65 Z849 65)⟩⟩,⟨⟨(R u1 Z42 1),Z1389,Z3328,Z6725⟩,⟨(R u71 Z361 71),(R u65 Z1703 65),Z3735,(R Z7252 u28 28)⟩,⟨Z679,(R Z2080 u120 120),(R (R Z4618 u107 107) u127 127),Z679⟩,⟨(R u117 Z1053 117),(R Z2480 u64 64),(R Z5462 u124 124),(R u117 Z1053 117)⟩⟩,⟨⟨(R u20 (R u12 Z158 12) 20),Z1490,Z3437,(R Z6843 u28 28)⟩,⟨(R u65 Z427 65),(R u116 (R u100 Z1864 100) 116),Z3833,Z7396⟩,⟨(R u7 Z722 7),Z2207,Z4929,(R u7 Z722 7)⟩,⟨Z1129,Z2825,(R Z5552 u107 107),Z1129⟩⟩,⟨⟨Z288,Z1566,Z3569,(R Z6961 u28 28)⟩,⟨(R u12 Z548 12),Z1931,Z3878,(R Z7593 u28 28)⟩,⟨Z778,(R (R Z2344 u110 110) u125 125),(R Z5034 u124 124),Z778⟩,⟨(R u20 Z1183 20),(R u121 Z2963 121),Z5625,(R u20 Z1183 20)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1280 121),(R u62 (R u57 Z3131 57) 62),(R Z5818 u115 115)⟩,⟨(R u71 Z330 71),Z1642,Z3645,Z7167⟩,⟨Z641,(R u71 Z2016 71),Z4394,(R Z7816 u98 98)⟩,⟨(R u20 Z921 20),(R (R Z2450 u107 107) u127 127),(R (R Z5283 u107 107) u124 124),(R u20 Z921 20)⟩⟩,⟨⟨(R u65 Z66 65),Z1393,Z3341,Z6745⟩,⟨(R u71 Z365 71),Z1779,Z3756,Z7258⟩,⟨Z692,(R u121 (R u106 Z2117 106) 121),(R Z4646 u127 127),Z692⟩,⟨(R u117 Z1064 117),Z2490,(R Z5487 u127 127),(R u117 Z1064 117)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z1498 u125 125),Z3454,(R Z6857 u98 98)⟩,⟨(R u26 (R u12 Z452 12) 26),(R Z1894 u53 53),Z3860,(R Z7446 u28 28)⟩,⟨(R u71 Z740 71),(R u12 Z2249 12),Z4958,(R u71 Z740 71)⟩,⟨(R u7 Z1146 7),(R u56 Z2888 56),(R Z5561 u115 115),(R u7 Z1146 7)⟩⟩,⟨⟨Z293,Z1581,Z3589,Z7035⟩,⟨(R u12 Z555 12),(R (R (R Z1971 u98 98) u110 110) u118 118),Z3882,Z7627⟩,⟨Z798,(R u62 Z2356 62),Z5211,Z798⟩,⟨(R u56 Z1197 56),(R u57 Z3020 57),(R (R Z5645 u115 115) u124 124),(R u56 Z1197 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R (R Z5831 u115 115) u127 127)⟩,⟨Z334,Z1652,Z3665,Z7198⟩,⟨Z649,Z2030,(R Z4450 u115 115),Z649⟩,⟨Z954,Z2454,(R Z5296 u124 124),Z954⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),Z3380,(R Z6783 u28 28)⟩,⟨(R u71 Z369 71),(R (R Z1817 u107 107) u115 115),Z3762,Z7278⟩,⟨(R Z703 u110 110),(R u106 Z2166 106),(R Z4670 u127 127),(R Z703 u110 110)⟩,⟨Z1079,Z2632,(R Z5512 u107 107),Z1079⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u126 Z1536 126),Z3528,Z6878⟩,⟨(R u12 Z497 12),(R u117 Z1905 117),Z3864,Z7483⟩,⟨(R u71 Z748 71),Z2295,Z4972,(R u71 Z748 71)⟩,⟨(R u71 Z1165 71),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R Z5579 u115 115) u124 124),(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z317 7),Z1590,Z3610,(R Z7072 u28 28)⟩,⟨(R u12 Z564 12),Z1977,Z3915,(R Z7693 u28 28)⟩,⟨(R Z807 u76 76),(R u62 Z2368 62),Z5227,(R Z807 u76 76)⟩,⟨(R (R Z1230 u84 84) u120 120),(R u57 Z3030 57),(R Z5736 u124 124),(R (R Z1230 u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u57 (R u26 Z1239 26) 57),(R (R (R (R Z3069 u107 107) u115 115) u124 124) u127 127),(R (R Z5795 u107 107) u127 127)⟩,⟨(R u71 Z322 71),(R (R (R Z1628 u28 28) u30 30) u64 64),Z3616,(R Z7132 u28 28)⟩,⟨Z621,(R u7 Z1990 7),Z4318,(R Z7737 u28 28)⟩,⟨(R u82 (R u65 Z840 65) 82),Z2408,(R Z5245 u124 124),(R u82 (R u65 Z840 65) 82)⟩⟩,⟨⟨(R u1 Z36 1),Z1374,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z5868 u115 115) u124 124) u127 127)⟩,⟨(R u7 Z341 7),(R u1 Z1666 1),Z3716,(R Z7248 u28 28)⟩,⟨Z663,(R u100 Z2067 100),(R Z4590 u107 107),Z663⟩,⟨(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52),(R Z2475 u64 64),Z5435,(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1472 u30 30),Z3388,(R Z6839 u28 28)⟩,⟨(R u65 Z421 65),(R u116 (R u100 Z1854 100) 116),Z3829,Z7329⟩,⟨(R u7 Z716 7),(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),Z4923,(R u7 Z716 7)⟩,⟨(R u82 Z1114 82),(R u62 (R u56 Z2786 56) 62),(R Z5540 u124 124),(R u82 Z1114 82)⟩⟩,⟨⟨Z269,Z1557,Z3564,(R Z6909 u98 98)⟩,⟨(R (R Z544 u76 76) u107 107),Z1924,Z3875,(R Z7590 u28 28)⟩,⟨(R u12 Z771 12),Z2321,(R Z5021 u107 107),(R u12 Z771 12)⟩,⟨(R u71 Z1174 71),(R (R u57 Z2948 57) u58 58),(R Z5618 u107 107),(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u121 Z1276 121),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R Z5809 u107 107) u115 115) u124 124)⟩,⟨(R u71 Z327 71),Z1639,Z3635,(R Z7147 u98 98)⟩,⟨Z631,(R u71 Z2007 71),(R Z4366 u127 127),(R Z7751 u28 28)⟩,⟨(R u114 (R u82 Z897 82) 114),Z2429,(R Z5267 u127 127),(R u114 (R u82 Z897 82) 114)⟩⟩,⟨⟨(R u65 Z62 65),Z1390,Z3333,Z6726⟩,⟨(R u71 Z362 71),(R (R Z1706 u98 98) u113 113),Z3737,(R Z7253 u28 28)⟩,⟨Z683,Z2083,Z4624,Z683⟩,⟨Z1054,Z2486,(R (R Z5479 u107 107) u124 124),Z1054⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z1495 u125 125),Z3443,(R Z6844 u28 28)⟩,⟨(R u65 Z428 65),(R u100 (R Z1866 u98 98) 100),Z3854,(R Z7413 u28 28)⟩,⟨(R u7 Z725 7),Z2212,Z4930,(R u7 Z725 7)⟩,⟨(R u7 Z1132 7),(R u56 Z2830 56),(R (R Z5557 u107 107) u124 124),(R u7 Z1132 7)⟩⟩,⟨⟨Z290,Z1574,Z3570,(R (R Z6993 u28 28) u98 98)⟩,⟨(R u12 Z550 12),Z1935,Z3879,(R Z7594 u28 28)⟩,⟨Z787,(R (R Z2345 u110 110) u125 125),(R Z5040 u124 124),Z787⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R Z5630 u124 124),(R u56 (R u20 Z1189 20) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R u62 Z3191 62),(R Z5821 u124 124)⟩,⟨(R u71 Z331 71),Z1646,Z3651,Z7175⟩,⟨Z644,(R u71 Z2019 71),(R Z4402 u115 115),Z7831⟩,⟨(R u20 Z924 20),(R Z2451 u127 127),Z5285,(R u20 Z924 20)⟩⟩,⟨⟨(R u82 (R u65 Z67 65) 82),(R (R (R Z1443 u76 76) u90 90) u124 124),Z3372,(R Z6754 u28 28)⟩,⟨(R u71 Z366 71),Z1782,Z3758,(R Z7266 u98 98)⟩,⟨Z695,(R u121 (R u106 Z2119 106) 121),(R Z4648 u127 127),Z695⟩,⟨(R u117 Z1067 117),Z2499,(R Z5492 u124 124),(R u117 Z1067 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z1499 u125 125),Z3505,(R Z6858 u98 98)⟩,⟨(R u106 Z473 106),Z1899,Z3861,(R Z7449 u28 28)⟩,⟨(R u71 Z742 71),(R u12 Z2252 12),Z4959,(R u71 Z742 71)⟩,⟨(R u7 Z1149 7),(R u56 Z2894 56),(R Z5564 u124 124),(R u7 Z1149 7)⟩⟩,⟨⟨Z294,Z1582,Z3591,(R Z7043 u28 28)⟩,⟨(R u12 Z557 12),(R (R Z1972 u98 98) u110 110),Z3883,Z7631⟩,⟨Z799,(R u62 Z2358 62),Z5214,Z799⟩,⟨(R u56 (R u20 Z1200 20) 56),(R u57 Z3021 57),(R (R Z5652 u124 124) u127 127),(R u56 (R u20 Z1200 20) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1341,(R Z3232 u64 64),(R (R Z5837 u124 124) u127 127)⟩,⟨(R u7 Z335 7),Z1653,Z3689,Z7199⟩,⟨Z651,(R u56 Z2044 56),(R Z4462 u124 124),Z651⟩,⟨(R (R Z966 u84 84) u115 115),Z2459,(R (R Z5305 u115 115) u124 124),(R (R Z966 u84 84) u115 115)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1447,Z3382,Z6789⟩,⟨(R u71 Z370 71),(R u100 Z1849 100),Z3763,Z7287⟩,⟨(R Z704 u110 110),(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),(R (R Z4702 u115 115) u124 124),(R Z704 u110 110)⟩,⟨(R (R Z1098 u18 18) u30 30),(R u117 Z2761 117),Z5513,(R (R Z1098 u18 18) u30 30)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u126 Z1541 126),Z3530,Z6882⟩,⟨(R u12 Z500 12),(R u117 Z1909 117),Z3866,(R Z7568 u28 28)⟩,⟨(R u71 Z749 71),Z2310,(R Z4982 u107 107),(R u71 Z749 71)⟩,⟨(R u71 Z1167 71),(R u57 Z2938 57),(R (R Z5586 u124 124) u127 127),(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z318 71),Z1591,Z3611,Z7078⟩,⟨(R (R u12 Z569 12) u28 28),(R u7 Z1981 7),(R Z3967 u124 124),(R Z7694 u28 28)⟩,⟨(R Z809 u76 76),Z2401,Z5228,(R Z809 u76 76)⟩,⟨(R (R Z1231 u84 84) u120 120),(R u57 Z3031 57),(R (R Z5745 u115 115) u124 124),(R (R Z1231 u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 (R u26 Z1242 26) 57),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z5797 u107 107) u115 115)⟩,⟨(R u71 Z324 71),(R (R (R Z1629 u28 28) u30 30) u64 64),Z3617,(R Z7133 u28 28)⟩,⟨Z623,(R u7 Z1992 7),(R Z4334 u107 107),(R Z7738 u28 28)⟩,⟨(R u82 (R u65 Z843 65) 82),Z2412,(R Z5246 u127 127),(R u82 (R u65 Z843 65) 82)⟩⟩,⟨⟨(R u1 Z39 1),Z1379,Z3319,(R Z6559 u28 28)⟩,⟨(R u7 Z343 7),(R u1 Z1672 1),Z3719,(R (R Z7249 u28 28) u98 98)⟩,⟨Z665,(R u100 Z2069 100),(R (R Z4602 u107 107) u115 115),Z665⟩,⟨(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52),(R Z2477 u64 64),Z5456,(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52)⟩⟩,⟨⟨Z141,Z1479,Z3390,(R (R Z6840 u28 28) u98 98)⟩,⟨(R u65 Z422 65),(R u116 (R u100 Z1861 100) 116),Z3830,(R Z7359 u28 28)⟩,⟨(R u7 Z719 7),Z2198,Z4924,(R u7 Z719 7)⟩,⟨(R u82 Z1119 82),(R u62 (R u56 Z2787 56) 62),(R Z5541 u127 127),(R u82 Z1119 82)⟩⟩,⟨⟨Z270,Z1560,Z3566,Z6911⟩,⟨(R Z545 u107 107),Z1925,Z3876,(R Z7591 u28 28)⟩,⟨Z774,Z2336,(R (R Z5027 u107 107) u124 124),Z774⟩,⟨(R u71 Z1175 71),(R u121 Z2956 121),(R (R Z5623 u107 107) u124 124),(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z1277 121),(R u62 (R u57 Z3125 57) 62),(R (R (R Z5810 u107 107) u115 115) u127 127)⟩,⟨(R u71 Z328 71),Z1640,Z3641,Z7155⟩,⟨Z632,(R u71 Z2012 71),Z4380,(R Z7754 u28 28)⟩,⟨(R u114 (R u82 Z909 82) 114),(R (R Z2448 u107 107) u127 127),(R Z5277 u107 107),(R u114 (R u82 Z909 82) 114)⟩⟩,⟨⟨(R u65 Z63 65),Z1391,Z3335,(R Z6738 u28 28)⟩,⟨(R u71 Z363 71),(R (R Z1734 u36 36) u42 42),Z3739,(R Z7254 u28 28)⟩,⟨Z689,(R u57 Z2095 57),(R Z4630 u115 115),Z689⟩,⟨(R u117 Z1056 117),Z2487,Z5481,(R u117 Z1056 117)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z1496 u125 125),Z3446,(R Z6845 u28 28)⟩,⟨(R u65 Z431 65),Z1871,Z3858,Z7420⟩,⟨(R u71 Z733 71),Z2242,(R Z4935 u124 124),(R u71 Z733 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z2876 u115 115) u120 120) u127 127),(R (R Z5558 u107 107) u127 127),(R u7 Z1137 7)⟩⟩,⟨⟨Z291,Z1579,Z3572,(R Z6995 u28 28)⟩,⟨(R u12 Z551 12),Z1937,Z3880,(R Z7596 u28 28)⟩,⟨Z788,(R (R Z2346 u110 110) u125 125),(R (R Z5049 u115 115) u124 124),Z788⟩,⟨(R u20 Z1193 20),Z3018,(R Z5631 u127 127),(R u20 Z1193 20)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z5822 u127 127)⟩,⟨(R u71 Z332 71),Z1649,Z3661,Z7189⟩,⟨Z646,(R u71 Z2022 71),(R Z4418 u127 127),Z7847⟩,⟨(R u20 Z926 20),(R (R Z2452 u107 107) u127 127),(R Z5290 u124 124),(R u20 Z926 20)⟩⟩,⟨⟨(R u82 (R u65 Z69 65) 82),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),Z3373,Z6760⟩,⟨(R u71 Z367 71),(R Z1787 u36 36),Z3759,(R Z7267 u98 98)⟩,⟨(R Z701 u110 110),(R u121 Z2126 121),(R Z4654 u115 115),(R Z701 u110 110)⟩,⟨Z1070,(R Z2502 u110 110),(R (R Z5501 u115 115) u124 124),Z1070⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u126 Z1530 126),Z3510,Z6866⟩,⟨(R u106 Z484 106),(R u117 Z1900 117),Z3862,(R Z7450 u28 28)⟩,⟨(R u71 Z745 71),(R u12 Z2261 12),(R Z4964 u124 124),(R u71 Z745 71)⟩,⟨(R u71 Z1158 71),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z5565 u127 127),(R u71 Z1158 71)⟩⟩,⟨⟨Z295,Z1584,Z3596,Z7049⟩,⟨(R u12 Z559 12),(R (R (R Z1975 u98 98) u110 110) u118 118),Z3885,(R (R Z7689 u28 28) u98 98)⟩,⟨(R Z805 u76 76),(R u62 Z2362 62),(R Z5220 u124 124),(R Z805 u76 76)⟩,⟨Z1210,(R u57 Z3022 57),(R (R Z5723 u107 107) u124 124),Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1358,(R Z3233 u64 64),(R (R Z5845 u115 115) u124 124)⟩,⟨(R u7 Z336 7),Z1657,Z3690,(R Z7217 u28 28)⟩,⟨Z652,(R Z2052 u36 36),(R Z4466 u127 127),Z652⟩,⟨(R (R Z967 u84 84) u115 115),Z2463,(R (R Z5306 u115 115) u127 127),(R (R Z967 u84 84) u115 115)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1461,Z3384,Z6790⟩,⟨(R u1 Z398 1),(R u116 (R u100 Z1850 100) 116),Z3823,Z7291⟩,⟨(R u7 Z707 7),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R Z4704 u115 115) u124 124),(R u7 Z707 7)⟩,⟨(R (R Z1102 u18 18) u30 30),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z5519 u124 124),(R (R Z1102 u18 18) u30 30)⟩⟩,⟨⟨Z247,(R u126 Z1542 126),Z3531,(R Z6893 u98 98)⟩,⟨(R u12 Z503 12),(R u117 Z1911 117),Z3868,(R Z7578 u28 28)⟩,⟨(R u71 Z751 71),Z2316,Z4983,(R u71 Z751 71)⟩,⟨(R u71 Z1169 71),(R u57 Z2941 57),(R Z5599 u107 107),(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z319 71),(R Z1603 u127 127),Z3613,Z7079⟩,⟨Z599,(R u7 Z1984 7),(R Z4118 u127 127),Z7727⟩,⟨(R Z810 u76 76),Z2402,(R Z5233 u124 124),(R Z810 u76 76)⟩,⟨(R (R Z1233 u84 84) u120 120),(R u57 Z3032 57),(R (R Z5752 u124 124) u127 127),(R (R Z1233 u84 84) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13342 ok13342)
