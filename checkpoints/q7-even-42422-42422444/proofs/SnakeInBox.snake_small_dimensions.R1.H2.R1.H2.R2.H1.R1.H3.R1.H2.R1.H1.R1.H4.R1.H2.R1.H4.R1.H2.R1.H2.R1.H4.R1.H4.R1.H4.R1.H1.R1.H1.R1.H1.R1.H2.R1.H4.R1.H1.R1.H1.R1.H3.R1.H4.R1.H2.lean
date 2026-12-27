import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s34971 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 83571944439832) (lf 999883785980035094) (lf 155659)) (node (lf 58827831894059) (lf 9150449835259330035736) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714439) (lf 112157300195386) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 137999715434518) (lf 1728691) (lf 1728691))) (node (node (lf 106507) (lf 1008906381418037302) (lf 7969885249331675054128) (lf 106507)) (node (lf 3959857203) (lf 7379562415175108132908) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769417) (lf 1026926275271098432) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227907) (lf 1130512369530224682) (lf 3227907) (lf 3227907))) (node (node (lf 10256524826167014998022) (lf 1008916277022687304) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 21475369008) (lf 918839882200645684) (lf 21475369008) (lf 21475369008)) (node (lf 15101321435) (lf 1117004866230616140) (lf 15101321435) (lf 15101321435)) (node (lf 3408183) (lf 7231790284410349322248) (lf 3408183) (lf 3408183))) (node (node (lf 12953313433) (lf 125353654567012) (lf 12953313433) (lf 12953313433)) (node (lf 15503843527) (lf 8043645207327418089526) (lf 15503843527) (lf 15503843527)) (node (lf 6913040457) (lf 1103472077786349576) (lf 6913040457) (lf 6913040457)) (node (lf 3391851) (lf 7305793433487435923464) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1204363) (lf 1035922479140667403) (lf 7010510430214329516058) (lf 1204363)) (node (lf 11068262641749675245580) (lf 8412670144302153367576) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14295916739) (lf 1026943867054456890) (lf 14295916739) (lf 14295916739)) (node (lf 7986798647) (lf 1130500273828397082) (lf 7986798647) (lf 7986798647))) (node (node (lf 13758734477) (lf 112155286781963) (lf 13758734477) (lf 13758734477)) (node (lf 101717107957927) (lf 7822338316140471222316) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622493385) (lf 954873079279550536) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195149) (lf 134702926594110) (lf 3195149) (lf 3195149))) (node (node (lf 119307280490633) (lf 1026932874287022156) (lf 119307280490633) (lf 119307280490633)) (node (lf 5033730115) (lf 109959619084340) (lf 5033730115) (lf 5033730115)) (node (lf 1843421) (lf 1035944469642133588) (lf 1843421) (lf 1843421)) (node (lf 3506497) (lf 6272586614173472079880) (lf 3506497) (lf 3506497))) (node (node (lf 12013838499) (lf 136347495776267) (lf 12013838499) (lf 12013838499)) (node (lf 13490512009) (lf 9150503894947532996662) (lf 13490512009) (lf 13490512009)) (node (lf 109412288176133265261412394) (lf 1103492968507588616) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3506553) (lf 6272559594774731063308) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9463472261) (lf 112159246352436) (lf 7010555471708161441828) (lf 9463472261)) (node (lf 3288719403) (lf 9150611964845915668504) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726246480931749908) (lf 8265042170506912530496) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056315) (lf 101166076616740) (lf 2056315) (lf 2056315))) (node (node (lf 1695879) (lf 136348502523962) (lf 1695879) (lf 1695879)) (node (lf 136351858475160) (lf 9150566939844758159404) (lf 136351858475160) (lf 136351858475160)) (node (lf 104576584825608357357961242) (lf 1026930674659786824) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211543) (lf 1130534361105285182) (lf 3211543) (lf 3211543))) (node (node (lf 981871590588432522) (lf 116557561544788) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 97926090784102505085681668) (lf 1035947767908483124) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 1035947769519194202) (lf 1876069) (lf 1876069)) (node (lf 3375437) (lf 6494001586253917896712) (lf 3375437) (lf 3375437))) (node (node (lf 94569074278532) (lf 774702707247513624) (lf 94569074278532) (lf 94569074278532)) (node (lf 8043708269824413548682) (lf 1026920777712959542) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407076245678) (lf 1130496974353940492) (lf 131407076245678) (lf 131407076245678)) (node (lf 3539327) (lf 8191048000041778364428) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1122439) (lf 136347495333899) (lf 999900283486847014) (lf 1122439)) (node (lf 16040452267) (lf 1116987273641361452) (lf 16040452267) (lf 16040452267)) (node (lf 16577716441) (lf 8412670166292385923136) (lf 16577716441) (lf 16577716441)) (node (lf 2007229) (lf 101166210785318) (lf 2007229) (lf 2007229))) (node (node (lf 945853788618653843) (lf 1026926277217255488) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 69823216705591) (lf 1116987274044571692) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305051) (lf 981896876067078220) (lf 15101305051) (lf 15101305051)) (node (lf 3408169) (lf 1130534363252768862) (lf 3408169) (lf 3408169))) (node (node (lf 1302559) (lf 1117012562409111563) (lf 1302559) (lf 1302559)) (node (lf 8412670172896167502018) (lf 136347495776308) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 65428391780423) (lf 1117018059967381604) (lf 65428391780423) (lf 65428391780423)) (node (lf 3539291) (lf 7010555456314998652936) (lf 3539291) (lf 3539291))) (node (node (lf 8486322024707295297670) (lf 8486322012608304431128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 990904631520952460) (lf 1116998268757737530) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 679987) (lf 1130534357749841932) (lf 679987) (lf 679987)) (node (lf 918817896196046872) (lf 6493992585651732906004) (lf 918817896196046872) (lf 918817896196046872))))) (node (node (node (node (lf 548883) (lf 94561892663307) (lf 855775192826560534) (lf 548883)) (node (lf 90068884532267569981440010) (lf 8265042148516679974936) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15101190345) (lf 1008922871206674490) (lf 15101190345) (lf 15101190345)) (node (lf 958565) (lf 16443179030) (lf 958565) (lf 958565))) (node (node (lf 1155211) (lf 100064618692662) (lf 972881985465417790) (lf 1155211)) (node (lf 1387172460461703204) (lf 8486367059599694495788) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12691792317210304249880) (lf 1035933475868033088) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3350935) (lf 1130534359763107882) (lf 3350935) (lf 3350935))) (node (node (lf 10256632915856606773254) (lf 1035937872303685643) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 141300197744825) (lf 1026926274868150324) (lf 141300197744825) (lf 141300197744825)) (node (lf 1008928926708908190) (lf 981901274113589332) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391803) (lf 8191020976244990836744) (lf 3391803) (lf 3391803))) (node (node (lf 1843393) (lf 125353386295396) (lf 1843393) (lf 1843393)) (node (lf 4899528773) (lf 864791191127326774) (lf 4899528773) (lf 4899528773)) (node (lf 843849) (lf 1103475376321282056) (lf 843849) (lf 843849)) (node (lf 3285391) (lf 7453376393276635529224) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 1116987274916986924) (lf 891813891624452122) (lf 1597587)) (node (lf 97318390292645) (lf 8265123213309972791320) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728659) (lf 123153758814266) (lf 1728659) (lf 1728659)) (node (lf 2023655) (lf 1130512368456482842) (lf 2023655) (lf 2023655))) (node (node (lf 385041) (lf 116557561364538) (lf 385041) (lf 385041)) (node (lf 9076653869361651925158) (lf 918828889097732140) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930377) (lf 8486484168583169130568) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326221) (lf 134703731900490) (lf 3326221) (lf 3326221))) (node (node (lf 14564139161) (lf 1117004866834595916) (lf 14564139161) (lf 14564139161)) (node (lf 14161584323) (lf 112157300195380) (lf 14161584323) (lf 14161584323)) (node (lf 2105569) (lf 116556689129556) (lf 2105569) (lf 2105569)) (node (lf 3195205) (lf 7305604282303086018568) (lf 3195205) (lf 3195205))) (node (node (lf 15235080355) (lf 136348502573176) (lf 15235080355) (lf 15235080355)) (node (lf 14564270217) (lf 954863183674900534) (lf 14564270217) (lf 14564270217)) (node (lf 7315742797) (lf 1103503963624030216) (lf 7315742797) (lf 7315742797)) (node (lf 3375485) (lf 7231790286609372577804) (lf 3375485) (lf 3375485)))) (node (node (node (lf 10000375941) (lf 119852807651339) (lf 1071957877390688292) (lf 10000375941)) (node (lf 3154468903) (lf 1116976278525526040) (lf 3154468903) (lf 3154468903)) (node (lf 121510599237829) (lf 9150485886046581620800) (lf 121510599237829) (lf 121510599237829)) (node (lf 1007675) (lf 1103489671851704356) (lf 1007675) (lf 1007675))) (node (node (lf 927837191354269830) (lf 8456192011) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 34638576050203) (lf 1008900881645305900) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410684874907) (lf 1117002666804592712) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326231) (lf 1103500669115629636) (lf 3326231) (lf 3326231))) (node (node (lf 1810587) (lf 116557293273172) (lf 1810587) (lf 1810587)) (node (lf 117111747289283) (lf 1026943867054456884) (lf 117111747289283) (lf 117111747289283)) (node (lf 7315693605) (lf 8486529217773582450784) (lf 7315693605) (lf 7315693605)) (node (lf 3391829) (lf 7305658325498614562824) (lf 3391829) (lf 3391829))) (node (node (lf 125355869642884) (lf 918817891967991832) (lf 125355869642884) (lf 125355869642884)) (node (lf 981897982089117834) (lf 1035927978309894198) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2105521) (lf 1103486371706159116) (lf 2105521) (lf 2105521)) (node (lf 774702708119928856) (lf 6494001588452941152268) (lf 774702708119928856) (lf 774702708119928856)))) (node (node (node (lf 1677795333) (lf 9329164340) (lf 8191210143922015158310) (lf 1677795333)) (node (lf 8781505959783715651750) (lf 8412535047308448284716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122060287918278) (lf 954868682575216704) (lf 122060287918278) (lf 122060287918278)) (node (lf 69826438225983) (lf 1130507971215212582) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10182836929063844724740) (lf 105562445267008) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 96114251522628260181950494) (lf 1026920777309929524) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101305045) (lf 8486511192379956658252) (lf 15101305045) (lf 15101305045)) (node (lf 3391789) (lf 6124949611188743929864) (lf 3391789) (lf 3391789))) (node (node (lf 4228112407) (lf 119855223881739) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172895966150788) (lf 918834384642457654) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 127008828350631) (lf 1117019159881777254) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375457) (lf 855785093397463048) (lf 3375457) (lf 3375457))) (node (node (lf 3288653833) (lf 954846689523875864) (lf 3288653833) (lf 3288653833)) (node (lf 7449731147) (lf 981894675969933370) (lf 7449731147) (lf 7449731147)) (node (lf 2007267) (lf 1130493676355878932) (lf 2007267) (lf 2007267)) (node (lf 981868290710913048) (lf 828753600833699860) (lf 981868290710913048) (lf 981868290710913048))))) (node (node (node (node (lf 1138821) (lf 900814492802809900) (lf 118759604551702) (lf 1138821)) (node (lf 95668988559498) (lf 9150485864056349065240) (lf 95668988559498) (lf 95668988559498)) (node (lf 1843405) (lf 1117009263874179130) (lf 1843405) (lf 1843405)) (node (lf 2007269) (lf 138002265882646) (lf 2007269) (lf 2007269))) (node (node (lf 1155085) (lf 1116992772475125814) (lf 972888582535184458) (lf 1155085)) (node (lf 1499191) (lf 7822320301741961707564) (lf 1499191) (lf 1499191)) (node (lf 16711885013) (lf 8412634141893413404744) (lf 16711885013) (lf 16711885013)) (node (lf 3547567) (lf 1130511270421233712) (lf 3547567) (lf 3547567))) (node (node (lf 48929945346057) (lf 1117002667811340360) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559225) (lf 105561572507700) (lf 12953559225) (lf 12953559225)) (node (lf 193520556818524) (lf 8486511196778003169364) (lf 193520556818524) (lf 193520556818524)) (node (lf 3522875) (lf 855758700152012808) (lf 3522875) (lf 3522875))) (node (node (lf 2885984291) (lf 126453166194790) (lf 2885984291) (lf 2885984291)) (node (lf 4899528713) (lf 8043681236124437119030) (lf 4899528713) (lf 4899528713)) (node (lf 991305) (lf 134702523547656) (lf 991305) (lf 991305)) (node (lf 3359091) (lf 7969903241739952013320) (lf 3359091) (lf 3359091)))) (node (node (node (lf 872488965) (lf 9060171828) (lf 6494001601647080685604) (lf 872488965)) (node (lf 97318390243469) (lf 9150566928849641881624) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132995625029) (lf 126450951569466) (lf 51132995625029) (lf 51132995625029)) (node (lf 1693419988264583256) (lf 1130534358689366042) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 647179) (lf 123154631229498) (lf 647179) (lf 647179)) (node (lf 1107989974220161190) (lf 8265096202707324796972) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9150593986187708924056) (lf 8412724213885960978504) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3260687) (lf 138003608961118) (lf 3260687) (lf 3260687))) (node (node (lf 50031738740763) (lf 112159515197516) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235342531) (lf 1008922871206674484) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 9150593986731289870426) (lf 7181492323) (lf 7181492323)) (node (lf 3227975) (lf 6272631650169745866760) (lf 3227975) (lf 3227975))) (node (node (lf 1351717) (lf 774702702684110872) (lf 1351717) (lf 1351717)) (node (lf 50032947060803) (lf 8486484158687564480566) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315497005) (lf 1103463281961631756) (lf 7315497005) (lf 7315497005)) (node (lf 3473789) (lf 8191020978444014092300) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13221666949) (lf 125351036878859) (lf 8191120071929467584550) (lf 13221666949)) (node (lf 7449468967) (lf 94561892728876) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834406084) (lf 8265060184905422045248) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1711434936395595868) (lf 1130514568150859812) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1204243) (lf 918839886160166976) (lf 1204243) (lf 1204243)) (node (lf 11585104749883086422042) (lf 1026915280154820652) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9224362949183415074970) (lf 8265096220299510841420) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162395) (lf 1130525565549002822) (lf 3162395) (lf 3162395))) (node (node (lf 1220749) (lf 1026940571136852058) (lf 1220749) (lf 1220749)) (node (lf 125907840344261) (lf 123153758814260) (lf 125907840344261) (lf 125907840344261)) (node (lf 134155788370116) (lf 1035951066711900256) (lf 134155788370116) (lf 134155788370116)) (node (lf 3539285) (lf 8781397851398063046664) (lf 3539285) (lf 3539285))) (node (node (lf 6912663591) (lf 1026904284635496472) (lf 6912663591) (lf 6912663591)) (node (lf 12249124504285601153092) (lf 900825483422728250) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 974947) (lf 1130512367516958732) (lf 974947) (lf 974947)) (node (lf 819738704393715736) (lf 972878683977744396) (lf 819738704393715736) (lf 819738704393715736)))) (node (node (node (lf 4899151881) (lf 100064886734902) (lf 8781559997477323096102) (lf 4899151881)) (node (lf 11215908654132681342992) (lf 900814488306401324) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 135254830104774) (lf 9150566950839874437184) (lf 135254830104774) (lf 135254830104774)) (node (lf 14093884496544365527102) (lf 1130514568285077542) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14295408787) (lf 105562176995392) (lf 14295408787) (lf 14295408787)) (node (lf 105565935550638) (lf 109955995090996) (lf 105565935550638) (lf 105565935550638)) (node (lf 1810645) (lf 8486529206778466173004) (lf 1810645) (lf 1810645)) (node (lf 3309873) (lf 7305541231908302716936) (lf 3309873) (lf 3309873))) (node (node (lf 1564831) (lf 1035951066443415563) (lf 1564831) (lf 1564831)) (node (lf 98531217785703672605851654) (lf 1026920777309962294) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 138001460928574) (lf 135805189808295) (lf 135805189808295)) (node (lf 3514795) (lf 972878683709308936) (lf 3514795) (lf 3514795))) (node (node (lf 401445) (lf 1035911484024504344) (lf 401445) (lf 401445)) (node (lf 1695947) (lf 109958276907066) (lf 1695947) (lf 1695947)) (node (lf 2023651) (lf 1130500273425743892) (lf 2023651) (lf 2023651)) (node (lf 1008889885857349643) (lf 8191102047635353419796) (lf 1008889885857349643) (lf 1008889885857349643))))) (node (node (node (node (lf 1138823) (lf 981879286095626284) (lf 6272631660065350516762) (lf 1138823)) (node (lf 24741897609229) (lf 8486421091800106762264) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 1035947767908483130) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 1103472078994309146) (lf 8121147495) (lf 8121147495))) (node (node (lf 9887797121270329483274) (lf 105562444922938) (lf 8781560015069509140550) (lf 9887797121270329483274)) (node (lf 65425170161703) (lf 8486403088396713525292) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101272217) (lf 8043735289215570313288) (lf 15101272217) (lf 15101272217)) (node (lf 3227913) (lf 1103500667773452336) (lf 3227913) (lf 3227913))) (node (node (lf 10268876937) (lf 954875280517398604) (lf 10268876937) (lf 10268876937)) (node (lf 17248559281) (lf 1026930672914726964) (lf 17248559281) (lf 17248559281)) (node (lf 1843423) (lf 8486529211176512684116) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 972852292208476168) (lf 3350935) (lf 3350935))) (node (node (lf 3422904355) (lf 126452897923174) (lf 3422904355) (lf 3422904355)) (node (lf 5973286921) (lf 9150485880549023481910) (lf 5973286921) (lf 5973286921)) (node (lf 61030076801067) (lf 1103489669972656136) (lf 61030076801067) (lf 61030076801067)) (node (lf 3375481) (lf 666609712141336588) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630618117) (lf 105562444922932) (lf 6494019616045590200356) (lf 4630618117)) (node (lf 846773498580123788) (lf 1008889886529028120) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 48933972254741) (lf 8456585274) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153058410315284664) (lf 1130496975964553252) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1433739) (lf 126450682773515) (lf 1433739) (lf 1433739)) (node (lf 136902151184537) (lf 954857687458938924) (lf 136902151184537) (lf 136902151184537)) (node (lf 52232909905947) (lf 1008916276150272072) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195157) (lf 1130512370872401982) (lf 3195157) (lf 3195157))) (node (node (lf 85232590957989897410068490) (lf 1008922873824018516) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734412161093) (lf 1117009263874179124) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789603) (lf 9150612001129799385178) (lf 15369789603) (lf 15369789603)) (node (lf 3195211) (lf 7305649318299359805448) (lf 3195211) (lf 3195211))) (node (node (lf 6778429477) (lf 8412490000317058220056) (lf 6778429477) (lf 6778429477)) (node (lf 99739700883462732043010058) (lf 8412724203990356328502) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503584176538449985582) (lf 1103472078054785036) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3383707) (lf 6125012663782550487052) (lf 3383707) (lf 3383707)))) (node (node (node (lf 73735) (lf 126453166161972) (lf 882806693175001126) (lf 73735)) (node (lf 12819243183) (lf 954857684640104492) (lf 12819243183) (lf 12819243183)) (node (lf 9003002018649834291348) (lf 9150503900445091135552) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2105589) (lf 1130534359360454692) (lf 2105589) (lf 2105589))) (node (node (lf 10403094675) (lf 981890277923356683) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 9150620983040286703660) (lf 1564735) (lf 1564735)) (node (lf 6241869901) (lf 9150539935839179931724) (lf 6241869901) (lf 6241869901)) (node (lf 3293467) (lf 1130525565817438282) (lf 3293467) (lf 3293467))) (node (node (lf 1810573) (lf 119853881704459) (lf 1810573) (lf 1810573)) (node (lf 125908377247941) (lf 125352782102580) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 123153758896224) (lf 1892455) (lf 1892455)) (node (lf 3391835) (lf 7305676339897124077576) (lf 3391835) (lf 3391835))) (node (node (lf 819750800901554310) (lf 83571339853848) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13758980237) (lf 1008911876090232890) (lf 13758980237) (lf 13758980237)) (node (lf 1007699) (lf 1103500665357533196) (lf 1007699) (lf 1007699)) (node (lf 864774700399067160) (lf 738671705165316116) (lf 864774700399067160) (lf 864774700399067160)))) (node (node (node (lf 109960357789828) (lf 954863185621057590) (lf 972878685991010346) (lf 109960357789828)) (node (lf 12953460909) (lf 1008900880973905964) (lf 12953460909) (lf 12953460909)) (node (lf 53332287332377) (lf 1008911876761583680) (lf 53332287332377) (lf 53332287332377)) (node (lf 2105569) (lf 1130534359494672422) (lf 2105569) (lf 2105569))) (node (node (lf 954846693886673028) (lf 954873081494143048) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015575691422) (lf 7114014772) (lf 105015575691422) (lf 105015575691422)) (node (lf 69825498701855) (lf 9150621000632472748108) (lf 69825498701855) (lf 69825498701855)) (node (lf 3473717) (lf 6124985639985762959368) (lf 3473717) (lf 3473717))) (node (node (lf 14966841503) (lf 1117015862219309152) (lf 14966841503) (lf 14966841503)) (node (lf 13893181639) (lf 100064014319670) (lf 13893181639) (lf 13893181639)) (node (lf 1108012517094375590) (lf 1130484879457419272) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457381) (lf 7453340364479616499720) (lf 3457381) (lf 3457381))) (node (node (lf 1400875) (lf 7379562404179991855128) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 981896874993221690) (lf 13893198023) (lf 13893198023)) (node (lf 2056403) (lf 1130514567077117972) (lf 2056403) (lf 2056403)) (node (lf 1035911486239457304) (lf 972878684514615316) (lf 1035911486239457304) (lf 1035911486239457304)))))) (node (node (node (node (node (lf 286731) (lf 94567328546860) (lf 765702099425329174) (lf 286731)) (node (lf 90067113590792198824411146) (lf 7527172385566955733016) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040845519) (lf 1117004865827602490) (lf 16040845519) (lf 16040845519)) (node (lf 9224480056518695862450) (lf 137999849668630) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 221195) (lf 1026920779659116598) (lf 882809992917844030) (lf 221195)) (node (lf 3959873587) (lf 7822284272944942678060) (lf 3959873587) (lf 3959873587)) (node (lf 53332287234073) (lf 9150611986836148224064) (lf 53332287234073) (lf 53332287234073)) (node (lf 3252619) (lf 1130514568553513002) (lf 3252619) (lf 3252619))) (node (node (lf 10256632915856673923090) (lf 1026930675263766600) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 12953575613) (lf 954868679756480564) (lf 12953575613) (lf 12953575613)) (node (lf 15101321375) (lf 8265123246295321624660) (lf 15101321375) (lf 15101321375)) (node (lf 3424567) (lf 7305577260705321746440) (lf 3424567) (lf 3424567))) (node (node (lf 15100797081) (lf 1117018060974129252) (lf 15100797081) (lf 15100797081)) (node (lf 8486430125394151096454) (lf 8265006136212335362102) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 843877) (lf 1130493675550572552) (lf 843877) (lf 843877)) (node (lf 3441003) (lf 7453367386077380771848) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1335435) (lf 1035922481624170540) (lf 7305658335394219212826) (lf 1335435)) (node (lf 11068532859376786292772) (lf 8486457120597125791768) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14295916691) (lf 1035951066443415610) (lf 14295916691) (lf 14295916691)) (node (lf 16712130791) (lf 138001058578458) (lf 16712130791) (lf 16712130791))) (node (node (lf 918828891447050372) (lf 112159514787898) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015777091751) (lf 8265060173910305767468) (lf 105015777091751) (lf 105015777091751)) (node (lf 136904298930389) (lf 9150539933640156676168) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244301) (lf 138001461477438) (lf 3244301) (lf 3244301))) (node (node (lf 119309428007061) (lf 1035940073541779532) (lf 119309428007061) (lf 119309428007061)) (node (lf 5033746499) (lf 954875276826345524) (lf 5033746499) (lf 5033746499)) (node (lf 17248821465) (lf 9150621005030519259220) (lf 17248821465) (lf 17248821465)) (node (lf 3522881) (lf 6493947543058389352456) (lf 3522881) (lf 3522881))) (node (node (lf 15235063971) (lf 136348770959466) (lf 15235063971) (lf 15235063971)) (node (lf 14564270277) (lf 918834387998048310) (lf 14564270277) (lf 14564270277)) (node (lf 109412288167125515646877738) (lf 1130514566271811592) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539321) (lf 6493920523659648335884) (lf 3539321) (lf 3539321)))) (node (node (node (lf 10000343173) (lf 112159514787892) (lf 7305703376888051138596) (lf 10000343173)) (node (lf 3288719399) (lf 1026904286380720152) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726248130400518164) (lf 8412616123096857378880) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1040507) (lf 138001058660388) (lf 1040507) (lf 1040507))) (node (node (lf 1433759) (lf 136347495383051) (lf 1433759) (lf 1433759)) (node (lf 1116998273120780440) (lf 981879285223211052) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 104576584825608357357895706) (lf 1035937872572366920) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227927) (lf 1103490773510832196) (lf 3227927) (lf 3227927))) (node (node (lf 1269909) (lf 1117009264881107028) (lf 1269909) (lf 1269909)) (node (lf 97926681115941660810297348) (lf 119853881704500) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 59930162520133) (lf 1117012562409242714) (lf 59930162520133) (lf 59930162520133)) (node (lf 3457357) (lf 828753600028393480) (lf 3457357) (lf 3457357))) (node (node (lf 125355869642914) (lf 819738698689445912) (lf 125355869642914) (lf 125355869642914)) (node (lf 927853687049044106) (lf 9150611981338590085174) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2105583) (lf 1130500272888872972) (lf 2105583) (lf 2105583)) (node (lf 136348770959367) (lf 8781343810401557757964) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 1368199) (lf 136348770959412) (lf 1071957877524906022) (lf 1368199)) (node (lf 12819226791) (lf 94566456131628) (lf 12819226791) (lf 12819226791)) (node (lf 16577667271) (lf 8486457142587358347328) (lf 16577667271) (lf 16577667271)) (node (lf 1810621) (lf 134702523793446) (lf 1810621) (lf 1810621))) (node (node (lf 1220629) (lf 1026926277485690944) (lf 1220629) (lf 1220629)) (node (lf 69823216705583) (lf 900819985864507444) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832853205) (lf 9150566957436944203852) (lf 14832853205) (lf 14832853205)) (node (lf 3195179) (lf 5460866824533992112136) (lf 3195179) (lf 3195179))) (node (node (lf 2080595991) (lf 1117012563684425818) (lf 2080595991) (lf 2080595991)) (node (lf 7822338331541218279556) (lf 8456585268) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029808136231) (lf 125352782151780) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244383) (lf 7231916385199915925512) (lf 3244383) (lf 3244383))) (node (node (lf 3288653861) (lf 819738702179123224) (lf 3288653861) (lf 3288653861)) (node (lf 1695823) (lf 105561572507706) (lf 1695823) (lf 1695823)) (node (lf 111830139851395718072385586) (lf 137998641578004) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 954846692946640920) (lf 7010501419716539875348) (lf 954846692946640920) (lf 954846692946640920))))) (node (node (node (node (lf 548899) (lf 94567328596012) (lf 999890383049900054) (lf 548899)) (node (lf 783720904639398026) (lf 8412616101106624823320) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695945) (lf 1026937269984591930) (lf 1695945) (lf 1695945)) (node (lf 958549) (lf 16845832214) (lf 958549) (lf 958549))) (node (node (lf 1269899) (lf 100062672109579) (lf 1071961177267748926) (lf 1269899)) (node (lf 1387172460461703188) (lf 864785693569187884) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12691900403601361141784) (lf 1116998268758081600) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3416479) (lf 134702523875376) (lf 3416479) (lf 3416479))) (node (node (lf 1253401) (lf 1035937874786959432) (lf 1253401) (lf 1253401)) (node (lf 12953575601) (lf 1035933474257109044) (lf 12953575601) (lf 12953575601)) (node (lf 1843297) (lf 9150566961834990714964) (lf 1843297) (lf 1843297)) (node (lf 3440955) (lf 693629111150755848) (lf 3440955) (lf 3440955))) (node (node (lf 123158188507288) (lf 125353654730852) (lf 123158188507288) (lf 123158188507288)) (node (lf 40136939708425) (lf 9150449851752004452406) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121000009) (lf 1130496974085505032) (lf 8121000009) (lf 8121000009)) (node (lf 3309935) (lf 7969885227341442498568) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1597603) (lf 94566456066059) (lf 972878684917268506) (lf 1597603)) (node (lf 97318390292621) (lf 8412697165899917639704) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569923) (lf 1035953265466703930) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 1130514567479771162) (lf 16577781943) (lf 16577781943))) (node (node (lf 647185) (lf 119855827861562) (lf 647185) (lf 647185)) (node (lf 1107989974287311026) (lf 9150503889449974857772) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 123709622395033) (lf 981894677043822664) (lf 123709622395033) (lf 123709622395033)) (node (lf 3162383) (lf 138002266783818) (lf 3162383) (lf 3162383))) (node (node (lf 119309428007049) (lf 1117004865827602443) (lf 119309428007049) (lf 119309428007049)) (node (lf 15235326147) (lf 1117004865827602484) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 1117009264277127252) (lf 1859683) (lf 1859683)) (node (lf 3342661) (lf 7453178234893030866952) (lf 3342661) (lf 3342661))) (node (node (lf 12013887651) (lf 136347898544139) (lf 12013887651) (lf 12013887651)) (node (lf 972888033719779464) (lf 9150539923744552026166) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7315742765) (lf 1130525561388253192) (lf 7315742765) (lf 7315742765)) (node (lf 3391869) (lf 7305577262904345001996) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11074117765) (lf 119856096297012) (lf 828755801064947750) (lf 11074117765)) (node (lf 4228243499) (lf 83571340296216) (lf 4228243499) (lf 4228243499)) (node (lf 121510599237781) (lf 900825487046672448) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056411) (lf 1103490771363348516) (lf 2056411) (lf 2056411))) (node (node (lf 1140957193) (lf 9329164346) (lf 1140957193) (lf 1140957193)) (node (lf 11585104751532957909034) (lf 9150593961442522431532) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9224371956933029675210) (lf 109959619362888) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408153) (lf 1130525565414785092) (lf 3408153) (lf 3408153))) (node (node (lf 10403094669) (lf 116556688949259) (lf 10403094669) (lf 10403094669)) (node (lf 125907840311491) (lf 1035951066443415604) (lf 125907840311491) (lf 125907840311491)) (node (lf 6778560549) (lf 1026943867457142880) (lf 6778560549) (lf 6778560549)) (node (lf 3424597) (lf 7453232278088559411208) (lf 3424597) (lf 3424597))) (node (node (lf 1368103) (lf 954846689523826712) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 1116992771199942710) (lf 1679437) (lf 1679437)) (node (lf 17181819056) (lf 1130507969470382092) (lf 17181819056) (lf 17181819056)) (node (lf 83571943833624) (lf 828753600296828940) (lf 83571943833624) (lf 83571943833624)))) (node (node (node (lf 1677860873) (lf 100059450884103) (lf 7305793449980110340134) (lf 1677860873)) (node (lf 1450033) (lf 8486322023603420708908) (lf 1450033) (lf 1450033)) (node (lf 135254830153938) (lf 8265123235300205346880) (lf 135254830153938) (lf 135254830153938)) (node (lf 14093884496544902529118) (lf 1103489671985922086) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10182981044251920580612) (lf 1116998269764829248) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106115691372719) (lf 100062672109620) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305037) (lf 1008918473831350348) (lf 15101305037) (lf 15101305037)) (node (lf 3440941) (lf 6493884492663606050824) (lf 3440941) (lf 3440941))) (node (node (lf 6375596055) (lf 119856096591962) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172896167501956) (lf 954863182198292534) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 135805726941383) (lf 136347898544234) (lf 135805726941383) (lf 135805726941383)) (node (lf 3408225) (lf 882806691161735176) (lf 3408225) (lf 3408225))) (node (node (lf 401447) (lf 981868287690752024) (lf 401447) (lf 401447)) (node (lf 6375989319) (lf 1008916274136809530) (lf 6375989319) (lf 6375989319)) (node (lf 2007251) (lf 1130494775867523092) (lf 2007251) (lf 2007251)) (node (lf 981868287690473483) (lf 7010510426915794632724) (lf 981868287690473483) (lf 981868287690473483))))) (node (node (node (node (lf 1204357) (lf 954857688062918700) (lf 891817184522125334) (lf 1204357)) (node (lf 1417261) (lf 900803496814116888) (lf 1417261) (lf 1417261)) (node (lf 1843401) (lf 116556688949306) (lf 1843401) (lf 1843401)) (node (lf 2007253) (lf 134704670638102) (lf 2007253) (lf 2007253))) (node (node (lf 9887652990688889487364) (lf 100064618856502) (lf 999917876880851032) (lf 9887652990688889487364)) (node (lf 34638307680295) (lf 8043681230626878980140) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368537) (lf 918844282260521032) (lf 14564368537) (lf 14564368537)) (node (lf 3383707) (lf 1103490772168654896) (lf 3383707) (lf 3383707))) (node (node (lf 48929945329673) (lf 1117002668079775816) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953526449) (lf 954873077803057204) (lf 12953526449) (lf 12953526449)) (node (lf 193520556818520) (lf 1008922871877861460) (lf 193520556818520) (lf 193520556818520)) (node (lf 3211583) (lf 882780298318888968) (lf 3211583) (lf 3211583))) (node (node (lf 3422855203) (lf 1117019160485757030) (lf 3422855203) (lf 3422855203)) (node (lf 5973286981) (lf 8265042165009354391606) (lf 5973286981) (lf 5973286981)) (node (lf 61030211084363) (lf 138001058430984) (lf 61030211084363) (lf 61030211084363)) (node (lf 3391859) (lf 8191264170624869285896) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1409359877) (lf 3892740107) (lf 828753601907441700) (lf 1409359877)) (node (lf 103915460010125) (lf 981868290106933272) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132995624981) (lf 1117019159478976570) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775325369) (lf 1103473179177041956) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 647199) (lf 125351036928011) (lf 647199) (lf 647199)) (node (lf 106115288719513) (lf 8412670155297269645356) (lf 106115288719513) (lf 106115288719513)) (node (lf 1794139) (lf 8486511190180933402696) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 134706147819630) (lf 3293455) (lf 3293455))) (node (node (lf 10404224882845061103626) (lf 981901276059746388) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 15235375299) (lf 1026937269984591924) (lf 15235375299) (lf 15235375299)) (node (lf 6913024067) (lf 1008926171754922074) (lf 6913024067) (lf 6913024067)) (node (lf 3260743) (lf 6493992579054663139336) (lf 3260743) (lf 3260743))) (node (node (lf 29140078338083) (lf 7379472332187444281368) (lf 29140078338083) (lf 29140078338083)) (node (lf 58829979623499) (lf 981884781439172662) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 1130484879725854732) (lf 1957999) (lf 1957999)) (node (lf 3506557) (lf 8781316788803793485836) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13221798021) (lf 125353654517812) (lf 828759099599880230) (lf 13221798021)) (node (lf 7449600047) (lf 864785690750517292) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834406036) (lf 8412634137495366893632) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2105595) (lf 1103500666968145956) (lf 2105595) (lf 2105595))) (node (node (lf 1543675923) (lf 918839886428602432) (lf 1543675923) (lf 1543675923)) (node (lf 12953559213) (lf 9150611975841031946284) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 8412670172889455689804) (lf 1810525) (lf 1810525)) (node (lf 3195163) (lf 1103512763877933126) (lf 3195163) (lf 3195163))) (node (node (lf 1548437) (lf 1035947770123173978) (lf 1548437) (lf 1548437)) (node (lf 125908377215173) (lf 1035953265466703924) (lf 125908377215173) (lf 125908377215173)) (node (lf 134155788370084) (lf 9150621011627589025888) (lf 134155788370084) (lf 134155788370084)) (node (lf 3277145) (lf 828755799051681800) (lf 3277145) (lf 3277145))) (node (node (lf 88859811120685952352403462) (lf 1035911484024455192) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12249124504285601103884) (lf 918839882200645690) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 974931) (lf 909804098395127820) (lf 974931) (lf 974931)) (node (lf 83571943882776) (lf 7453340366678639755276) (lf 83571943882776) (lf 83571943882776)))) (node (node (node (lf 79791760533807327459983364) (lf 864791193073483830) (lf 7453277332776530870314) (lf 79791760533807327459983364)) (node (lf 106114751783085) (lf 918828887084318764) (lf 106114751783085) (lf 106114751783085)) (node (lf 1777753) (lf 981890280339488832) (lf 1777753) (lf 1777753)) (node (lf 2105593) (lf 1130522264866586662) (lf 2105593) (lf 2105593))) (node (node (lf 14295441557) (lf 105561572507659) (lf 14295441557) (lf 14295441557)) (node (lf 105565935550622) (lf 116553870164020) (lf 105565935550622) (lf 105565935550622)) (node (lf 1810637) (lf 1026932872340865100) (lf 1810637) (lf 1810637)) (node (lf 3375413) (lf 7969624018563054534664) (lf 3375413) (lf 3375413))) (node (node (lf 1826975) (lf 123154631311456) (lf 1826975) (lf 1826975)) (node (lf 12027736542807803314182) (lf 1035927976698921014) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1108016365720846534) (lf 138002266234954) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3539297) (lf 999900281473581064) (lf 3539297) (lf 3539297))) (node (node (lf 303113) (lf 83569997725720) (lf 303113) (lf 303113)) (node (lf 1695943) (lf 1117002666804314170) (lf 1695943) (lf 1695943)) (node (lf 2023635) (lf 134702523645972) (lf 2023635) (lf 2023635)) (node (lf 1008889888743620632) (lf 855785094202769428) (lf 1008889888743620632) (lf 1008889888743620632))))) (node (node (node (node (lf 1204359) (lf 1008900883859898412) (lf 6493992588950267789338) (lf 1204359)) (node (lf 59926403964965) (lf 9150503878454858579992) (lf 59926403964965) (lf 59926403964965)) (node (lf 5704933443) (lf 119853881704506) (lf 5704933443) (lf 5704933443)) (node (lf 8121147447) (lf 1130493676758532122) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887797121270128132100) (lf 109960223064122) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 65425170161687) (lf 900814490588217388) (lf 65425170161687) (lf 65425170161687)) (node (lf 16711885001) (lf 8265096218100487585864) (lf 16711885001) (lf 16711885001)) (node (lf 3260681) (lf 1130522265537675312) (lf 3260681) (lf 3260681))) (node (node (lf 12416393365) (lf 981896874993221643) (lf 12416393365) (lf 12416393365)) (node (lf 9445602264933595545776) (lf 1035937872303685684) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17248821471) (lf 1026937270387376212) (lf 17248821471) (lf 17248821471)) (node (lf 3375425) (lf 999873890375352328) (lf 3375425) (lf 3375425))) (node (node (lf 6644129827) (lf 126452293746699) (lf 6644129827) (lf 6644129827)) (node (lf 13490512069) (lf 900819989488533558) (lf 13490512069) (lf 13490512069)) (node (lf 61030076604459) (lf 1130511267736879112) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408249) (lf 5682263784414951669772) (lf 3408249) (lf 3408249)))) (node (node (node (lf 2483200005) (lf 109960223064116) (lf 828755800930730020) (lf 2483200005)) (node (lf 846771849111306380) (lf 9150593950447406153752) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102762974726248130400632900) (lf 136347898544186) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445854497302812229816) (lf 1103478676735262756) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1695883) (lf 126453166161978) (lf 1695883) (lf 1695883)) (node (lf 105565532897432) (lf 8265123224305089069100) (lf 105565532897432) (lf 105565532897432)) (node (lf 52232909840411) (lf 8486529204579442917448) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 1130514569895690302) (lf 3227925) (lf 3227925))) (node (node (lf 10671579283) (lf 1008922874092453972) (lf 10671579283) (lf 10671579283)) (node (lf 55530505183301) (lf 116556688949300) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007363) (lf 1026940570264436826) (lf 15504007363) (lf 15504007363)) (node (lf 3244363) (lf 7969732104954111623176) (lf 3244363) (lf 3244363))) (node (node (lf 55528894341157) (lf 8486276976612030644248) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291179273090748661770) (lf 8486511180285328752694) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503584176538181550126) (lf 1130493675819008012) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3408255) (lf 6272586616372495335436) (lf 3408255) (lf 3408255)))) (node (node (node (lf 188423) (lf 9060565044) (lf 891813892429758502) (lf 188423)) (node (lf 16040468655) (lf 981879282806980652) (lf 16040468655) (lf 16040468655)) (node (lf 14967054547) (lf 918839885556187200) (lf 14967054547) (lf 14967054547)) (node (lf 2105565) (lf 1130496976098770982) (lf 2105565) (lf 2105565))) (node (node (lf 12013707411) (lf 981890281211904064) (lf 12013707411) (lf 12013707411)) (node (lf 35738356244535) (lf 1035922480751755308) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321749) (lf 954875279644983372) (lf 6510321749) (lf 6510321749)) (node (lf 3227943) (lf 1130534361910591562) (lf 3227943) (lf 3227943))) (node (node (lf 12684796045) (lf 119856096428122) (lf 12684796045) (lf 12684796045)) (node (lf 117111747289221) (lf 126450951569460) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927751) (lf 1117015861346893920) (lf 7449927751) (lf 7449927751)) (node (lf 3440987) (lf 7453250292487068925960) (lf 3440987) (lf 3440987))) (node (node (lf 1035923583015338118) (lf 819738698957897752) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 1026926274868150330) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007667) (lf 1103503963892465676) (lf 1007667) (lf 1007667)) (node (lf 900803497418096664) (lf 101165002047508) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 900803497552822404) (lf 954863185889493046) (lf 7453340383171314171946) (lf 900803497552822404)) (node (lf 105564995961004) (lf 94565114003500) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526426865737) (lf 9150593972437638709312) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105537) (lf 1130500274902138922) (lf 2105537) (lf 2105537))) (node (node (lf 30238247673875) (lf 981894678989979720) (lf 30238247673875) (lf 30238247673875)) (node (lf 1581121) (lf 136347495383092) (lf 1581121) (lf 1581121)) (node (lf 69825364451407) (lf 1035940072937799756) (lf 69825364451407) (lf 69825364451407)) (node (lf 3506485) (lf 6493920521460625080328) (lf 3506485) (lf 3506485))) (node (node (lf 1302681) (lf 123154363039840) (lf 1302681) (lf 1302681)) (node (lf 127007486189767) (lf 7379562420672666271798) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108016365720617126) (lf 134699301388296) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506533) (lf 7969849198544423469064) (lf 3506533) (lf 3506533))) (node (node (lf 58827026571307) (lf 8265006119719660945432) (lf 58827026571307) (lf 58827026571307)) (node (lf 14966972619) (lf 1008918473160097850) (lf 14966972619) (lf 14966972619)) (node (lf 2056371) (lf 1130525562193559572) (lf 2056371) (lf 2056371)) (node (lf 1035911484024225803) (lf 7305766418486741418004) (lf 1035911484024225803) (lf 1035911484024225803)))))) (node (node (node (node (node (lf 548875) (lf 819749699509993516) (lf 792723697592205334) (lf 548875)) (node (lf 90068884478223274941366282) (lf 7822320290746845429784) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101190349) (lf 112158642372666) (lf 15101190349) (lf 15101190349)) (node (lf 2007157) (lf 138000118136854) (lf 2007157) (lf 2007157))) (node (node (lf 352267) (lf 1035927978913873974) (lf 891817192172601406) (lf 352267)) (node (lf 12282388643) (lf 8265006130714777223212) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769369) (lf 1026926276613275712) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260675) (lf 1130522265135022122) (lf 3260675) (lf 3260675))) (node (node (lf 10256632912558071889926) (lf 1026930675532202056) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 106115691389105) (lf 981890277923356724) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967070927) (lf 8412697198885266473044) (lf 14967070927) (lf 14967070927)) (node (lf 3522871) (lf 7453151213295266594824) (lf 3522871) (lf 3522871))) (node (node (lf 1581209) (lf 1117018059967332363) (lf 1581209) (lf 1581209)) (node (lf 1646665) (lf 8412580088802280210486) (lf 1646665) (lf 1646665)) (node (lf 8121016393) (lf 1103473177297993736) (lf 8121016393) (lf 8121016393)) (node (lf 3457387) (lf 7969876220142187741192) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597579) (lf 94567328989228) (lf 7453232287984164061210) (lf 1597579)) (node (lf 11068532857727317475340) (lf 954846691000483864) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1794259) (lf 123152416636986) (lf 1794259) (lf 1794259)) (node (lf 2040055) (lf 1130507970409906202) (lf 2040055) (lf 2040055))) (node (node (lf 139275) (lf 116557292929082) (lf 139275) (lf 139275)) (node (lf 135802102669479) (lf 8412634126500250615852) (lf 135802102669479) (lf 135802102669479)) (node (lf 136903762026697) (lf 954873080621727816) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260685) (lf 134703329247300) (lf 3260685) (lf 3260685))) (node (node (lf 12416393353) (lf 1035940073810214988) (lf 12416393353) (lf 12416393353)) (node (lf 13356277955) (lf 981896874993221684) (lf 13356277955) (lf 13356277955)) (node (lf 1843417) (lf 1035944470984310868) (lf 1843417) (lf 1843417)) (node (lf 3547567) (lf 828747002958528520) (lf 3547567) (lf 3547567))) (node (node (lf 11476983971) (lf 9060728938) (lf 11476983971) (lf 11476983971)) (node (lf 13490495625) (lf 8265096208204882935862) (lf 13490495625) (lf 13490495625)) (node (lf 109412288176132714901618730) (lf 1103500665089097736) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3187075) (lf 828743704692031500) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 116557292929076) (lf 7453277329477995986980) (lf 11074084997)) (node (lf 4228259887) (lf 1035911484293300248) (lf 4228259887) (lf 4228259887)) (node (lf 121510330785989) (lf 8486403099391829803072) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007723) (lf 1103486373316771876) (lf 1007723) (lf 1007723))) (node (node (lf 1695903) (lf 136348770959418) (lf 1695903) (lf 1695903)) (node (lf 136352328261784) (lf 8412724198492798189612) (lf 136352328261784) (lf 136352328261784)) (node (lf 104576584816600607743361050) (lf 9150620998433449492552) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3277079) (lf 1130512371275055172) (lf 3277079) (lf 3277079))) (node (node (lf 1269901) (lf 1117009263874179083) (lf 1269901) (lf 1269901)) (node (lf 117111478853827) (lf 1117012562409111604) (lf 117111478853827) (lf 117111478853827)) (node (lf 59930162520101) (lf 119855224012890) (lf 59930162520101) (lf 59930162520101)) (node (lf 3490125) (lf 7010510420318724866056) (lf 3490125) (lf 3490125))) (node (node (lf 125355399856260) (lf 83566776451096) (lf 125355399856260) (lf 125355399856260)) (node (lf 981897982156300426) (lf 1026920779055136822) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 17248936113) (lf 134702523580428) (lf 17248936113) (lf 17248936113)) (node (lf 774702707851493400) (lf 6493992581253686394892) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 1630343) (lf 9060728884) (lf 7305766428382346068006) (lf 1630343)) (node (lf 16040452263) (lf 7379517379178834346028) (lf 16040452263) (lf 16040452263)) (node (lf 14967005383) (lf 954868681233039424) (lf 14967005383) (lf 14967005383)) (node (lf 1153058959936684220) (lf 101166210834470) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 46732801122323) (lf 1035933476472012864) (lf 46732801122323) (lf 46732801122323)) (node (lf 69823216705567) (lf 954863182198259764) (lf 69823216705567) (lf 69823216705567)) (node (lf 14832853197) (lf 981896877409255500) (lf 14832853197) (lf 14832853197)) (node (lf 3309867) (lf 630578716099051528) (lf 3309867) (lf 3309867))) (node (node (lf 4228112411) (lf 119855223881735) (lf 4228112411) (lf 4228112411)) (node (lf 8412634141899923931268) (lf 136347898544180) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143526599) (lf 1117018060370149476) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277151) (lf 7305703361494888349704) (lf 3277151) (lf 3277151))) (node (node (lf 2617548809) (lf 900803493190123544) (lf 2617548809) (lf 2617548809)) (node (lf 5302214727) (lf 918844280247222330) (lf 5302214727) (lf 5302214727)) (node (lf 2023669) (lf 1130488178797658132) (lf 2023669) (lf 2023669)) (node (lf 954846693215076376) (lf 7453223277486374420500) (lf 954846693215076376) (lf 954846693215076376))))) (node (node (node (node (lf 77978150488493595035746308) (lf 864785690750451723) (lf 104465953177622) (lf 77978150488493595035746308)) (node (lf 95669055742090) (lf 8486403077401597247512) (lf 95669055742090) (lf 95669055742090)) (node (lf 1843407) (lf 1035944469373550650) (lf 1843407) (lf 1843407)) (node (lf 958517) (lf 138001460477974) (lf 958517) (lf 958517))) (node (node (lf 1400971) (lf 100064887128118) (lf 972886383511928902) (lf 1400971)) (node (lf 11363716796102272647188) (lf 9150449846254446313516) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101272277) (lf 105561572851776) (lf 15101272277) (lf 15101272277)) (node (lf 3449251) (lf 138001058758704) (lf 3449251) (lf 3449251))) (node (node (lf 13745439023113) (lf 109960223342664) (lf 13745439023113) (lf 13745439023113)) (node (lf 17248559295) (lf 105560230330420) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401457348696) (lf 981901275455766612) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3473723) (lf 765686706262425608) (lf 3473723) (lf 3473723))) (node (node (lf 1335331) (lf 126452897759334) (lf 1335331) (lf 1335331)) (node (lf 5973286983) (lf 7527172402059630149686) (lf 5973286983) (lf 5973286983)) (node (lf 991333) (lf 1103478674856214536) (lf 991333) (lf 991333)) (node (lf 3342703) (lf 8191246156226359771144) (lf 3342703) (lf 3342703)))) (node (node (node (lf 7158066364012550996100) (lf 100064618266676) (lf 8191210137324945391642) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 8486484142194890063896) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569875) (lf 1117018059967332410) (lf 14698569875) (lf 14698569875)) (node (lf 2023607) (lf 1130522264061280282) (lf 2023607) (lf 2023607))) (node (node (lf 253963) (lf 119852807700491) (lf 253963) (lf 253963)) (node (lf 1107986675685277862) (lf 918828890439909420) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 136904298930329) (lf 9150566955237920948296) (lf 136904298930329) (lf 136904298930329)) (node (lf 3211535) (lf 134704671424600) (lf 3211535) (lf 3211535))) (node (node (lf 972878684850651272) (lf 1117004867103031372) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 13624729795) (lf 112158642372660) (lf 13624729795) (lf 13624729795)) (node (lf 6913040483) (lf 8412724223781565628506) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 8191047997842755108872) (lf 3162439) (lf 3162439))) (node (node (lf 15235113123) (lf 136348771008632) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 8265123229802647207990) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 1103512759717183496) (lf 7315693645) (lf 7315693645)) (node (lf 3416479) (lf 7453151215494289850380) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221601413) (lf 123154631229492) (lf 7010528451209908797478) (lf 13221601413)) (node (lf 7449468971) (lf 1116976278928293912) (lf 7449468971) (lf 7449468971)) (node (lf 119311307415701) (lf 7822338327135587500096) (lf 119311307415701) (lf 119311307415701)) (node (lf 958573) (lf 1130512369127571492) (lf 958573) (lf 958573))) (node (node (lf 3288473613) (lf 900825487650652224) (lf 3288473613) (lf 3288473613)) (node (lf 11585104751532957909018) (lf 1008900882987483180) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9224371956933029675162) (lf 1117002667207360584) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3424537) (lf 1130514570432561222) (lf 3424537) (lf 3424537))) (node (node (lf 12684845205) (lf 1008926169741606923) (lf 12684845205) (lf 12684845205)) (node (lf 125908377182403) (lf 123152416636980) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076771388835266596) (lf 9150612004428334268512) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473749) (lf 7969741112153366380552) (lf 3473749) (lf 3473749))) (node (node (lf 3691307043) (lf 981868287690702872) (lf 3691307043) (lf 3691307043)) (node (lf 42336231399437) (lf 100064014712886) (lf 42336231399437) (lf 42336231399437)) (node (lf 974965) (lf 1103489670241091596) (lf 974965) (lf 974965)) (node (lf 83572212269080) (lf 7453232280287582666764) (lf 83572212269080) (lf 83572212269080)))) (node (node (node (lf 40133852274697) (lf 100064618299446) (lf 7453376409769309945894) (lf 40133852274697)) (node (lf 4362477613) (lf 819749697295401004) (lf 4362477613) (lf 4362477613)) (node (lf 135254427451590) (lf 8412697187890150195264) (lf 135254427451590) (lf 135254427451590)) (node (lf 14093884496544902529086) (lf 1103490771497566246) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10268876947) (lf 1116998268757737483) (lf 10268876947) (lf 10268876947)) (node (lf 106115691372703) (lf 1116992771199516724) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843421) (lf 9150593979034708475980) (lf 1843421) (lf 1843421)) (node (lf 3457325) (lf 828739306377019400) (lf 3457325) (lf 3457325))) (node (node (lf 6375858207) (lf 1026943869403299936) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 981884780365168694) (lf 1630279) (lf 1630279)) (node (lf 135805726941351) (lf 138000118751274) (lf 135805726941351) (lf 135805726941351)) (node (lf 3440993) (lf 891813890416492552) (lf 3440993) (lf 3440993))) (node (node (lf 319497) (lf 1008889885857628184) (lf 319497) (lf 319497)) (node (lf 7449731143) (lf 1026930672914726970) (lf 7449731143) (lf 7449731143)) (node (lf 2007219) (lf 1130496974890811412) (lf 2007219) (lf 2007219)) (node (lf 981868290979348504) (lf 7305658332095684329492) (lf 981868290979348504) (lf 981868290979348504))))) (node (node (node (node (lf 1335429) (lf 954857684640038923) (lf 999903577189629974) (lf 1335429)) (node (lf 26941055131685) (lf 8043699234030272217112) (lf 26941055131685) (lf 26941055131685)) (node (lf 123159128408264) (lf 1008926169741606970) (lf 123159128408264) (lf 123159128408264)) (node (lf 2023543) (lf 138003608223766) (lf 2023543) (lf 2023543))) (node (node (lf 9887797105876965343236) (lf 105562176487482) (lf 1071975470918910040) (lf 9887797105876965343236)) (node (lf 34638307680279) (lf 8265042159511796252716) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101272265) (lf 9150503904843137646664) (lf 15101272265) (lf 15101272265)) (node (lf 3178761) (lf 1130512369932877872) (lf 3178761) (lf 3178761))) (node (node (lf 1261021641035644936) (lf 109960223506504) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 141300197695665) (lf 981894675969933364) (lf 141300197695665) (lf 141300197695665)) (node (lf 193520556802136) (lf 9150593983432754987092) (lf 193520556802136) (lf 193520556802136)) (node (lf 3277119) (lf 891787497707847688) (lf 3277119) (lf 3277119))) (node (node (lf 2886000675) (lf 1117019159478976523) (lf 2886000675) (lf 2886000675)) (node (lf 48933166948361) (lf 8412616117599299239990) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030211084331) (lf 1103486371437723656) (lf 61030211084331) (lf 61030211084331)) (node (lf 3424627) (lf 8191327221019652587528) (lf 3424627) (lf 3424627)))) (node (node (node (lf 4630585349) (lf 9328607284) (lf 7010510435711887654948) (lf 4630585349)) (node (lf 846773498580123812) (lf 8412724187497681911832) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 46734814781461) (lf 126452293746746) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956054201) (lf 1130494776941264932) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 81605370723245044590002182) (lf 125353654517818) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 136902151184567) (lf 954857686116761644) (lf 136902151184567) (lf 136902151184567)) (node (lf 52233044189211) (lf 1008916274808094792) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326223) (lf 138004682702958) (lf 3326223) (lf 3326223))) (node (node (lf 10404368998033136959498) (lf 981901273039798283) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8338874188302428700867) (lf 1035944469373550644) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504023779) (lf 8486529214475047567450) (lf 15504023779) (lf 15504023779)) (node (lf 3293511) (lf 828752500516749320) (lf 3293511) (lf 3293511))) (node (node (lf 3557138469) (lf 7822194189957278826520) (lf 3557138469) (lf 3557138469)) (node (lf 58829979639883) (lf 9150566945342316298294) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324327) (lf 1103466580496564236) (lf 69826438324327) (lf 69826438324327)) (node (lf 3539325) (lf 909804095509020684) (lf 3539325) (lf 3539325)))) (node (node (node (lf 7231862348606289805445) (lf 126452897726516) (lf 7305703377987562766374) (lf 7231862348606289805445)) (node (lf 11879702699) (lf 900814488306352172) (lf 11879702699) (lf 11879702699)) (node (lf 9002984002601856041108) (lf 8486421113790339317824) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056413) (lf 1103503965503078436) (lf 2056413) (lf 2056413))) (node (node (lf 1812111379) (lf 954868683179196480) (lf 1812111379) (lf 1812111379)) (node (lf 1581245) (lf 1026915281496997932) (lf 1581245) (lf 1581245)) (node (lf 6510321755) (lf 8486457149184428113996) (lf 6510321755) (lf 6510321755)) (node (lf 3244315) (lf 1130534361642156102) (lf 3244315) (lf 3244315))) (node (node (lf 1810581) (lf 1035947767908483083) (lf 1810581) (lf 1810581)) (node (lf 117111478853765) (lf 125351439925300) (lf 117111478853765) (lf 117111478853765)) (node (lf 1099004218327990436) (lf 1035951068054077536) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342681) (lf 7010528434717234380808) (lf 3342681) (lf 3342681))) (node (node (lf 127005875298467) (lf 83569997676568) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758980293) (lf 954868679756480570) (lf 13758980293) (lf 13758980293)) (node (lf 974899) (lf 1103492968776024076) (lf 974899) (lf 974899)) (node (lf 83566776221707) (lf 8191264172823892541452) (lf 83566776221707) (lf 83566776221707)))) (node (node (node (lf 83572078723204) (lf 900819990092513334) (lf 891813892698193962) (lf 83572078723204)) (node (lf 11879702701) (lf 954857684640153644) (lf 11879702701) (lf 11879702701)) (node (lf 53332287332425) (lf 8412724209487914467392) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249018081) (lf 1130525563401519142) (lf 17249018081) (lf 17249018081))) (node (node (lf 117108257235077) (lf 918844284475113544) (lf 117108257235077) (lf 117108257235077)) (node (lf 105565935485086) (lf 123151745237044) (lf 105565935485086) (lf 105565935485086)) (node (lf 1826911) (lf 9150611993433217990732) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 5682263782215928414216) (lf 3391797) (lf 3391797))) (node (node (lf 12819095707) (lf 1117015861950873696) (lf 12819095707) (lf 12819095707)) (node (lf 12027736546106405347334) (lf 100062672142390) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1108016365720846502) (lf 1130480481410842632) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375461) (lf 1071957875511640072) (lf 3375461) (lf 3375461))) (node (node (lf 401417) (lf 1116976278525132824) (lf 401417) (lf 401417)) (node (lf 1827023) (lf 109959619084346) (lf 1827023) (lf 1827023)) (node (lf 2023603) (lf 138001058529300) (lf 2023603) (lf 2023603)) (node (lf 1026904286984699928) (lf 891813891221798932) (lf 1026904286984699928) (lf 1026904286984699928))))) (node (node (node (node (lf 1335431) (lf 1026915282100977708) (lf 6272640667264605274138) (lf 1335431)) (node (lf 59926403964941) (lf 8043735262827291246616) (lf 59926403964941) (lf 59926403964941)) (node (lf 1745107) (lf 1117012562409111610) (lf 1745107) (lf 1745107)) (node (lf 8523800679) (lf 1130494776270176282) (lf 8523800679) (lf 8523800679))) (node (node (lf 11610988677) (lf 109955995090955) (lf 11610988677) (lf 11610988677)) (node (lf 11437512784544503578662) (lf 9150485875051465343020) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564270233) (lf 8412670170690432434248) (lf 14564270233) (lf 14564270233)) (node (lf 3326217) (lf 1130525564072607792) (lf 3326217) (lf 3326217))) (node (node (lf 14563877013) (lf 981896878281670732) (lf 14563877013) (lf 14563877013)) (node (lf 1597507) (lf 109958276907060) (lf 1597507) (lf 1597507)) (node (lf 15101305049) (lf 9150611997831264501844) (lf 15101305049) (lf 15101305049)) (node (lf 3408193) (lf 1071931485487022088) (lf 3408193) (lf 3408193))) (node (node (lf 11208532131) (lf 126453166358630) (lf 11208532131) (lf 11208532131)) (node (lf 110514274869385) (lf 8043699250522946633782) (lf 110514274869385) (lf 110514274869385)) (node (lf 109412288176133265261609034) (lf 1103490769484300296) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3424633) (lf 6051198665889813790732) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630683653) (lf 109955995041803) (lf 7010528450110397169700) (lf 4630683653)) (node (lf 846773498580074636) (lf 8486529178191163850776) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 102762974726248130400632852) (lf 7822320312737077985344) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1121531563521802424) (lf 1130500274499485732) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1302663) (lf 9060565050) (lf 1302663) (lf 1302663)) (node (lf 136352328261814) (lf 8412697176895033917484) (lf 136352328261814) (lf 136352328261814)) (node (lf 50033349713947) (lf 1026930673317609544) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326229) (lf 1130522266477199422) (lf 3326229) (lf 3326229))) (node (node (lf 14698143899) (lf 1035944471588290644) (lf 14698143899) (lf 14698143899)) (node (lf 55531042054213) (lf 1008926169741606964) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 1035947768177016922) (lf 15504007331) (lf 15504007331)) (node (lf 3260747) (lf 8781388844198808289288) (lf 3260747) (lf 3260747))) (node (node (lf 125905692565667) (lf 774702705905336344) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385788735498) (lf 1008906379203444790) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911055) (lf 1130494775330652172) (lf 16040911055) (lf 16040911055)) (node (lf 3441023) (lf 7010456379322219577356) (lf 3441023) (lf 3441023)))) (node (node (node (lf 319495) (lf 9329000500) (lf 909828290939273254) (lf 319495)) (node (lf 11745452199) (lf 1008900880973856812) (lf 11745452199) (lf 11745452199)) (node (lf 14564352199) (lf 8043735284817523802176) (lf 14564352199) (lf 14564352199)) (node (lf 2105533) (lf 1103478676869480486) (lf 2105533) (lf 2105533))) (node (node (lf 12013756563) (lf 1008911876090232843) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956091) (lf 1116987273641803820) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321741) (lf 8265123241897275113548) (lf 6510321741) (lf 6510321741)) (node (lf 3260711) (lf 1130525566756962392) (lf 3260711) (lf 3260711))) (node (node (lf 14832279693) (lf 1117012562409111559) (lf 14832279693) (lf 14832279693)) (node (lf 125907840311429) (lf 1117019159478976564) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449927719) (lf 9150621013826612281444) (lf 7449927719) (lf 7449927719)) (node (lf 3473755) (lf 8191120055436793167880) (lf 3473755) (lf 3473755))) (node (node (lf 1035927981061849222) (lf 7379517368183718068248) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14832738501) (lf 1035933474257109050) (lf 14832738501) (lf 14832738501)) (node (lf 811091) (lf 1130525561656688652) (lf 811091) (lf 811091)) (node (lf 900803497686532120) (lf 828747003763834900) (lf 900803497686532120) (lf 900803497686532120)))) (node (node (node (lf 109961364447366) (lf 981884783385329718) (lf 855785096081817648) (lf 109961364447366)) (node (lf 1466419) (lf 1116987273641410604) (lf 1466419) (lf 1466419)) (node (lf 48933972287513) (lf 1008911878103760960) (lf 48933972287513) (lf 48933972287513)) (node (lf 17248821441) (lf 138001058709546) (lf 17248821441) (lf 17248821441))) (node (node (lf 30238650343447) (lf 981894679258415176) (lf 30238650343447) (lf 30238650343447)) (node (lf 175926223028272) (lf 8456192052) (lf 175926223028272) (lf 175926223028272)) (node (lf 12913153249393756454942) (lf 1117004865827848268) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522869) (lf 828743704423596040) (lf 3522869) (lf 3522869))) (node (node (lf 1581215) (lf 1035953267681312868) (lf 1581215) (lf 1581215)) (node (lf 15503794375) (lf 7527136373262611120182) (lf 15503794375) (lf 15503794375)) (node (lf 9076870067985174806694) (lf 137997836271624) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539301) (lf 8191210127429340741640) (lf 3539301) (lf 3539301))) (node (node (lf 58826892337187) (lf 8412580072309605793816) (lf 58826892337187) (lf 58826892337187)) (node (lf 16040714443) (lf 1026932871938015290) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 1130534358286712852) (lf 1859795) (lf 1859795)) (node (lf 1116976279532273688) (lf 7969849205141493235732) (lf 1116976279532273688) (lf 1116976279532273688)))))) (node (node (node (node (node (lf 286739) (lf 94561892663303) (lf 101166210138134) (lf 286739)) (node (lf 90068884532267570048622602) (lf 8043681219631762702360) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695949) (lf 981901273039798330) (lf 1695949) (lf 1695949)) (node (lf 991349) (lf 138000520839190) (lf 991349) (lf 991349))) (node (node (lf 614411) (lf 1035927979182309430) (lf 909831590682116158) (lf 614411)) (node (lf 12282388627) (lf 8412580083304722071596) (lf 12282388627) (lf 12282388627)) (node (lf 66526426767385) (lf 9150620994035402981440) (lf 66526426767385) (lf 66526426767385)) (node (lf 3318163) (lf 1130525563669954602) (lf 3318163) (lf 3318163))) (node (node (lf 10256632915856673923078) (lf 1035937874518523976) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12953575609) (lf 1008911876090232884) (lf 12953575609) (lf 12953575609)) (node (lf 14967070879) (lf 8486484175180238897236) (lf 14967070879) (lf 14967070879)) (node (lf 3359035) (lf 7969660047360073564168) (lf 3359035) (lf 3359035))) (node (node (lf 1843353) (lf 1117018061242564708) (lf 1843353) (lf 1843353)) (node (lf 48933166964805) (lf 8486367065097252634678) (lf 48933166964805) (lf 48933166964805)) (node (lf 991335) (lf 1130494775062216712) (lf 991335) (lf 991335)) (node (lf 3539307) (lf 8781532959386884407304) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1335443) (lf 1116987273641295883) (lf 8191102050933888303130) (lf 1335443)) (node (lf 11068532859376786243596) (lf 9150539907251877609496) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728707) (lf 1117015860944044090) (lf 1728707) (lf 1728707)) (node (lf 16712130743) (lf 1130511268944838682) (lf 16712130743) (lf 16712130743))) (node (node (lf 253969) (lf 116553870163979) (lf 253969) (lf 253969)) (node (lf 855785096552530086) (lf 8486421102795223040044) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 119311307448473) (lf 8412697192288196706376) (lf 119311307448473) (lf 119311307448473)) (node (lf 3293453) (lf 134703463465030) (lf 3293453) (lf 3293453))) (node (node (lf 14563877001) (lf 112159515033676) (lf 14563877001) (lf 14563877001)) (node (lf 13624713411) (lf 1008918473160097844) (lf 13624713411) (lf 13624713411)) (node (lf 17248821465) (lf 1117009263874359380) (lf 17248821465) (lf 17248821465)) (node (lf 3178821) (lf 7010456377123196321800) (lf 3178821) (lf 3178821))) (node (node (lf 12013854883) (lf 9329164394) (lf 12013854883) (lf 12013854883)) (node (lf 119310502109321) (lf 8486457137089800208438) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742821) (lf 1130522262853320712) (lf 7315742821) (lf 7315742821)) (node (lf 3219847) (lf 7010429357724455305228) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 116553870114827) (lf 855785095276511268) (lf 13221568645)) (node (lf 7449485359) (lf 9150620972045170425880) (lf 7449485359) (lf 7449485359)) (node (lf 117112149942421) (lf 900825485704495168) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007707) (lf 1130507971080994852) (lf 1007707) (lf 1007707))) (node (node (lf 1695919) (lf 9060728890) (lf 1695919) (lf 1695919)) (node (lf 34638576115739) (lf 8486511174787770613804) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610245001371) (lf 1035937873914544200) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 1130514570298343492) (lf 3293463) (lf 3293463))) (node (node (lf 1548443) (lf 1117009265149542484) (lf 1548443) (lf 1548443)) (node (lf 125907571876035) (lf 119855223881780) (lf 125907571876035) (lf 125907571876035)) (node (lf 7315693637) (lf 1117012562812010586) (lf 7315693637) (lf 7315693637)) (node (lf 3375445) (lf 7231871349203642138632) (lf 3375445) (lf 3375445))) (node (node (lf 1026915284114751620) (lf 900803493190074392) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981896882577490058) (lf 1035927976967716918) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1958065) (lf 138001058463756) (lf 1958065) (lf 1958065)) (node (lf 774702701744422923) (lf 7010501415318493364236) (lf 774702701744422923) (lf 774702701744422923)))) (node (node (node (lf 1122313) (lf 8456142859) (lf 7453340380972290916390) (lf 1122313)) (node (lf 16040583343) (lf 8043600165833586163756) (lf 16040583343) (lf 16040583343)) (node (lf 1108007568621060294) (lf 9150539929242110165056) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 69826975227967) (lf 138001058676774) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 46732801155093) (lf 1035933476740448320) (lf 46732801155093) (lf 46732801155093)) (node (lf 96111964126363120197550110) (lf 1008906378532012084) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1810651) (lf 8412724216084984234060) (lf 1810651) (lf 1810651)) (node (lf 3375405) (lf 5682227753418909384712) (lf 3375405) (lf 3375405))) (node (node (lf 6375596059) (lf 119855828156506) (lf 6375596059) (lf 6375596059)) (node (lf 8412670170696942895236) (lf 900819985864540214) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143526567) (lf 1117019159479009382) (lf 131407143526567) (lf 131407143526567)) (node (lf 3318163) (lf 7969786148149640167432) (lf 3318163) (lf 3318163))) (node (node (lf 319525) (lf 918817891968040984) (lf 319525) (lf 319525)) (node (lf 6375989323) (lf 954873077803057210) (lf 6375989323) (lf 6375989323)) (node (lf 2056437) (lf 1103472078591655956) (lf 2056437) (lf 2056437)) (node (lf 981868287690473479) (lf 6494001592850987663380) (lf 981868287690473479) (lf 981868287690473479))))) (node (node (node (node (lf 1106053) (lf 900814492534374444) (lf 107764488110102) (lf 1106053)) (node (lf 94569476931722) (lf 900803495471939608) (lf 94569476931722) (lf 94569476931722)) (node (lf 1679561) (lf 116555346772026) (lf 1679561) (lf 1679561)) (node (lf 2040053) (lf 134703328296982) (lf 2040053) (lf 2040053))) (node (node (lf 1663115) (lf 1116992772206690358) (lf 1071965575314260038) (lf 1663115)) (node (lf 1387172460461588500) (lf 7527172396562072010796) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14564368585) (lf 1116998269160849472) (lf 14564368585) (lf 14564368585)) (node (lf 3514795) (lf 1130507971886301232) (lf 3514795) (lf 3514795))) (node (node (lf 48929945346069) (lf 109960491778120) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115557171377) (lf 1116998268757737524) (lf 106115557171377) (lf 106115557171377)) (node (lf 1585320401457348696) (lf 8412724220483030745172) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3506491) (lf 101164196741128) (lf 3506491) (lf 3506491))) (node (node (lf 2617548835) (lf 126450951569419) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964745) (lf 7822320307239519846454) (lf 48933166964745) (lf 48933166964745)) (node (lf 827465) (lf 1130500272620437512) (lf 827465) (lf 827465)) (node (lf 3482023) (lf 8781541966586139164680) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1089541) (lf 100064886702132) (lf 6272640672762163413028) (lf 1089541)) (node (lf 103915728511141) (lf 981868288764755992) (lf 103915728511141) (lf 103915728511141)) (node (lf 1744981) (lf 125352782102586) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 1130525562596212762) (lf 2039929) (lf 2039929))) (node (node (lf 385035) (lf 119856096297018) (lf 385035) (lf 385035)) (node (lf 1107989974287311014) (lf 8043735273822407524396) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 136903761928345) (lf 981894678385999944) (lf 136903761928345) (lf 136903761928345)) (node (lf 3244303) (lf 138003206307928) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 112158642372619) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 981901273039798324) (lf 14161600707) (lf 14161600707)) (node (lf 7181475939) (lf 1008926170412744794) (lf 7181475939) (lf 7181475939)) (node (lf 3211591) (lf 6125057697579801018376) (lf 3211591) (lf 3211591))) (node (node (lf 8338730055520019054755) (lf 774702702281457688) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 50033081294923) (lf 8412697182392592056374) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315693613) (lf 1130534357481406472) (lf 7315693613) (lf 7315693613)) (node (lf 3441021) (lf 7969660049559096819724) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11074183301) (lf 125353386082356) (lf 7453250308979743342630) (lf 11074183301)) (node (lf 4228243495) (lf 819749693805723692) (lf 4228243495) (lf 4228243495)) (node (lf 121510330671253) (lf 8043699256020504772672) (lf 121510330671253) (lf 121510330671253)) (node (lf 893021) (lf 1103492970386636836) (lf 893021) (lf 893021))) (node (node (lf 3288473609) (lf 900825487919087680) (lf 3288473609) (lf 3288473609)) (node (lf 11585104751532957843482) (lf 8486529189186280128556) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9224371956933029609626) (lf 8043735291414593568844) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3490073) (lf 1103500669249847366) (lf 3490073) (lf 3490073))) (node (node (lf 14832328845) (lf 1008926172627337306) (lf 14832328845) (lf 14832328845)) (node (lf 117111747322053) (lf 1117015860944044084) (lf 117111747322053) (lf 117111747322053)) (node (lf 125909316706469) (lf 1026943868799320160) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490133) (lf 8191102041038283653128) (lf 3490133) (lf 3490133))) (node (node (lf 3691372583) (lf 1008889885857579032) (lf 3691372583) (lf 3691372583)) (node (lf 59928551661581) (lf 1116992771602710582) (lf 59928551661581) (lf 59928551661581)) (node (lf 1007735) (lf 1103490769752735756) (lf 1007735) (lf 1007735)) (node (lf 819738704125280280) (lf 7453250294686092181516) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 4899086345) (lf 100059450884107) (lf 7969885243834116915238) (lf 4899086345)) (node (lf 4362477585) (lf 864785690750566444) (lf 4362477585) (lf 4362477585)) (node (lf 135254830153926) (lf 8486484164185122619456) (lf 135254830153926) (lf 135254830153926)) (node (lf 14093884496544902398014) (lf 1130512369261789222) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 117108257235091) (lf 1116998270033264704) (lf 117108257235091) (lf 117108257235091)) (node (lf 864796144030826654) (lf 100064014286900) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832804045) (lf 1008918475173527628) (lf 14832804045) (lf 14832804045)) (node (lf 3522861) (lf 7010393326728413020168) (lf 3522861) (lf 3522861))) (node (node (lf 1302683) (lf 1035951068658057312) (lf 1302683) (lf 1302683)) (node (lf 12027628456416746422278) (lf 1008906378532044854) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407143297191) (lf 138000521404464) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490145) (lf 909828288926007304) (lf 3490145) (lf 3490145))) (node (node (lf 3288637449) (lf 1026904284635545624) (lf 3288637449) (lf 3288637449)) (node (lf 7449862223) (lf 1035937872303685690) (lf 7449862223) (lf 7449862223)) (node (lf 2056439) (lf 1103478675661520916) (lf 2056439) (lf 2056439)) (node (lf 1008889888475185176) (lf 7969741118750436147220) (lf 1008889888475185176) (lf 1008889888475185176))))) (node (node (node (node (lf 1597573) (lf 954857688331354156) (lf 1071961172301299734) (lf 1597573)) (node (lf 26941055131661) (lf 8412634115505134338072) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 1026940568519524410) (lf 1728595) (lf 1728595)) (node (lf 8523817079) (lf 138004682096662) (lf 8523817079) (lf 8523817079))) (node (node (lf 81000834017446539126980612) (lf 105557411708939) (lf 7969885260326791331908) (lf 81000834017446539126980612)) (node (lf 34638307581975) (lf 8412616112101741101100) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711950553) (lf 918844283602698312) (lf 16711950553) (lf 16711950553)) (node (lf 3211529) (lf 1130514568956166192) (lf 3211529) (lf 3211529))) (node (node (lf 1261056275853246472) (lf 954875280248963148) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 17248559289) (lf 1008916274136809524) (lf 17248559289) (lf 17248559289)) (node (lf 15101321433) (lf 1008922873220038740) (lf 15101321433) (lf 15101321433)) (node (lf 3309887) (lf 909801896485765128) (lf 3309887) (lf 3309887))) (node (node (lf 3422871587) (lf 1117019160754192486) (lf 3422871587) (lf 3422871587)) (node (lf 4899512329) (lf 8486403093894271664182) (lf 4899512329) (lf 4899512329)) (node (lf 61030076801099) (lf 1130507969201946632) (lf 61030076801099) (lf 61030076801099)) (node (lf 3252619) (lf 8781623031379431981064) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 105557411659787) (lf 8781397866791225835556) (lf 1409392645)) (node (lf 792728653582860428) (lf 8486511163792654336024) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 51133264076821) (lf 136347495776314) (lf 51133264076821) (lf 51133264076821)) (node (lf 1153058410315284696) (lf 1103475378200330276) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1302667) (lf 126452897726522) (lf 1302667) (lf 1302667)) (node (lf 136901614297241) (lf 9150539918246993887276) (lf 136901614297241) (lf 136901614297241)) (node (lf 51133398212635) (lf 9150593976835685220424) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178773) (lf 1130511271360757822) (lf 3178773) (lf 3178773))) (node (node (lf 10404369013426501148682) (lf 981901276328181844) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1613893) (lf 116555346772020) (lf 1613893) (lf 1613893)) (node (lf 15369789635) (lf 1026940568922259546) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 7010501413119470108680) (lf 3342663) (lf 3342663))) (node (node (lf 6778363941) (lf 8043555118842196099096) (lf 6778363941) (lf 6778363941)) (node (lf 58829979607107) (lf 981884782781349942) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438324303) (lf 1130488178260787212) (lf 69826438324303) (lf 69826438324303)) (node (lf 3359103) (lf 6051225687487578062860) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1105927) (lf 126450682724363) (lf 855785095410728998) (lf 1105927)) (node (lf 11879702695) (lf 918828887084269612) (lf 11879702695) (lf 11879702695)) (node (lf 9003002017000365523092) (lf 918839884214009920) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056381) (lf 1103512761596231716) (lf 2056381) (lf 2056381))) (node (node (lf 1812127763) (lf 954868683447631936) (lf 1812127763) (lf 1812127763)) (node (lf 1548461) (lf 1035922479409578028) (lf 1548461) (lf 1548461)) (node (lf 6241869909) (lf 954875278302806092) (lf 6241869909) (lf 6241869909)) (node (lf 3277083) (lf 1130522267282505802) (lf 3277083) (lf 3277083))) (node (node (lf 1548429) (lf 1035947770391609434) (lf 1548429) (lf 1548429)) (node (lf 125907571875973) (lf 1117018059967332404) (lf 125907571875973) (lf 125907571875973)) (node (lf 134155788124324) (lf 1117015860944126048) (lf 134155788124324) (lf 134155788124324)) (node (lf 3359067) (lf 7231889363602151653384) (lf 3359067) (lf 3359067))) (node (node (lf 127005875364007) (lf 1116976278525083672) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832738507) (lf 981890277923356730) (lf 14832738507) (lf 14832738507)) (node (lf 1007715) (lf 1130514566540247052) (lf 1007715) (lf 1007715)) (node (lf 83572212318232) (lf 8781559983183671934988) (lf 83572212318232) (lf 83572212318232)))) (node (node (node (lf 900803497552822404) (lf 918834388602028086) (lf 909828291207708714) (lf 900803497552822404)) (node (lf 12953460911) (lf 981879282807029804) (lf 12953460911) (lf 12953460911)) (node (lf 66526963769429) (lf 8486511185782886891584) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018049) (lf 1103512761730449446) (lf 17249018049) (lf 17249018049))) (node (node (lf 14295408773) (lf 954873081225707592) (lf 14295408773) (lf 14295408773)) (node (lf 864796144030826654) (lf 125351036928052) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69825498701915) (lf 1035940071595622476) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424565) (lf 6051198663690790535176) (lf 3424565) (lf 3424565))) (node (node (lf 14966579355) (lf 1117015860944044043) (lf 14966579355) (lf 14966579355)) (node (lf 12027736546106338197510) (lf 1116992771199549494) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1071983720075411622) (lf 1103463281693196296) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3424613) (lf 7305766411889671651336) (lf 3424613) (lf 3424613))) (node (node (lf 1333091880531165192) (lf 83571339903000) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 1958095) (lf 954875276826345530) (lf 1958095) (lf 1958095)) (node (lf 2056419) (lf 1130507970007253012) (lf 2056419) (lf 2056419)) (node (lf 1026904284635267083) (lf 909828289731313684) (lf 1026904284635267083) (lf 1026904284635267083))))) (node (node (node (node (lf 1597575) (lf 1026915282369413164) (lf 828753601236353050) (lf 1597575)) (node (lf 26941055082509) (lf 8265096191712208519192) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 119855223881786) (lf 14698586323) (lf 14698586323)) (node (lf 8523800631) (lf 1130496975293464602) (lf 8523800631) (lf 8523800631))) (node (node (lf 13758472325) (lf 109960491499578) (lf 13758472325) (lf 13758472325)) (node (lf 11437512784544503578646) (lf 900814491930394668) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711884953) (lf 8486457146985404858440) (lf 16711884953) (lf 16711884953)) (node (lf 3178765) (lf 1130534360165761072) (lf 3178765) (lf 3178765))) (node (node (lf 101715094446217) (lf 1008918476045942860) (lf 101715094446217) (lf 101715094446217)) (node (lf 4765294659) (lf 1117002666804314164) (lf 4765294659) (lf 4765294659)) (node (lf 15101305049) (lf 1026937271729553492) (lf 15101305049) (lf 15101305049)) (node (lf 3440961) (lf 6051225685288554807304) (lf 3440961) (lf 3440961))) (node (node (lf 11476967587) (lf 136348502524010) (lf 11476967587) (lf 11476967587)) (node (lf 14564270279) (lf 8486421108292781178934) (lf 14564270279) (lf 14564270279)) (node (lf 109412288176133265261609002) (lf 1130512367248523272) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3449251) (lf 6124985642184786214924) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630814725) (lf 109960491499572) (lf 828759099465662500) (lf 4630814725)) (node (lf 1433647) (lf 1026904285038542872) (lf 1433647) (lf 1433647)) (node (lf 102762974708232082422267924) (lf 8043681241621995257920) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1153058410180837560) (lf 134702523777060) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1433735) (lf 9329000506) (lf 1433735) (lf 1433735)) (node (lf 1116998273120780440) (lf 8486484153190006341676) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 104576584825608357357961290) (lf 9150611991234194735176) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162391) (lf 1130525565012131902) (lf 3162391) (lf 3162391))) (node (node (lf 14698111123) (lf 1035944469373550603) (lf 14698111123) (lf 14698111123)) (node (lf 55531042086981) (lf 1026940568519524404) (lf 55531042086981) (lf 55531042086981)) (node (lf 1035953273856082082) (lf 9150621008329054142554) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342667) (lf 6272640657369000624136) (lf 3342667) (lf 3342667))) (node (node (lf 125905692565637) (lf 9150359763266782461976) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410416455883) (lf 9150593966940080570422) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911023) (lf 1103475376589717516) (lf 16040911023) (lf 16040911023)) (node (lf 3506559) (lf 7453178237092054122508) (lf 3506559) (lf 3506559)))) (node (node (node (lf 581639) (lf 136348502523956) (lf 972878685722574886) (lf 581639)) (node (lf 12819226795) (lf 94565113954348) (lf 12819226795) (lf 12819226795)) (node (lf 14967054535) (lf 8265096213702441074752) (lf 14967054535) (lf 14967054535)) (node (lf 2007261) (lf 1130500274633703462) (lf 2007261) (lf 2007261))) (node (node (lf 14161240211) (lf 1008911878976176192) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956087) (lf 94566456573996) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241820749) (lf 8412697194487219961932) (lf 6241820749) (lf 6241820749)) (node (lf 3309863) (lf 1130534362850115672) (lf 3309863) (lf 3309863))) (node (node (lf 990895282450497676) (lf 1117012563415990362) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 125908377182341) (lf 126452293746740) (lf 125908377182341) (lf 125908377182341)) (node (lf 6912794663) (lf 1035953267077333092) (lf 6912794663) (lf 6912794663)) (node (lf 3490139) (lf 828759097586614280) (lf 3490139) (lf 3490139))) (node (node (lf 1035927981531652230) (lf 8412535036313332006936) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13758931085) (lf 105560230330426) (lf 13758931085) (lf 13758931085)) (node (lf 811059) (lf 1103512759985618956) (lf 811059) (lf 811059)) (node (lf 918817895927611416) (lf 6125057704176870785044) (lf 918817895927611416) (lf 918817895927611416)))) (node (node (node (lf 1138699) (lf 981884783653765174) (lf 972878686393663536) (lf 1138699)) (node (lf 3691421747) (lf 94566456180780) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865689) (lf 8486529200181396406336) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195139) (lf 1130507971483648042) (lf 3195139) (lf 3195139))) (node (node (lf 84022336846697872777953286) (lf 1008916276754251848) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 21475369022) (lf 900825483422728244) (lf 21475369022) (lf 21475369022)) (node (lf 12913288357382577569822) (lf 112158642618444) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3359031) (lf 7010429355525432049672) (lf 3359031) (lf 3359031))) (node (node (lf 1843359) (lf 1035953265466703883) (lf 1843359) (lf 1843359)) (node (lf 15503777987) (lf 7822284278442500816950) (lf 15503777987) (lf 15503777987)) (node (lf 8121016421) (lf 1130488177992351752) (lf 8121016421) (lf 8121016421)) (node (lf 3359083) (lf 8781505937789120135176) (lf 3359083) (lf 3359083))) (node (node (lf 58827831877675) (lf 864774698452910104) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972615) (lf 1035940071326974010) (lf 14966972615) (lf 14966972615)) (node (lf 1859763) (lf 137999044263958) (lf 1859763) (lf 1859763)) (node (lf 1116976279800709144) (lf 855768595756695574) (lf 1116976279800709144) (lf 1116976279800709144)))))))
set_option maxRecDepth 524288 in
private def p34971 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a2435a51db8d5e02d28ecc7970e61475e02e805f1cdd47560c68210a30f02243259186a3a70c8c1bb51d1a2ca097c8e7c027042147360c48508a38f192c1f483ed236b3a5c8848e94a35f44247684dc7a36a46a40e491c71cfa473454991b5238e46a4131817105ea0be41488dc71c16018c8d7816301ae016c0668217049a02148e780c907c61a0a8e7c08f104a166c75551af80c6388c8b28013004e061403a81c1235d47368e38e8ca397023c8e4c3f10191471e131919aa36b05c48da51c58f2e1b0a8e1c6c30f2e1aba8e0c1f51b2546d613191b5033a022403180c903b61bc62fb85ef0d0f0fcc2b94683816a1abc34186c3021109c605a86b304e21a1c37851bf8106021470f51b582e246d28ddc7a50d7d46d613182f9054646d402091ae8daf1e2436b51b584c6018c17a82f90546061403a91af9c863a340f78d92a3130be41518e0a9527195c54991af011246248da8263237608d48dec1a5042146ee8da8eb523730c148dbc2a305e146d68c48e5903ce39e28c4c171231146ce0b180fea363098c1565189a35e2a4c1188e9f236236bc8c482f504c6464a8d8d1af0096439c75a51af952646b68cf91a8a3571e9c36951a98cae469611c823d011a097c8d251a7847a46960cf82108e5b1e9439651a3816a1abc341873106dd46863d386aca33f05c412c919d86160bd2549ca931d6945e62fd85ef00c60ab48bc4a939526466e0b8830705e9466605a91978d5e1a0c8cac6c30201464e0f48e78a31b05d48b24a9383923a2454982591d3e085472c82171bc2098c73c804b2319464636287890db9463687381e91b5d462e3d386b89527463475a83051d3e05c454981c31cb2078c73c918b231f0a8c17c518d82e20bd48c5ca9304c6096473c8e9f03c6070c72c5189860e3ad20e4c08d0391461e1ec83c4a1e7023c87951858d0e1b7a8c1d10908e14606092804100e945fe3dd87818f5a1e020e4c25f0419070e0e18015039145f632583eb07ce45ee76a91091db545e605e80bf05f12a4e3298a9322ef09642e54a93952605c417c5175893211aa8b0c19d03b101ee030807a952717dc2f39161152636bc030915b00f20e9c2a84a939526194c2f785e70c720a8c8b9c1ed1cf1459e0318263033a076a8adc5f70bce01140238554952b011c03c4a93a2c211cc32586410bee179c16c85530aa2459c8ad83a321922a4c54f8a9b1db6185c1d9866d151e1edc1ac84110d262a4454a876909ae13dc286515b80a645cc2fb85ef07223b548ad90d4a2cf17dc2f385510bde459c54e858915b2456e8ad8574a2cf20a43258ac115ba0d441a39166a2e7434c6d75171802e45be01581c0a2db011c869516b8c3a19b48b4c7b70d261ea63d48650a2cf2aac1e383b31db545963259163811605028b0d15b0bf217dc2f785e70aa215d48afd0d508d945762fc85ef07060ffc235515b85463ad2179c49708d50bc617980c305e1456613385c122af031417a47058c260d3c27784508d231a44382468b859a1c1c38486930d161bcc380828922ab079c14e512ba2561c1a347c613092218ea0d3c1a70352180a318c43d0e9e18c434787a0a29719448a587aaa2a7185c37b515189aa143288fd11f0e0d1bd63d686f4a29f09ac17e51318ca2144489887aaa29b189c3078677056a18ea8a5c68b22931dac28651478f6e1a4c3b4850ca28b18b48a1c60f0ce618da8a0c60f056e19cc31d513f834600b289ec6930e3544ee30f866ea2731a4c38d82fea26f0bfc14f91358e361bfe3dc86fea26714343a491318f5a1daa897c613083a124c27880f308a51bde321866e8d1b1bdc17f868d0e3d44b63db912b8f721bca894c4f10cc9449e14590f78ca243dc37b51258c0e18c2891c4e50cc9448633b911c8f2b1e542f1474b8f3e1d2a367c68f0d9d1c3e3af87710e1d1d1e3a387578f721d5a88fc7b90f3144763078636a2371e7c37b511984ee032285dc5f70bd242ea88bc2d50cc94456286879d0f3e1db2889c6110aa1444630f82df0539443e009802906c5443612f820aa217018403a50dd865a4372884c08f07f20cb41e451078c4a18f2882c0650c520e0a881c061023201da880c73321ff1e2436250fd82e6142287dc0bb018200b287cc6510eee43de3cf87ae834706840d1860288d318a4234806507f20e0a87ac08f1b5643ce1fd83c8a1e3189431b50ef825212c2876c061024e0ea403b50eb88060322874c5f10bfa11aa873c06121cb049403a50e380c2049c1d38076a1c30474258463f8c1e18fa86fc06100f1437604783f90781436e2f7846a88df11bc2f984688a5314a42908664a1b3368c25d8daaa1af11ac234862921a943260478327219143561f9806507360c941c150d380c20e9403c50d182e61464867c3f50a11433603083f307420e0a865c061074a01da864c3d507e20f02863c65105fa1eac3d6871ca18b186c2428630a18717e42f590c189e642fe16b8664a17b17e42f590bb85aa42e62798664a16f136432383b30b5242d625f86510eae42ce3dc87a8a163098410650af8c8e13642d890ad84461944376878f0f6142ae2758664a153191c26c83b30989130626a84c08813102406450a78f3242963dc87b6a14717f42f985790ae609940ec50a18c0e186c318509f8842108c016509d8c0e18c42ea8288a137192414182db0595) (ReplayFast.packedGroup 6 0x7a42848deb018e0762172c24705e61d641718889245e48ec0868e0b0626267c3258bb3179a05bc8b28e07004e07a40c48e03177a076427b80c70a123852171c9e3048e0bcc5e682e505c6192c5d9888b245e48ec6bf816f22ca05146be80d11aea06245de84f71b2636ac18985091b1e0f8c066868293c726941798247245e48ec0c288890caa179c2fc875900ea0114023915b08ae2f045758ba90372039c6f449a58286091c917923b05b2195c32989e3134a046c18d49a5848e278c08c8d7f05e635c4444c9a505c222226b8c1f303da386c2558e1c9ac707cc70d49e3848e48bc91d89e3152b485c6bf49e39c460c4c4cfc1f51c411d664f182e114950bce1798dff02860bcc32a85e70bf21d642298491225e0b04705475985e6378c123922f2476303c57c80e7030a27ca345c37d08e10bce123922f2476061417946318c0e106423f84d70c6112ae12b916085e72dd41238297117a48bc91d82f30956388c6f28e1d062648fc7108265242e07646bf819d03de386a255c14305e637ac45e88bf0c96306c61c816f0282009c0c481d9184a031c27b85091bf50bce57c89f3117a19542f385f901c604340738c0f08a6115c248848f05822a546c9424785e6091c7128ea309560aec189868a89573a8c4cf86550bce17e42558ebd08a6303c3ac818718491d662f385ef0ca611dc31b8c368957192c45f8ea302de050401388bd183630e42558c2509ee3afc284849f018e0af40ec8758895712b42558c370b222fc24cfc64b183630e42fc80d922ca05dc75f84f721b63094091849705811a2e57c86571d1e1a2c0a28e47047a06d453d47599d4639a43ac868b03c6391a123c2f1133e05d417c826304b2091c6b18e671d1a078c721424785e62dd4178899f02ea0be412c826704c617dc2f7824703a22e262ba8c30933f0c1c7114707860a0bc2179cd7124660bcc383830717111c1e1798aeb1ae248cc1798b890c820a0416687070f721bcc4cf8bcb1c4605d492482f9018e47324cfc60d0bce17dc144858d0362267a6b8c2f315d635c417985e70bee190414082cd0e0e1ee43798289036206e44cfc55317810bce919864105060bcc0d8899f05e235c48fb8b0c933f0bcc4cf8ea31ac7388c8cf918d028a009c00991a90381267e18382f31c4a1a2c3acc3131d1d1a2e04586570c9609ac0b78141028a009c00d8013030a070403a82391b2e08440f4825d1cd1091e1238e5e8cdf1eb43ac42f39ac6187c14186410d16488c30682cd0e0e1c2c38887b90f3e1c9437987030f820a2414e81b903ca0bcc4cf8d610cde45d41608d9322b601d2179c6412276179c2fb855309ea192c2f785f91a6e13dc1798d4aa447358c3458b610c82490c89d92230f75490e3258b430bde17e427a84f705e62d32345c61f0c821a2c92152238f5a1c2491152438bce17dc2c6855316a91a2e30382830d15358e1418b630c1a190416687070f721bcc2f385f71ac548ce2f385f70c820bec1788d7124860a0c16687070f721bcc9198d6396c60a240d881b90aa6358a919c64105060b34385879f0e0648cc0f59110a2eb35ac3258d430bde17e427a84f722ea355a925c61b053a07ac17e52498c962ecc5e685ef0bf213d427b82f31779491e13592458b66172a921c2fb05e235c43208aeb05020b3438387b90de61c6c14481f105f944e689c87068f3b1e7c3ce524189220b123a4c7ad0e9148d63068281051548be17d9235245e30e291fce310c9630e433490d11c5d48f653d8adf05ba2a2a91dd23517bd29b65368a7aa473387471285fb0bde37fc1588297246a2dd291bc3051c4529b656f82e114d948d691a82db05c2323291acbcd05ba2e22919d22324630bf489ed13d0e0d48be16f8b74a45b0a04144522b9d760fa476052278116489a914c17505f1489e107820d004e030c8b2522583f20c4c0a28dbb1b86086471e522385060b8416647b78f721edc8a946b98d721e9c34b52219c3e166c715521184d648846e3921103d6399a910d2110bf617bc133817105f2488415650d9a1b235fa910c26724420fdc2e052218bde17e42b7921f88e2487632590d0a4370fdc06452198806142290bc043221547ee1f583e723f548562b78470a42703648c6521184d607ac12382672335483e0ce81c0a41b183414091f6a3e303fc06b80d31bc947b613591ec9b7747c46dd8dc0a417192c74191091d0148268688ed8a40f1e5c36d52059c0a37b46c59203821a03fa900c0cf019a35d28fcc1e303d2360a8f8c21f042e38e234cc7970d3147463258da32212367a123cdc723a247c43258e03048e05ac8688e74a3a301fc04180851c3a396c0ba91d0a3e3033c6c3806123f1091e6e38e0323e22a4c8fe8247060e0bc41488682a3ff016c08051fd8c960fa41f691fb9ce24424737468380b61a0a8fcc0cf019a361c8c08dbca3e3034406b91f0a3ef0a2489582cca3eb1ee438351f38a4a062a8f8d18d1c3947be06282f89ba3192c0479109078a0f646e851ed8ca6172a8e6c64b239a3ac26ddc2151b75440e0219102a3d717ec2f7817123360ab417c51e99ce2158c76651e78f4e1a82859c5e30ca242cc3c85169a2d219ba8f2c60722d2454a349c6930f6e1bda8f1c0b5012a478635587a50d3d477e32b86550082010c0af518787e2461a8eec3e907da3b32344c737016a)) (q (ReplayFast.packedGroup 6 0x4a2e33484fea51319a4174528787960f12942c10d02014a0e639916102de4a064de9255a44238c21dec59b0779490e1259242a44b13d48dcc36d05c935be14881d8876f171c0cc420787923a0a0cdd1b91d6106660fa819902e23a3a0cccc7303ea03140618199238e3a7c9268e9507d605cc74e419998e645840fa8e7b049605bc71082c91ade46fc0b080c5018601643258641016a1ab43d386d30dc61ce49128e9522123a5c005924d1d3e166c61c8c1b0412081c1dd8667096e12f40cd81990b6242ca005c24b059200240058139076e0822912c16f18e645848df81f51cf6092c0b08059016a1abc3cb8731018a02dc325839124aa0dc418e83232449495606280c30ab2156c92a527f8056076293ec36d24f717bc2fc817308e11d6618e83270eb20dba93cc0d702650a6e10a8a7e852b0a6c14a90b2a4ef442476c52758412001c09951dda3ba3b541f28edaa4e71aac05a5271a30e3aea937d251048a39fa936c64b07ce0fac75d926ba2123ae2128d26b04a2094c734526b9cf2093c76051afa35e3b62934c4bb1d2d498e8ad81e51c350a662cd926285270a6414990b2a4cf166c60d52658592166c25d8c1aa4c70ef40048134a4c3166c73f47938f5a1e4c2f1525f8dbe1d9c363810898e707b46394e2f82e638ba639c16f0186192c2fd85ef0bf238748f58173056239a473a8c7324be48f6325923d05b60b7c60f4c7382e639d48fd80c323d639a42fd85ef056205bc70e808302c2031405b80590c96498472d8211041a00ac10983c91ce212ec5c082791cbe033c12282709703192c5c08c7305c22f5a930c1731cea030c8f58e6902de387432585ef0bf20b240be8bd724bf12ec8c18e70a4bb07d472f525b85920b9a92cc2130062024a92bce8922b6396292ac5c11d3d494e32585ef0bf2021404391831d05494612582411d1d493e06280c307ca0fa47688ee1249b15bc2e052498b363b628fdc64b23f5490e1298e88a47f028411d517d87de45f291ec64b176e0b745b6523b8f121c5291cce8f052e381a716c0d702c602141648297026638b48e286d4a46f48bc5ef51a1801a02d48d0867ea4671acc10186e58ece1b928adc19f22b548961e48e96a3c3059404191e0a447070c0e2920d833e08e28fbc2551cb51cde38c8736a3e30224115820ca3c30b9c09987170ece1b628e6d1e1016908b6025822d033e07028dec6ad016945d673d82c91d1d45860468a44a2b70234114820e9d7b09e411c4e4780b2032c7234df5821a37d2723c09300e638d634c86a29c5b035c07f4de98592080a6f2c063095535c612c82f493ff05bc8b2801b004e022c2fd85ef233e35c415849bd848e18dc4de89ff1bca37a2700c1ed1cbd37a604586570bf617bc0b79165028a006c8d682b1148a08e46b8c2570192076c378c5bd0de127fe4de8637011605bc8b28145004e2f024dec63703e635c47009227048e17ec2f78145028637a40868e43137a06144ff82b11c8e48f46dd8d631c7927fe8cf82a31c7a07a471a49bd8c6e489c71c89d5137a48944ff4d718c6e091c6b881c11bcb17ec2f78027033a46341584de384da0c026b8c08b0c96004c0b781408d0f16f43434d6384ae09ea5e6c2dd05f92f0632b823d04762a5612a82108e1317dc2f385528d7f1eb4384463797821afc6f28a950c6e267a5e0c6bf1bca18dc7108bc103ea35fa5e0c11f1c4518de35f8de50bde17e431b8061008601e403a8121074211b231bcd7f0c6e48dc31b86bf1bca091c2fd85ef056207cc70d804f033a29b613c81c08c6f18dc8cf8a6d00d6042c71280592472095c13d821323e637fc0b485ef0bf202dc0b991bd1c5e387c8df824b08e2091c148864b221238ac1f380b50d5a1abc3d387970dc61b0c1028007021129b635f8de5048e17ec2f78e251782048c15546a78dca1d9c35346378d7e37942f385ef0ca618dc711888982360b1235fc2470522038c444810b1c460acc09281291bfe35fc716805b006629b4712923902d247c435f87a50d2a07d4710825704f60e6403980cb1b6e08c46b14a6d8546467c4454a4ba33e3882444c889149526963ce871e911322244d289d491132224525ca6d1afd22265e68889134a27fe3208a4b13e627fc16e920c979b22247118a6d1afe07bc0f28e211c3a46e47128dff021a2f0652589f305ba27fa536c06113c7477c03a48899c46222470d831303e23882444c9e31afe22247114a45834a097410848899112439a4f1c2471c460ad44d28a490b0e07d40f981ed148a388470d8e1d03aa09e444481c0934b04346ff488b9c3a07a4710488981c6195c32a804b02bd1d661c58e2685e7095c0ec42e38ca21e6c3d687aa848f0b8c4d2824705e62224917923b0cae1d646f2816f22ca05146f180271b660a5c6fa8deb0626076412e8df113c637b23acc2f3048e2224917923b111605bc8b28145004e004c0c280750eb229b41898d93021a382a536ca6d1afa07d47034a6d8cae043414b8d751b1e361c0ec825d1b16278e11c821714d9222e179824705c22694917923b0caa179c2fc8e23030a278c694888b08a5278e12382f3245e48ec17081850eb2039c5b1488b89220b02172c5ef0bf211c2171c247245e48ec0c282e30c962ecc5e689a5048e0bcc444922f24760b946f2816f22ca009c0c48df5177a0c4c27b8df11bf6) (q (ReplayFast.packedGroup 6 0x4a3a2cccee1049a192c8848ed107da023c02c80b50d561e9434f8b891d3a461c1f885991bb92e26325910917123b8476883ed049a016405a86af0f2e1cc46b98ee11da20fb402c8e750ac60dd245ec29304123a1c0478a451cea22f49274b898c964424768838b21923b2a45ec06d04aa1652104c13105263b8403685f70bde3b6410480cf01963a746ee919f01123afc7608e870b360b2445e8b8904ae03241f98ed10ae6156c6184b899dc239d42ae85f70bde2e22760c25523e1082609882931db2082475f8ec1033739d40cd8dc69d830a4c5f4d24f00da09645f482f4841304c41498ee107d2020c02c816504a602d435687a70da61b8c10491611d0e166c1649274841304c41498ee107d2020c0b2805904a602d435687a70dc639d47608e870b360b240ca82089d830a4c73a81311dc20fa4041816500b2094c05a8ec1249f07a474e4ec1811a1aac3d2869f0526020c12a91f1041a49646ee4599842e16626b9c06d0e2b095c2ca4599a50e0a522cac3f124f10a4e325829322120b9225cca931d8112d61f883c8852b00c404b429389760a4c14a8ebb04c6096494142958976493c7418293047e04c476d8d73096a12e48be81670106016432082c90cd230e42ca859924e2095c74b80cf016a1ac43c4871505d20a5494c5271826212ec76d8669249e3a0c1648e7124e20a5c94c527185b217ec2f782b116f1493e098917d0106059c149823f00b212ec12a8e97019e02e45228e711db6097c75d86690aba1ace05a86b30ece1e2c2dd4293826212ec76d84b5097245f40b3808300da01649388e83049a4a4494e8ebb249e02d435686b10f4e1e243718715253e0a4a927c0cf249d4a7674182c90cd2232c46380c8a52304c425d8edb24e23a0c126917d02ce020c02c9291016a033c74b919f1d760b2433483f31d9a1bc42ad8c34a52304c425d92711d0601b494e8ebb05ea4a44738929fa33e371a94ec6b30ece1e2c76d824d22fa19a41f98ecd1db6156c2dd5271897649c2149c06d1ce20a4c75d929105e90a4e7388195049a35cc0b380830c820b24334820304120ba42d58599052549c60469270a52307a475583051d2d49c652282111ce2067c0f28e509d6f023c1fe864b1d6d3b160f48e74826304c42e381f51d392fa61828eb082632fa406380b9097604c4325929122120f141ea8411081e49c41c883971d894a6e06780cb1b854a5673d81e91cb54a46132825b25073a5c93ec1e91ce149e63258ec6a4e32fd427b8beaa4db44641829178a49f467c74b5195811a084400e8dd1811a0322103c00906dd04c60988207017e099c6e88ebe840f081c75f919b1d61081e1648dd11d0e007400c8210826304c40418059040e2fa411f825b04ce09849388e7f24da3a3c0658031042e47340494be987ee01b43258be91d8f023c75bc3c9003e03225f4c5c7097607d474b42078976192c1648be9003a006400f80bf018208441034dd180da0b24743808d04c2486a5f4c4bb00da0b245f49293011a09846398ecd1b970fcc0644c73811a0984108802b0c960ff41e44be9859212ec098808300da0164325836d07d60fdc3b18e8324f2023c1e280cb006203241e58095047e47321dbc245076d1d8e1fb85f70bde02345228261033315e42e0406d82de066406780cb00da38846db91870b8e4a0a036c1990196033c63980c50186192c0b8817324fa374476390db0ec601b475f8ed91dc20b24933406d8ec63b1c0cc80cb018a49f46e881710c96372c60d8c1f00da19a4948406d9b9605840b78c7322c246fc76381710ec6030c0628199019e49f486d929b0daa1e5c3618e1701ae3b540b980590c9617bc2fc846b02020e7c0368be89b9705cc2f785f908d605c406180c518e60664067927d21b61d8c1648ec10196374475d859b1b963ae4763864b073e1494655841507be0e5c75b4763818603146398199019e49f486d91611d1205c473f81731d0e19a470280d71d023b1c055816100b2192c2f785f908d613fc1cf8763195e1e5c0369194a1b749342e38e949d8f05cc2f785f908d649f40b980c518e6066406780cb249e45ec0b892951ba2436c76c86691bae3b348b0929305920e7c2928bf5082a0f7c1cb8ec6a1b749f40b98c730332033c065924f22f645849498171252a0b242fc84bb0b363b4486d819902e6032c6ee80c5073e14945f8841507be0e5c765528fa30e3772938cebf1b9612ec93852799d0e370425d9269a30e3a0a927c5c71b863a748c39268876f171c73d419998e605bc06280c30c9649f40cc8e29221249349414199a4fa06640b78c7322c246fc0b080c5018601641db817102e64a5c92780b50d5a1e9c369813524f24a3a94dce171d82035c93fc2c9027149e609a813701ae0b24706400b80160ef2924c66924911ad635a80b4876f49f40cc816f18e645848df8161018a030c05e80b700b2192c0b88173252a4a5c949924f059202d435686b10f4e1e243698715076e49fc88492792533385425d8e10a2f73b8425d917aa4ff458494982c90c963b5476884bb0cd23b3417483c9052249fa94bd2970496093475c924d1d814a5e8b08e7f1d024934921528da4864a32927c64b0b8e45f4768924f24ed45ee325917aa52b192c75c8ebf221212ec75d5293a41612ec74352918b363aea947c0d71c094a3673f824d1d81) (ReplayFast.packedGroup 6 0x2c080864b041245f42cc86ab07da0fa4868864b235d1aae744808d148a464a2ccd1c71d3d0826005806d0b3239fc355920b075a0f9c1048e868d570fac90e8e868b330f8c35542078d5639ea005c1f5001504de0418136801704040058207076f371c7004207801604041fb8267040e436c700420780da099c1fb85c105f217dc2f7836d0af20a8c746400b820204c404180591d1e05947378e9f04a602d435686af0d621e9c3cb87890da61b8c39c86c30eca081c74a8be9076e45840058e7a876f3a3c74f81650262397c55f928b1d39081e0808e8f02ca020c02c8e6f1d3e094c05a86af0f2e1cc435687a70e7204c4036864b12d6458473d820705320e3c2cc83b71d3525ae74f896b07ea2e22737c1011d1e05941fb8e6f22c2099486d8e7b0722081a737c10107ee3a3c0b28131010601b402c88bd016a1ab43d386d30d5645d409b4d3d85920a5c5b64be98c9646d255fc45f17d125ae1b685ef0bee15f43258e8f1cbe3a7c74e86690ac63502103c08300b2040492880b50d5e1e5c39886ad0f4e1b4c0fc813122ea081a14cce8f0e2a3a7a080c13100da192c135829900c6458412b810107c62afc86d8d3d097203244b585b712b534f68be8131243a475255fc25706da16542e391dc820304048cf819ba43a2afa080d19f03360a6412b916100c609ac098808300da016469e90db252e02d435787970d861d8c0808e4d1ae51d8e25c85950ec60322726c64b1c9935ce3258e891cfe19a44b580c89a7b0fd41fb82930d3e30c438a91d498630fcc75c47158c960b243348c1e8d3f0fdc1f98ed485270fcc740419b80da0db4149869f0b8e489493c819a8d3f0a4c34f922507ea066a34fc36d0bde17e473742938532095c8b08131010601b402c864b1a7a171c94680b50d5a1abc3d387970e721cc461882931d82166428487150d3e39cc19183bd1ae50a4e04180590532458412b8d3d0b8e4a3405a8063026201b432582931c9b0b2445780c89a7b0a648b0808300b234f41fb928d016a39341fa8ebe9c9b1ab43d3873907ee0a648b083f50b3134f614c825722c204c4041806d00b20fdc94680b50d5a1e9c39c8e4d186339fc25c8595077a3aea3b1cd3d1d75040612b916100c604c4036864b23aa040438a8c310592306c457859b0ec63b32618c059186147563258ed11d0e3b8488482c924ce3b62760c6af0f2e1cc435687a70e721b4c14c91610262020c03680590b321c541b7869f001249fa2ccc13101063b8474385991db20ef619183bc9cdf100c238469f8d5e1e5c39891610d3e3a0a726c08300b202d435687a70da604c473782938d621e243b2813125160a4a55fc16502ce3afa14cc2990db7096403682f5060a07b47334299826201b432586db05320f8c2e3922b157e49aa14cc6db0532259e90e8ebe85331b6c098808300da0164325816712ce171c12884b9016a1ab43d386d30e722afc75c806522123aec69e80c904aa0a6473f4d3d8c960234930895a957f12e4734864b0bee17bc1b685630afa254c4ab8d3d1832032412a8e7f04ea07fc55f49678db639a4041805907e20fcc1fb8ebb1d72094425c83230ac602d435787970e620e441b846db826201b436d921d07c6192c2e3917d1dc20fb41f4927725211b6e90e813100da192c36d85c71c9a39d473c8669183e259c4b580c9059247da726c1650106016436d85c704a202d435887890eca04c432591d522123b0472682c91836492460f4e4d80ca01b4726816502624a2a8eac13100da192c2fb85ef0afa4a44943856312a630646a082c90cd239366e88e868db70fdc12886db07e6393236dc1650106016405a86b10f121d9409885f70bde0db42be928f02ca020c02c80b50d5e1e5c36d80c7017604c43258ec10ac630646a082c905c219a474391d503a53b060b2808300b202d435687a70da604c4760529f8e5e4a763d38738878b023c1e24207840e04e2948c64b1da23b543348c1f12ce0b247408dd184aa3742947ce75251639e2943c6ad0f4e1b4c0b2813101063b061498e6f859204da726c1310c963b447378ed50cd2307c1648e8122b607947264dbd9cb63b046de419986da17dc2f78198a4f3192c28492758bde17e4938c51708d92e261f6836d0c9601b4284805917120c74191925923d239cc1ba52598c96495e04783c8a2f345e40644b8987da192c036850900b20dbc1bb838f0ac62e22927c5b517fd493614b859b16e947c60318257019146561328eb69dbf023c32583fb00da142420883c49daf1b0c3cb86d502653a16132924c8203016476a8e1708be035c08081111dbd39ce1c785171dad35ce03680590c960fd4284836f06ee0e3c2ac85c10a2e3b7a618ce811c0a035c22f810102223a1234fd16106460fd403680590c9614241b7838f0d3d2fa602c92391d36381c08881069713145c739476387fe0322098d21d02610ede1fa85170a110a4e744808d148a39e40f2925684130594041805908061d8c8b08265249a3a0410482930e621e5c35783b701691d8e03684030b8e1aac94a420984121d8c740420986da0f9410448bd848a093c72f46ab84c24652149c64b00da100c284805905260c8c1bb836f0ab20e3c2e082610d3f145c742429386da08263b18e82826304c41498209117a166475f819b97d2066a2ccc69f010605942cc469f8196)))) (q (q (ReplayFast.packedGroup 6 0x81c6e3400b81b201b417a800b137a1a7c70f8241040207ec71084b524da09e440544b58bde17e420184b4853303640cc806d04c6018c02c864b0d8a022c0a0921301a203241f186af016a021404382988d5f0364036826305f20a8c14880590d5e1e5c36187311bea03fa398c0d900da098c8c446dba33e0362362c0d9033216de036826305f20a8c0058e228973033c06c800b1495066600589bd033203641db825f04ce259c54992950b3649f21dbd1eb01b1094644581998db60366005806d0c960664712808b028200a41db800b03323834712864b011601b40a080d91bee0434068801b004e094460d89bd010e07b473491611cfe1b142cd84b904ca1cc42db816b21a23afa2dbc0590b6e02d2398c3e307ca3a1475c45b780b21abc3cb86c31ade03fa0ccc25100da192c0cc91091702458436291950b6e04c41fd8de08b6f192c884808f001601b42f785f90e6216dc71447318c964424047806d0bde17e42db800b00b238848df8e31019e0fb405a86af0f2e1cc41f8875924b12e0612881990c964424047806d0bde17e444585b7828200a41e483fb08e1066600589bd033216dc8b08d73033216dc8b0869f0c96022c036814101b203441288c1b248601645c08e111bf23a0c0868085183202d48be9208983301648cb4b81833216dc8b0869f0c96022c036814101b203441288c1b248601640438c19016a0f9c1f48b809833002c4de9161133e016435787970d8630c42cd8c1898631abc3cb86c300b24a146fe4c19a50a37b24cfcc311c2d259e74b8e7b0b363a7a0ccc00b00da0fdc0cc85b700c609947428e29011603222dbc64b12ce4874128925d04a2222c045806d1836192c0a080d1117a07a41288e972472381c2db80870d0506661fb806d0c96267c04581410036066413280c883330fdc1b6899f1bc2094460d819904c230649414de180da192c2f785f9026249c42844c1b828a4a6a60cc32307ca021c45e864b011601b40a080d901a2016405a86ad0d5e1e9c3cb867f0d864a5460c8e03250a37aa60cc64b011601b40a080d901a201640ca800d006607a46f8499f84a2002c4cf4967a1a204c2445c00b11151b16928926f1cf512d6200847085270c8c8d14251801626f4036864b0b8e094471284b90116050401482930b360ede25a8eba852709441db82551cfd09462e3806d052609448b0825712ce306a128c293001601b43258c1904a2023c88483c91c5200a40a042519832171c1288293001626f403680590c963784045814112ce034406c825522e638042cd8e711c2237e40ca8297021a041436287890dba15740e94e019d0638140b4864b011601b40a080d901a2002c4de8059010e0fa42cd8e5b1bda3814086829701fe1b143c486b1016a032c0a28dc09bc3002c0368e290d3e01946e84c198526192c03691b90a120db493a49678c96259a34fc00b25010a4e00589bd00da031c60c91611bc20a4c34f4de1818e03042e391611836192c05d806d0282009c0ed85f70bde0db42b94dbd810a1a0a60dc00b137a01b471885952441306600583f5018e02ec4de806d0c96306434f8c1b0282009c10882938526166c2ca83f31d99306e1f98e289833031c0368595001604c42e38251018e02ec4de806d0c9617ec2f78dbd02820ac401380d101b2084460d80cb171230642cd81451bad2e262f785f706da15f47438be9171136f600589bd1c623874931922098370f8c00589bd00b236f404280b50d5e1e5c3618de10b3639c47088c1b1bf1378602c8e171bfa306c73c4dbd87c6031c05d805900ce0a6472d8e05010e0a5c05a91c3240935ce0b48e171c2230c62cd8e0498370a5c9014c19828a37825f4ce890ac6396a5c4ce891cb638143348297179129161278e5a92cf022c0a08763803603222ccc72d0d290ede005806d0c96389473f82098116082214cc00b00da192c7158e830413473c0a0413182d205b470a406f9d06456c728400b80da002c067806f02624a6c04483b7040f099c1fb919b22f104c68cf806f8016033c0988207041201bc90e82991d3901be0418131001602ac104820712ce12e4036859904ae018c3b18c310b2a3aec1de873b0f2e1cc4191805900de0dba4b3c209059201b409885990c9622bc8f883f307ea0b922ccc59903da39a22ccc20903f204c4103864b0b320db44b3871521a247524b3c20722e51aae392872306011666325813104120b2410385f70bde15f460c82070c9604c460d8c1f0b6a39e42fd85ef03a20ac45b642098016033c104929b1cf602245228e00841301b40988207243a0824031916104ae3a1c6b983f305c9082600580cb03da36f2103c00b019e04c4036864b07ee171c103929b1d1e022416488ab019209947004101a3561cba005c101001608243558a931b8e16640f491fc8d570824005810100da019c325826705f23adc35582a321a247042db46aba43a16dc0f491fb1ce916de74b83e71d39082600581310c960824355917d12ce0b2460d8c1f0b6e2e068688ee092cf002c355917d12cd1aae104800b07c601b435580631d0a099475b8b811d720f9475d4b8187c601b40988e4c8d57192c8688b811d8a1aaa5c0c00b0d5607a48fd4abf842e29da355c1010016192c3558be907ce434474e496b85621ce691e8b808d57002c08083e507d63a5c76f8e9c8413) (ReplayFast.packedGroup 6 0x1bc8b080630cae17ec2f785c70b2e1abc25586370476010403a812505563ad40c081fb1d55060603780630b8e458435785fb0bde195c25586370476010403a81250556095c0ef8079011206048f8837b0c8118de12b80630bf617bc13d869f062618da357d16104a3002c3258daf21a20942255c4b909551a7e189825700c617ec2f780750556060417981df00461bc48f846418bde17e4093846c8c6f005415582f28b6f00ac1b444ab80c617ec2f782ab0955165e03791610016362c8ef800b22c2362c0318075024a39f227ec3a908d913ee1be846c897b02d435887890eca13f21e4c4011d09036604690b080df01bc06c8e1d03d63882137c0472195036606c806f04de39a2172c2610b810a6e030804500f109be0f58e8e81b3192c86880d884070b9416e8ba283f70b242cb4103897a12dc85940d9820601bc00580d91b463b6c76c866903f60a6c75541fb8016368c13784b91d5503660fd800b01b2080c6d58eb1053701840468125097216dc03a40d980de0362128c00b1b16436438a8daa83f701bc00586570ca60c6c1288da31ce23a5c25c81fa84df394474b86571d0608d4164829a84a3194c03786570636040c005864b04a213ec1378d871cea018425d866912ca46041e4426f89f609bc02e83c90d5e08b48fc43c987d209bc04688bd02ca020c32b83c9017e18dc09284b9047a083c00a80748c6f002c86c8dab240202d435887890eca4a2a27dc26f001636bc25c84fa84df02340058d8f024a12e413785b7802a01045e0820e84df002c8858d8e84a3194c03786570636040c2fd85ef04de0ac4357825089f739e40f18e588793023432b91a70419080e2fd85ef0c8107ee0f18e50820701bc0fd808d04c208440cf801d002a17dc2f783b5018a17040818203058d040e2ac818d003a005445e8165001617dc2f78d8f1cbe381c91c805d01ae074c2bc86df07421d9c03b86c70216040a1dac08d04c2084400e921a858f002c8fc8d8684df01bc13785b70d8509be32b82390bf617bc158800b0c96362c73d8e5b1d0e381425d8297058e299c25c8dba840715e41d0807883f701bc45e81650106002c0fd8da31ce23a0c02e81950592080c02090e71d55080e7418e970cae192c11c8dd7042e033453b820314fe1b8c3d386ad016a13ec90441fb80de192c86880d98d3e1b0c2db81fb008218dc36182c90c96434445e8165010612ec73a805d01b21e9c3568713076a02d4137864b21a205941e443b5808243b432590d11dba19542f385f907ca0ed41d78ed118020e841ef91031d96115c6fd8439181d036604180d883f7192c86881fa8b6f0b2403788bd02ca020c32b864b04721b142db8217019a29dc4038a7b09760ed473a80b5032a48ca362c00b0c96436455f8d748d870b2432590d10016195c2fc8d8f1d3a018425d82c7115e049425c82351c7a29dc10c8dc30082028c0a88077219643b43828df11d223a6c21c8c068d3f192c8688e8709761a7c16346af8082439a34fc00b1b16477c87346678d6202d21e4c3c924b5190625d896a8c6f439c16340d98da6054406c8dfa8b6f195c11c864b1b86377425d8a771b760b1c25cc04521cd0b1e32b85fb0bde194c154831b0e71036606a813280df002c2f785f901b202dc061806f1afe171c0cc8211002a38bc27a8299a1da11aa037c06f09720b1a037c5fb0bde171c14c8e710562384414b806f1db617dc2f782c916f22dd42da857516e50a6606c81730531165e2cd9236896b017471642998bf617bc15885c7058e0db406c80c3016e17dc14c8211005609442ba90cc84a3002c3258d871afa36bc86c8dab052e094214cc299059212d42cb42999d12396c70282970531165e3258b7516da166c8bd406f83ce01ba172c64b16ea2db41d98b68858f49ec06cc0d9011a0954108801d1b960364046825504220074172824187ea03220cdd1cd012d036606c819b1c4a05a46ff40d9a37e171c0cc8241058e036425cc00b1b2e01941d091df00f10ede09289e281b317ec2f782b101b20b241db8e711c223b6c02e819501ae0a5c5bc8b750b6a497c0e943b78bf617bc15882c9076e165c73c859b245e12e4733459785920a5c4cf8e0b245e12e61898bde896b0f248ea87390e2a0c4c75a43c989764a6414b8e74876f0b244358b75133e035c76b8108858f17bc00585f9058e365c0308ea323be01d4095846c858f17bc2e385f70afa09040cc85fb05620b241638e711c223b6c8f4829716e50b1e12085c703320b242fd85ef05620b9416383f500c2192c2f785f90a1211b424c849500f90b1e0058d871afa49346d742418b8e06642fd85ef0562192c73f8e831cb63814744829704820db486882998c963a1c94982518cd22eda120ce891ada192c2fb85ef0c823a042be8be916e62ec45e48bc7058e12f425b86670b2e164c85941fb8bf617bc158800b0c96361c6be8d9721b234f20ccd2550c6d036606c824b049239a206cca451cfd01b675584bb1d61002e06c92110332036436d8dc700da07ec045826300c60324201800b1c0e05ac74e41fb81b216dc0ccc0d900da192c0cc808f04a2050401483c9018e47aa005c0d900da002c0fd86db232a371a0fdc00b011e01b43258251028200a41e480c7076d002e06c800b0972467c60d400b81b20664036826322c20a64005808b0db6)) (q (ReplayFast.packedGroup 6 0x109426540ff82d20a5c07f4d8b884a138428084ca9b0f055c3324d83875201f22b5c5650ad6180a198c331065e180a6bfc32b06c535f60ac8157174535e61f983829aeb10742284d7384b20c2c13d4d6f883212fa6b6c245044534f687b828c986314640c5430f861e199260dce350129306618282ee981f09ec5f4c0c708292f7e2948414978f13bc3324bc1859205940994bb796ea09ea5d1c5c90cc92e2612c817904812a560bc8a949703123c382c41d0e092df618f836e96eb0b5c11d4b698e860f4255fc4df0ca12a5613390ea812700c4065809295270a041654a778dbe44ac1654a6b874e01ea525c6f50e3a0bf2006d1ff21fe0032522c3f3082908ce119866486130c2416249ff864a0d8a4f1c02b06c926f621c80ea8b731d4c2dc47b38f661ada4cfc01d038125ae14882ee92cf178c379496582c6035c8ff48bd86a2444a445d0f9077521ae1a88807a176444a3dcc3df01451a9e1928366840b0b5c11c409381261a9c10247b58ca21c8c17f432b86560ca430147b3a37647fa3d8c119242d1ebe3b7850c8e8b1d1439847ad88320ce421d46dd8dba43fc08442af8c5a0ac2153c2a70bea0aba3d5c03101251e9e06b81088f4b190c8b44077808601da234c46908d51e7e0428de88f2f13d492943bd810e0ef2103c171040d1e561f391d28f23190c8f2478f8102391a3c6c06522b91e2e30790f08f13183c883478580ca372a14ac08105291dfe00590d88ef3190c89d45a58c9643d2039c05900e5168e32285a48b4319142d0459f8c8a168a2cec6450b3d1536322859c8987191c26144bf8c8e12fa1ddc6090a9904ce0418132812f020404b409b8102026a102c085040904d604181348273020c09c437380be0dca1b8c05f06e1024e040809286ef021c1dd436f80be0dba1bac05f06ed074e02f837480bb01740e9410980b60422082c05b0209041e02d810681ff016c07f43b9810e0ee204ac081012902660408098851b1834146428b8c1a0a2a147c60d051d10fe305843e8887182c22144418c16110221ec60b08790a2630682888cd7190c33542cb8c920b2a262c6470989130632384c085a3192416842cf8c920b3a166c649059910ee305843a8cdb190c33646718c8619c20ccc60f03311dde3cf87948e071e7c38146cd8f3e1b323b8c79f0eed1c5e3d687168dd31eb437446818f2e1a0235dc7970d751c963d292728e471c9439147118e4a1c4237ec7250df91bbe39286ee8edf1dc43b7475f8ee21d7a3a7c7710e9d1d163b887448ecf1e3c3c247438f1e1d0a3b2c78f0ef1178e3dc85e28eb31ee43bf47198e321e323aac7190ea91cae38c872a8ea71d9c3c5473f8f121d9239cc7890ea519fe3d3867e8e531e9c39446518f6a1942398c7b30ca11c5e3d586508e2b1ec432846858f5e19422f1c7910bc50036342800c8d031a04006467f8cfe0032173c2c902ca092c173471384be0842376c0d700b646ca371c04122150bce03182f28dbf1834916468f8c4a1a3a36dc08d22190f0604783c08147022405145538c22154a0ecc06303b10f0e04783c2878f023c1e341e180c607820eec06303b9076e03181da83bf018c0ef4211811a0842105c08d04150836046820c841f023410744538c26114a266c64b0999133e32584ce89a3192c26844cb8c96132a1c1c065070501f6030807c8aaf18442ab45558c22155222cc61308b11156309845488a3184c22844578c26115a31cc60f0c7118f6307863c8c77183c31d46d3875a01ba368c08d15291b1600591d08d87188c8a146b1808e438a357c00b1b5d1ab60058daa8d43002c6d3469f8016368a320c00b1b3d18de0058d9a8bcf002c6c745978016362a2a8c00b1b0d12ae0058d82876f002c6be437b801635e214cc00b1ae909be0058d7e84a3002c6cb42458df2080e3c786ec83370b4c11a4199893643c20c0c509084a13420a0c7670e2d02d632d8663063501e638c873e80eb0114885406fa33e00ba036c7a50da100be03a8eab005e01d4751402f805e17bc036806f0c96022c0b78141002617e4868829880eb01b4017808b0016192c0b781410036004c8728da31b2e01be0438143028a002c3258d8f1afa48046ba8d79048a016c0b4803700de024c35087a70d5a02d41f390d11b5501be0058213042e489c6c5406d80da018c017808b0c9605bc0a0802713fe0bca036c02f0116192c0b78141004e2a54325802f011605bc0a08013003617ec2f782b1001601b40c08d9680db192c045816f0282004c00d8027028a04bc12386550bce17dc2f7819b03f601e403a818500de171c86890d3074215441f08575033207140368bc11ca23b6c6eb91e9043229aa037c06f1c1507ee0058d92833743940058da31b16166c2e38dae80ef018432a85e70bf201dc13780f9075211420cccb891d0101b639c899f076601b414b8e5b0b3639e2037c2971ccd01b61018b7c805f01bc8b0806d1c5606641e48e2900be0f940fd8e211c4a388c0058d7f22c2387c12591bf00c6049425c80751c3600bc0208047042a36dc7138dff019a0f340b4819a83f701b403791610b8e0662036c06d1d4601b4037800b1b2e018c1db418180ea0494751406d80de018c0fd8181076e17ec2f782ab0e724874036418183f601bc0c080630cae194c1db831a83f701bc8b08251079217bc2fc921e8303) (q (ReplayFast.packedGroup 6 0x20927f2c089011a08e27f1c4a108a13f663b286f89d7b0b4c75e4fb784fe0a2a77fc0e302bd37c6850859108e611dc44f8587115222ec6f5c41d127718a427d49278b5622fa1d8c4e91bd50ebe1d783b12341045608a916891f306d441ad0f70dbd20be3cd86f50dbd1fce0da81b710a51f9605c80b7011e0be401742e38c0e1f9443d893b05c64312367c5ab124d045605c808f0112004404680230c1e19dc15c910b03b20b541898307031200bc4178115106a1fcc0e088030d9e21740ff866509e6139c421884b07663f3c10f90728d9f023436747f3860e0c4c16a808d1be1045604782b905aa0c1c0178189062619dc307912902291f861d9854c8d9f3edc36782c9206a3cdc0f490408d9f40f48018297205d0456044802100220234011808b01f2057c26984f309ce08e40e08115126e1fb440c80e7036a3f647ef82971fc5045613f81150fae22a445880e7051640648b5411584fe004488588f90df61f84367874f0fe624ec40d80e7083206d408a843d02223f6247cd235051223e407381b50f9123e60da88168fc3191c30686fd11f21f8407389191dfe205a3f0c6fd0c8e1f843e48eff8b62194247cc6fb0e9e0044885808f011223e43f287e10f9210640da84411fca0f347ce48f98df61d3c367811522d6205c03881b511f23f6424d8efea2d711e47fec419087920be04480210022022c43887d1105e22041408ffd05161bec3a7916b01f221ec0af847909b6139c21e841910fd45ae047802f0c1e44a27fec0890116038c073815f09e221ea7f7c08f0116138c8b54eff9ffa044414b8fee822b045477f82971df13ff677f81111ff945d621e91738516406637e87509f6f0224046808b1f6e406410b901aa2d7107c2685169830a0b028aec089011a08ea8a8c0110046070289dcd93047544de3b3870ca21b14d43015107847643d60088023038937de6fb859c9d7b02240468ebc9f5f19247d750f18b5622320e3c359038d43ae1409126a1cb023c04590e3884a134271ac03100e638d414a50db923e11dc48c50d9926e11dc4a750d38c360a0c16d9136a19b0b7c46550cb8eee1ef270bce170d0942c673c843a8c77189424f86770c7540b612e81a503b5405612b8ee0a00301340514fff8c8616ac2da916a9f5f16ac0ff87a923ea0b2a0d5c1ab035a180a770c19d03b53b7e16b80a29dbb0c4c13d4edb8786495c2728e009db318743364ed782e2032276ac17301913b46022807a8f6f1edc3cc4ecd8a5e0eea765cfaf02223e62762c2bb0c753b06032846e9d7f013c07c413382c6035c0994ebb84b209ea75cc76f0e6126f601e89bc9d6f023412f80c89b0f05646c346b9872a10e435c80729d6b034c06b8f9a8d731ae40754eb180b64662755c05300593a7e29d862b0c053a761f6855b06e13a461fc8e909d3705d412f82ee9d2f136c286876b0e920e242214e95891a12541b14e7da2361c7a6f8c235047212e40ac8145046609bc2cb82c904a1265617090a1214e1bda4c7c1d120ad25fe33b866492e313a4332495589d2114249fc627121319cc31c44ad895a24244ca86731cf9215e88983370875208622887fb8bfa444a256c82112aa24244ca84ad12e225fc23984d51212265470d849f10ae1fea256c909132a20844aa8473095a128c3fd893f09ae386c42bc0e710ad25fe248893e9173107c22848219042139c3258e949043020c0438081010a0b5c410885711720a04168870d04061d9c6f88225036206ec4bf8553131e14ac2cf4e9592122654744c60f1d113a4619683829d1f028411e4e8d851a0dae2ef83ba86c30d8400b836a9d1319cc3324e85809a0f6c740c32706c539fe88e85f10aa539f6484878b132939ee13f86fd051139e63a787309ceb13dc8a84e5b89c6107c2294909921216344bf4dcb8b4e372a6f5c41d091a114a6f4c2dd059d24266f5890893370d6422b49099bd224244cd86171cb625c424091248b4316ac3d487590b4137ee31684709bd3266c30b8dfb1cb625c46f4899b0c2e449423b893f1ce70d4c738c41d08a9396e2098e5a9cdf09fc16f829e9cb7266c30b89091cb64492734c7150ece167a72fc5fd0aa6444c029832906c5396e6f4847308f624fc2748e59883a114a6f5c79b0d7e37aa6f4c0e310ae22e46f48e518e16393688d92349c8f19e43324e3d8c5a0aaa6f4c083010a37a23a0c7590e8138be19b84509c5b18b4249846a9c4f0d4c8894e258a7200b2711c4f108a1130e27b84c29c431d3c3d091249c37020c0438db708321d6c70bc74b087938562f082d09c2316ac2cf4e0d8c2e4492705c25f05e9381e33d86648f3b1dac3b687490f3a10f42e991249c0b03dc22b4e038a7214dc0164e01884a13326f5c083010a37aa6ffc275019136de26b8db69bfb269417f417f82fe03226fdc473224937e607984529bef1d9c38a4df585b20bfa6f8c5ab131d173e32885cf224937b63d4828123ea0b426f5c8b91bd3215c6f0c28105a1377625291429b97021c0428dba9b8f0b8c8924dc38eb61e748924dbb8a5e167a6dbc419098936be12f92289b57004c0e04da789ca1342174c2c905d1368e02781c49b3f368c0b18d9e9b47368c7ff816b2059368e0b4816502da40026cfc16702ca40526cdc1730481365e02d8795220204226c9c6110389166601a838b06e216640394d8f8a0a) (ReplayFast.packedGroup 6 0x143474b9297038e3e462d9806500c6156c2bb85911325071e1c286ad0a1a01840e392710962112c7c386ad0a1a3e427c3c3891f0d3e4630985c3251619920e3c3850182018400d800f003a369479d8f97082a3afc1c485c309de3e1433282d7038d3a5e94b8fed070a1434060806300c2048c7ca8f4d082a0e242af83cb1f0a0f547c8926d13263a5c947835912794a5e1c280611fda3dc40318f43003e003c1c4855f1ed611341b39275252b3a5c49e52919fda14341c2838d0712079c94852938a6a154a948c06300c23d347a192711e8d4a3e2c2858b12f94a362fe85f108d94a2e16a82c4a5130b4c7035285890211d44a1927d8c52448a7f6cfed24fa0e1435680c1017a01941c88399072e4a147679097082a046c943ca6d03160f7470352858d5a1434032927102463b0c258844b24de29b47034fed87223fb2941c6f5051d49b619183e5018202f42ac8509096649b41ba4fed80ca15ee03181ed1fd915de2bd85f10aed4a062778e58a4df02f4937527f87223fd293ec39124f7019493cc06303da416a93bc6110cc9266e20e84ef133549d63149220a4e7185c335527182461134258526f8252062a936d29f077149ae16e9152a4cf46ac09a526386460ee2930c0bd0036458a356c0c1017a018432585090d59497e3cd86f5051149760dc86dea4b719ec88b5255817a042c0c552538ce6464a928c4d50f49493634a92498e5a0dba922c627056a37c2921c0e7088544863129120a47348e47604599863e16624b3c967051148f67ec8288a4731894919500ba472448c80552398fde1f6c89184750fc548ce06080bd00ca1f14284450d8a1a46563129142a2ab1894891c065083a11b2805d00b08fa11e447f500b9272120c47b4f4f8cee06623e2c42508d91436286810b09361f145368f4e8dbb1b7402e4ff18036003c07c4f4f818202f428484610c1e242431a864b0182448c20a47c589221f12536c0bd05aa062a3e2c62512121434312806508e217f403185790f8a042c05e806500c2062c18382b503da3e34536855f110929b60308f1b052e3df23e2c10b00c6018400d800f1e9e402c08680f91fe1143624f850d0f5e46543e787ef100211cc3ec82df0ef21efc248876f245e1f8a3d7c0bf017a018c15386271be20bd2286c7ef100211cc007801d0c6a18cc3d781b10a1a1f3c15a87d9038a1f1491087f90c3a1bdc3dd86f5246514364008291057629b430f860f00c60184007801d038a070491082d30ff207442a8866509a614343b490a5248a19aa536c29114d91ebe40086330c6a11cc3d7915506261f628aac26b1002019403185c70af61fe430e87c50fa61bda3efc2df0ef21f4e17e87bd8e461f023d7c7cb0f5e1f6415a87cf04fe187c3e987790f761ef437a870322aa0a223e9c2e10fa51ebe3f787af0f8b0b743e947af80ca018c3d782fd0e36429437b86710c3a16cc2bd87f88f5f09b43e282d70b9608f42d980a10ce21f7c3df84dd0f5d48de27983629e6707ac79952338f961b7c3e9522f89b61432916c4e70cc948ae80c9234a45344cc21d4a6d801e007453682baa44b07a40f2903ea4430194031921f8a6a15e289dc661227506be2fe8601035d487618f838706dd485e020807a94d7011c535520ba1f60e0a904c401070548161ed83270781480e06a8134a3fb069c0ec51fb897604e28fcc16d04a64a223d3c1630f4d47de21383330c0547a6124805ca3cb05a40844d8f89ca0efc6c749e18eb21bca4efc9e10afe277a8efc5b107a1477620e91d58c5a180a8e9c04300f53a3619e8e8d087e17742f083bb1fb20a2a746c74d0ea21d9437e8e8ca3a3174c2ea9174a39f05c475b44358bba10d41dd51cd8a6a444a740c5532226014c74051c78c5a119a8e1c4d509ee12fa8e0c2d7014208e28dfc34706ae00b2113c5af036e09b411351b985be0bfa8dac60d106946ce7a190590716416a8d7d04b20ba166c83151a78a6a465e1be8578a1673af417150778c4637c633b8638924f1a143e8d11b05110b8e1719197118a181c438880b124e06244588df10fa21e6c38b89418c8a22fa3e8c4db09aa22a47f788ae85c7062417181150fca023c046919710521f447f78963128224b483b89a2928313bc4a046218c4214c485947d185c6465c4bc87d1128e20a44d189ad2347136c305919985060b847d75197822a465633b91938c4a18e28c0c49b0c7d45f6047808b12e7139c2674881817221ee01181d88fa30b8c08a889103121f4443f880589ce43923e8c6770d1e201443d82d5110219dc05d863b0c7e1f4424d897321e313cc20a49738c16135487886490112022c0af80e31cf245aa3e4c4970c7d0b8e08a87e50f920b8c8be81850312023c046918109e6139c48f894f12e641de0ff83b320ed46263a7843aa3030b5404480210022022c07c815e85c71f243f282e322fb13c44a0c2d520790b8e17184d309b61354872893685c7142c0c2864905c611dc8be42e385c616ac4a0517d900645f2367c5b10d9d45f630386490f421cc485090f08f9320143e488170c36062440d847709b645ee89291798f42200e3b785148f932014044808b0f9213c48bc47c989e21f24303808901160b540c4815f1036038c86288030f361bd491a517985aa03cc0af503d8c26381a81ac28b205f1bf43d19124a0071e7428748258b52))))) (q (q (q (ReplayFast.packedGroup 6 0x11dc3fe846f09ea143204bc157038e025c1c88061071a3c6204bc061038e0edc04b8157070a0e446bd851e838f071c28d4ef38a4212c2778c4f108ad3bb626b84190875071e1c281c7012e49c493d851e9d7310ec3a4876b0a2925ae33590a7224924e675c85148f6717ac2f284708a3b07042aa451b82ae3bc428d851c8dab13cc1f0451d80c601841c48f4703d63d8a28dcef1038e025c0ab83850182146c28e90f08a37018428d9275174649d4030851b05ae24e228dc3891b3113ae3a4843a838f055c1c881c68623019423780c1017a396c28441c7838e0e340ab41c780c236943508097070a4a2c0e3867b0622146a0e3c3850182071c0ab86d5251610541e5806101a602fc2758ef3006e1ecc36091e70136025410980cd04f63d9a3d9c06100c63d3405f80bd01fe04144b58f7a89d701846d286a1070a13ac7cb46d580c236943508097070a02f408586d52516062a36ac3170622062428dc0c10da90e2e30082b0812f071c03080970716146c086810f1ee1146e1c5815700c23c3c1c790108717025c085806103f6055c1c287b31e1e38241c5851b201d1ece0e38097021a41ac0308097038e04346c8810b03f60e1428dc0c1017a14949438414812f055c03080971de23daa04bc1c700c23bc478780d300c63d0c6c881fb02ae0e142758eed006e1ecc1e583d507ba3dbc19180970d823c0c0b18f25028e4a5a04bc08100c601847a180bf00ae00748f3867f0a36063c7a98f350416084c1148097019a3d7a781cef100c2071c2938f0e8f67071c07183850182007c00787b289d7030400783df082a3b7c33c84eb0cc93bc61c881568a4f034c8ff422f82d647fa0abc15700ca49e40ab81c700ca08bc2938ef107324202778c52702ae0e64032806303d241ba5efc3d52192267e72d83628f6710541d883628a4f0e14293927b00ca0184320851e8a4f055c03280610c820e14778851f212d1486278929a8a3f030409485250f6508be778806500c2190407183850182007c0078f030a3e425c20a8bdf06c60d9429084530bfa154c117899e8a3f0c4c937851f0a4d3c0e279806500c219045d182d7017e3b72293c31300ca018432080bf24de149c33282d71db93bc61c2806524f60e5c76145238a3a148a536c065001e00746c98e4a933f003c4cf4939817e0c3c13d415780ca01840e381571ed9146e04281950cfd055e032806102ae3e2c6ce8641070a0304094851b0f6749bc53683170dab42e420a451b80ca01840ab85251f15055e1c28157085e007c007806500c210e47c08363079611ec23a8f15021e034c07180bf09e61b5477880370a363ca40af816305ae47fc36091e7012a033449c451b88e601840328d9d0c82051c332928f00ca01847c6851b247225d236ac385003e003c1ef836282af01840328f15021e038c36a87b31de2055c0a28f2882af038c36a806100ca3c5408780d302c647fc360918b23561ecc77880c101d604d401e8f81240a3e2425d81571f193c062788e5882af01840328d9d0c82030405e815902ae199428d85088f6701840328f1501a6498479481630f661aea49ccedd1ec91b5623980651cb611bc27a85010a1a24e424089428d7700dc075457b8d761b52275c01f001e13a427541c780ca018494881c70af649b47828f011e060184032864102463fc4225925b24813c06031806107123c047a3812303d63d8c2e38ff11f0e12447c8529f89de4a6e20e8456a4db15ec0e3906b80ca01847b58f6c9fdb01940318f098c5215e2291c5230cc93c16030801b001e184c7f68d768af70e5c2bd4ef589e6115a74ac62908e115ee03281c70722018c0f6906a838f4a440e38385003e003c0608e950829071e78492910036003c93681c6862b1d2421f41c7838e15ec1c88ef4861f0c541874ef580c20f2c1f5806300ae3be41ea8f050646157c3ca872f253a0ee425984bb24c23bd294cc2d724ed48de032896d8bfa17c4238457b9e124a444b6806100ca15ec7814f0980ca018491b8f08a4ff1bf41475237870a49fc91b8061038e0e4477e8061003e003c1b183d51ede0f2c93d832300c2018c7a183eb03f6015c2af87950e5e4a741dc84bb1e4a053494bcba303d63d7a93fc06125220194226927f1df948de1c2801f001e4a442249236a52b18042fa8470a523071c947c4f51d8149c606080bf003e49648cdd19b005d425e1cb8399212d13ae2758362838f071c938928b8a323b02942c41d12a949ee00f800f0c2618441b352758182018400f92590d3f1b4c34f4ffd89ae3ff2938c525038d40be817923492db11344b6526d889a3fb609180f892db048c7f841c7838e25b27b5c3891ed53e5e1c48f849f2b13bc6ba4f09a4f63db2783c0c108293a5e3cd8749088525b628689750b0a25b24cdc625092e19d488e496d8b1625bc356d27512d9071e030850b1fda143474b81c71e123c1c35680611e0e018c77c8f0900ca3c0c1c2801f001e124c23083890abe3c041b3922125291ab61c280c1082a0f2c03084b109de266c20e845707aa3c1403080631df20194781926d0abe4a3c4c941c79d2e142c356850d1fda0e140328061038e36747b68f8b024612c4225925b05893a5e285850d1fda030405e806500c60184239848108ea4a144a1899308de448c284862d1cb6223c0e381d11e91071e1c692911fda) (ReplayFast.packedGroup 6 0x4eae30684dd24c14ea62428481225e283a9d3d3a70b5216ac55553a795ba16c467e44a789e203cc25384588fa71f4c33653a5836a0a229d1c4f1272310749c853a1825e131295dd2bb0dd54e7e32186471a894e760488efea73706d498b530b8c364c2a9ccc64726954e5e26d84d51a114e5619383c6a59f10749674ce189ba135467053878b5e4e1a9b7c1bb26dd4e4e24886c2a59f12449675391892211429c7c6730b7e15dc9c6c2570b954e2e9c584d909aa33b29c5cd3109ba338a9c4cbb518e20b7c6a3538783762b429c2cd3909aa35329c1cb2709b22cf29c0c071022d4dee9bd84d509ba33929bfcbb909aa2eba9bec6071b8d4dee67784d91a65313e6278c5109b231aa627c4d509ba313a9bcd11522494dbe342828da2361dc4146936f07754dde0718fb6a6eb18646aa53738c2e186467d5337a66e38a29b8c6291e054d0e2d39342a6df0cdc0718456a6db014c027845695a31834568536b85be431a9b4c26d218d45fe2da8d6322fe3b629b3cd0d09b2336a9b2c3f107894d8e55784d515614d860da8222a6bf16fc0bf535d84d60c029adcd6322fe4d328c4c5af0e2d1dee8c4877aa6b3135c26f8cde887b039c21e535789ae136c69753558f764d329a9c4d709be33929a8c05306cd4d3e30c930aa69b16d430e866aa69710642f1534989ae136c59e4cdd89ae137c26d8cdca68f135c26d8d32a68b039c8e853438b562a1a9a0c5f50bfe15ca493c60d124d110e8b98442a67f0054179533d8aee14f417944338c8a182c2a687830ece446c3bb871508660a2a99dc47716954ce62ab855306ba389299bcfd9051d4cd6321861726154cce3918de2a66314ac997c1b10aa54cb624f878aa29f453c2e5532b9d22119a8e3c59115fd443621291c6a16318b488645e38c1642c2218c52f0c8a182c13f861f262e1be437987650bc610c471453298376497e92f90a0a64f378c73e828ea64b18b4235532396ca16d45ae53218c520df42334b0b96162c4298fc51d26194c762549142a63711dc985531983764c5e13f8288a4ff49fc32853158e2a1d9c6b1531383624a4a73dc5a72625147601580170a39358e29885b50a99295e2d585a914ad33ce6b185ca95a339ec3284aa995a216bc2d68aa895a32b442d88cf2a62716ac2d48aa48a3b0ccc193851ca6233f64146526d88ee47468e8926c961716d4585530f8b52169c67a530d87e20f0a220c6fb0dfa1d3c32885d908814c2e3068dc69cf339e42215309865a0fe41e1525f84fe497a983c535260b18a43015283a5064492981c08f213e11442298327260303c401652ff880e495a702c4ef06b6381297ec2d312fd38be2398e2ea5f7181c3048b56a5f30b6c6fe52f7812e245297ac09712214bce04b88cca5e30b7c6fe490d812e2432977c6070c1a217a976c027005208440639256a597030c06292caa5d7458c77f52e982ea0bd2973c66f229137860978de0a5cb00a400b80f8a5c73afc8b1815ea5c309fc14652df81ce0a2a318c0e70c6136ee2d38dbaa5bb0b1471f52db8bc20a2296cc61f05be19b296bc17b01914b56071812f02bd4b4e1999256a5a318a42be52cf8c4a119a895d12b152543ae324860d21d51c3e3878db687fb0ff413092caa59b495c1998327222506b60d6819f0aa54b2e108802b24ad370e30b84771b864ae2964d12d0cd94b1e1a891cca4db44943cd86f50e9249b2962c5e108794b0e1fe91f724ad4b0629a92bca57f39e422052bd8c4615ca95dd11b051d4a0e941879aa57310648e152b78852180a3a3c4190e8e36da95ac47308dd1d1e3a3843aa56717f423852b1885237ea957c42901c14ab602981c4a557005c0e252a98bca1992953c01d017e08424bfc60f12fd4a96061818aa547378489586de8f6f1edc89245a38a6216d42d152a185ba30b26fecdfd21414a6e303860b16714a5e0b780c89cd319147345291812e20ea947c47508ee32fa945c47508ee3322943c33d1c5149e62219019051d49d604b88f6a4e30e7c2bb526f984616d4614526d887a17841454ded8c9237b2930c6432483185c6e351fb88ea11dc58f51dd8c8619145b1516b88ee11e44eb49958c3e26526cbc16b1b2d0ba612582e89e8f169c7a346bb81aa1aea805c4732015420626b916a9fc7059c8fd4ecd8c264772718c2591dad130e26a84c28f3f092c3cf43bd87ca0ef23cac05f0f291e3e018878e9c5713a47f14d7b82ee35ea188c3b1062138a62d38ecc9c3f0b7c3bc4e1b89ae386a14ac0cb0529169600585a49c3b020c32580871c56442471480851c3e458470e8c731c6217dc2f79080a3d702fc00f864b0182495c03191eb005d431630390c4a2ab12448aa47c98cea1f22412c5b1104925063248940a40b010486f463b857218ea8f4c48f1ae942e604180851bc1425e2018261019142062b1857d095941be3218714a0d7190c3238968a01f183432487149fe306ec1124f97833a07627c8c49d08dd3e2e12b81de9f0f009c00981c49ef706740ee4f6f8bfe15e27b6c60105593dae18987ee9ecf0c7c1b94f6388063d4e0bc85089e9b06548f44f47867e3b32792c4e908a53c6631585350ae53c5631682ac9e0b107c2664f038c060cac723c53d0059132606f84c922c535ee1fd84c70a111fbe0c5827b0a3f13b416b8e468a3718a42b941c784ae076a0abc7ef00ca)) (q (ReplayFast.packedGroup 6 0x192426e85a91b8d535e89794d5809a0284937c3630a6e154a585cb0b161930969378c24a49f493c60054d3986e16d46194cdb89b6137466d474d8b521d32a68c1ef03c63d0aa67c1ad042153366cd846e92f725244d4847712f5532e3168429050e180aa62cc890b12312a335c66d298a19aaa64c4f1213e00b40788452a97b11d45f9549d99a2527463d509da13a33342c48d68a13b4f9484e8eed0b0e350284ec7510e9e1bf43d0909d297716445904e97a24a3a5c9f253dba97a52ec9ed54c79ec60abaa61d4c31821531696c82dd16de13dc5b646718ce23b6469f84f71aa5530e601833917e550d66138c1d09ee50d2a60cb39254630429eccc3b25462d926f6c60d1bd92eae9ec8baaa97f11dc5b553cda79a3124633847518f54f369e6847b08ee3102a5ecccd1a5611d46ad54bb88f611dc65c54b5991e312c23d8c68a93b52d4a4e4f5fa0a648947af54b997aa0b845bf54b785be0b745bb54b598e213dc63d4bd397ae13645e94bb5976a2e845d58b99282a2efaa59c2dd113552c6062818aa95f13c40948452a95b05c417a54aba6ce414c0f68f5ea953057c75f811d02bd529e27384ca866b109c19a54a58dbe0b7489554a397a22f5c5e9941517a92de698b8b7892df161c4b754a1a8063a2427383c0a93f0744888549d98b231c46339415189112fe27b84bea9372c1c57f8b0516022c0c27b9414a9331864644549783a2354aa4ac0bd05ea0a9aa19c42d09994d9e0f581f51e854d4e9a9936693832a7c243912f13812a4658e8487286526d64da847b08fe26ca4daca91090e26d2512ca2508f611fc5074a259942121c51249678c36259aa49cc5d08f630faa48c6290ae9203e04b880ea91f0b14156548d8a5e1532a45c4d91b8d522612c82f6a90f0b7c17e543189ae50c2a42c2bb0c71520e00880f9276d52062768e88a8ff479c04c547d8f7a19b2a3dc623263951e6a3c84d709b23362a3ccd0b09be338a202c405019151d62788452a6ab1c5c9aa4a21890a2882985c27f28ea4c2a988c1bb262238a2a0dc4f72229478606a91e0a307506c8c1547588e651d4229536f8c124dbaa3bc4d919d542a632284d9215151d60719126a8e718a43018e478a76391aa37c5af28dd51863049460a8e32754717d12f166d1ede30b87b692cf06ec2d7860912ce105c0dd861b04fe0a2437c86fd0eca1e8c1dd8e2f224948f691e8e28a8df18240dd8685288b1dc488d828f0512038c2ef944508ad51b62478e58886310c4568477784fe187c3bb546b884a369aa34c6e90e39519e2d785a715b9519627b8a30a8c711dc26d86090b9e152c9cc54618376173aa2fc5af0b4e2ad2a2ec0e328a5516e339944892cf09fc4b35347a68e345aa2cc0e328af13c4a2952df84fe4b7aa2ac4db09aa3432a29c4911cb151460dc8a62a89f14b43c950af836a09b4857544d8ce6188ca25c2b70c715126312849122394b1623c80e70d0a449c3a592c4a88f126c31e5445866e0eeaa21c4db26c5510670f912d262d4aee297859c844b06ec95d8224a87f0894377877ca87b136c26a8d04a877136c26a8c98965f136c26a8b2ea8730bfca1bce7d051550d6a0984c09fb33f641dd5433a25e2752a18c33d273139ee2579142955339ec55450f98c8a182c87c8f46a85f11ac23683ff0a1150b613291fca85709fc8b9542981ce110aa13d11300a60702853d125214e19b2a12c4831945508e0628414a84311f458b52e78c0e498225fc4d525ce12faa0fd3330ca150763398198a8370fec1e25419884e180aa0bd18b0e5d505619c847522663bb2a09c75b0e963bb2a08c5e12749503e026815ea2e7039c8b99080a81b139c744540b8672178aa04d1bf2225501e029916fa2de0d8aa02c19d0af1500e2798e889647137426d8b22a803190c3228d6aa7ff1c5c3dd8670a7fb109430153fb87f60f0a939c53524e54fe60739080a32f18a48cb53f78a364fd613281d8a7e711fc9a2527386fa146a66ec5b309ea49ca668ccdd19a11d3620c83b308ea0ce421d83d10e861d32710c61b1c423bb29ded3bd0b6216a455a53bd99ae16ac5504a5794ae4ef452f44c1883213029f8ca9f0b0a2b6a9f7c01500560d8a9f6c339198d334666884dd09aa333a668ccd109b2340a858c61121614e7e322939e8b9f173c37e82890bb617546e353eba7d616a42d58aa2a7d733ac2d88ac8a7cb161c9f253e999a216a468953dda7ba4f229f3c47708f611fc50453e58b22327a9f1c53903814f86027815ea7bf13cc00b809f06ba4bfa9eec47908fa32da9edcd17090232929eccbbf08ea2e629ebc27f0c360a72698c4db09ae34c29e6d3cd18bd4f5691b8552a7a7135c2d59398a7a309b417e53cf963e16245ae51fba3f62c7c5a78475167147ee9e791fb09022c4a9e7cb1708f62cc29e6c48118794f2e5d2847b172531ae26d84d718d54f2651d8a1108ea289a9e3c0970fb51d1e26b8746a78b135468553c38c2e186c30c8bc8a7832d8c27b8b42a77f13c4079900102bd4ef62d88b28a777137426a8b24a77302dc0c553b7811602240af51278c1a449a2e7c7a30b9d4ed626e84d517394bfe97f83e08417095410550a98f521d5c85453b38dfa137432851df86b233fe19383c28e8b1d148ef4adf95be16a42d58aac95bf2b7c2d88cfea763121424093afa25e284a9d6d1470cd5) (q (ReplayFast.packedGroup 6 0x1abc8b185e704a21b1428483ed1c3a48040988270843319ec30882d509e21994325818502fa01f410c85e7242200bc14cc3f10a3a495a10cc277233e165401741558cf60b54091861104320554332864b053209e48d48239005e4b2c976818525c50a660c2817d0962289403a86a10bce0a64a6882171d8f165c602c19f041d289632585ef0bf209dc8cf802f22123b1c1fd846682ab086416a812309e6055413c81bd096b536411c415589e619ec1198185043201d40a4815509e6139c269831306164e7c51282fb09692896a6893c927ce289460244b5a2b612c425a8291205506862ff81a1284d40ae81590791ff254e484444b59bca3dc4815905f20f23fe48449011021a12d2512c607036209ac51293bd03fe42b2602cc05181151560ba9162a44b0dec6d5d42322c50dee0138daa843f014c88942198cf60b540918611173a0dec3328185096201f435082990956534410f82190bce165c13b820ca30f0c9c016437b830a13cc27384b10aa6397c2f890d106f5307e6028beb08f63022602c47728a9081e69582071ab52ece0e88d10973b09e411e478d973a16a45d942079ad63334680874d1a8d06b618381fa824706b433d861105aa048c2788665240a07ec183867b0c220b542788665230e00ba091c1ad0246081c2798557009a49ba1bdca4508cd08b656581b5169d081e33d82d5240a184433285f703f6155474291e0824706b416a8611024613b429482072a35048e02581ad0cf6048c10384f306c600ac59681c0840f19ec10387b8824708b40d6867b05aa481430891cd06f605740a586650bf217bc0fd8597024612c475f80290f1a11b2091c64b0bde17e4137810b0566048c7bd83b70aa212d4a17846b02f209421bdc1ad0cf648141bd84f32a7a2cb613c82328f5b1bd43a487ad0dbe489459d8b2106722cb23d6cc13183e2fd43d68c0486f708b4025867b05aa1844332864b03f6165c1bd81c101424d948f0c307005d0dee1bd82fb033a1544124954104de061418382c104a20a448f055418056009c3259163231a0314a9fd259005d54f602580a2a7972d145608c1d2a12350a9c4d3cb0902544a5dad49d19a24e2416f8bbf09ee2ed2407c80f27a24bcaa9dc68d05114a6e306929aaa73092c8f05537836a40eaa9acf151c7a54ce13181daa3c30b248f0553184ce170244dc89b101d54be1ff8382aa5b03b4070552b97ba16145e8551da9de2a02a8bc13b01c153d6a7a8ae0835b54740259517035a0704a94c5392225543ea878ab6aa4f2d045a74e6f8c3e39ba5e7cc3b05b62f3a5b6c2dd05fd130616f866916da2dac2608b6eaa4b4f4473e86deaa471e6c3d186f50e460bf4a9186df04da29faa91c26d14c5545e0d6861105ae545c294951b8bee444aa8bc0a12a36545c0d691cd2a4335e4a8fc5f10bfa535c238551d835a155a87dc4e721f5546e0d69112a127424c3349094a1f710b409f90fb2a334fec26850fb89ce529c26683c3027e43eaa8bc1ad2a2b14dc88953c1827a13325a0d3c109ee16d45a05513971e2e4c23b8b98a9cb161c2c88c44a96f161c54c4233a9ca172a0d6c0890c2206b494994b709da19e43dc82310466172c8f586f126bd081e74280890c2208c411985cb040e00baa7cd39f119a3294a7c8ccaaa1f319c6088d27167254260ff94a4aa0b185c7068799214a19b416c82b12a0a5422a86c62908d952de3dc950f06b206b494981bd2a1a52daa88c62b29be180aa5bc415018e0fcc2bb8f1903b12e2ea5b8b8aaa1f1ee40d686290a6a01340508363064a15cca86c5bd0829542e16e8b66aa13185c892896b0f361e6427a8749214a539c33694b91dda541e2c88c3eaa0b185c892896b0f3213d485294e70cd5540e36f91c6aa0316442c38bee97c700cc0394b1196221b7c5f154ff994a332c6638cb91642136c32285ab269e3332912cb3b1dda2d1a89ec1b525450b3e16e93d1227a0b3a7afcf5f1e6a489481950afa9ea34046478b651a8e183485754fd883e529a7ffc47525163ffc66254bda79a0b7448694bd184d51562408be68ea3178c21d85ab0ea22d8461b86fd268f06d436f490d98ce0b7460848cda8aa4d1a44dd27525ee4bbc04b88cd1136241c47f890d09b653ee16e8ffea9f316ac2f154f795f607fc5b054f59ad607fc61d41ad835a1ee2a77c59129dd53ce31692b6a9e32a74a77c58915b14fc69f88ae0a9db181c9e18dc6a9bf0a14a6f549580c602fca4a47b9809a1ee2a75ca9d159611d455b54e98c5a50bc23680c5070527064e08ae0a9cf1094a5354d1936a4f227afd4d11ebd06b60d68e8523bf0fc48ef54e587ee1052a71c363064a37eaa6fc2870059535e1fa8414835b06b411881bd01420b5c30894d729be44bc1629205082a031c0ed94aaa9c309940ed54d78c220b5c0d6823129be06f40508e5f29ad537e33c85290b96456401754dda9ba28142428c9aa9bb11fc23b8a08a14f185c85354d7809a0d8c1929205082a031c1fa81db1bf6526615e94aa92d7185c4b54c5b98b6526464754d58a72154a0d6c2d7240a1844a6b81ad0a521c2616281fa835b535427882d70c2206b43848ba2a9b7137428a542582e6062a0d6c0a105ae08d40d694d897172f841708b8aa7bb120c52653c9a7ba4f24a128d14a9b32fa41084c8d8b0e241a62dcc8f17c6316c63e8c8d0c0e) (ReplayFast.packedGroup 6 0x4e9c321938b0e8a0b744b6871d0e361c5c85285cd0c1a19c45a086f68e8b190c61b8afb1806307430681b50766358a336c13d026238343cc90a5144a52dca68931f29fa13d44b5915305ba181c3218c24843b190c09e813102aa0cdc3c094f1274e1d44336841f043a0b744b6871d0e361afc85291df29fa134427a812f0e8908b61168d7a8e8b0b342ea86f6843b309c57d8c030e8a183426e83ad0e2e0874a7e466da74e190c9c5889b05ba25b438e871b0e2e42942e6860d0cda549c37b489b986e309c6018c1d07661d123c0c13d06be0d34321813102aa181c70687990f4642943918781113628947f7841f29fa134427a813f12d6454c016853916160b74a5b8c25a49e30942d884dd24812c2e4b58e0d0f361bd4585952b265e1b7a512ce0d0f461c8c51294b712da54025e5c215152529be32e8c0f046528963038c4f296e498447cc5b10b56315a44dd1df02791d1657d8c030c1a16c426e87448ea32c3c5f08a8d18f63164677860d0dbe16c49d944338f361bd4537429983f22a4a134c629256d087627a9148827b04f494d9401043a35ac5b28ae11a56356c61d85ab09b623e210ec299027a500409892f50c2208748e69293066e0d740d8837b03420704011843304d22892219ca7d151a2984167c2dd050254ea10ec299027a500497a813102aa048ca78821d0aae0f840d883ad08650876a00929b066e08741168cef059e136c71285e10ea108761a5835d066e500494d86112a1e28942198e97075a35ec10e84db0a9e07043a88023082e529c27a826d0fbe4b8c44d85ab179510ce94d950f086635ec26d8d6315f62d74a7d8b609ac73bfc2d587a90d0a1d6488d8d630dbe30ca77fcc3705ba5492167c1b51671087694d950f1d2e35ec26d821d0ea2105c2f08da7051204bc57d94f7059d3a5e6458b0f17c231ec2d586df09b643da712c1b515f62d8416e8fae843b1bf437a86510e3a087416c93d09af7309c5a795091aad08762d58b61186e529416e821d1f8d10ce6458b0f190e2f842d582810c3a14c42da843299df06d45874a25aa1e34c43a88419279631c214cc13d280204c494d93a7101e19443778299191e2d9457094f504da4d8214cce5f053204c409e902b144a336ea6b94a6944b50049d3929b101e1c5c38e949d144a53c44b6c2dd27a1226e94d86510dde1a1488d950f0446178c96d94f6901f203c68a84dd19b1203e26d84df19d90b3e95182cf161d1e0697980972966203a21fccdb1a2e137c67743bf811e461a09ec1550246184409e92f7087e4734949902b066e0d741bd81a1077e45b4335878112da105c212889a92db0704011837b26e1226e2c894f88f03195c01786a1231a52a2335c591153d0efe949902b239a0d740e0802303420dec97b83be887f04f49cc4299853214749fd866a827b04c409e91cd252614d4815835d034207040ce843f292216cc19b86292a0910fe949902b239a0d740e08023003a06841bd83bf8c220a64134c64b29fd04f60988e0d0f32429430b878102aa048c44d843f027a13d44b586f70b660b642e5865d07ea0efc20a83e106ba25b460281c1004606741348d9a92db0f841a585530bfa1344872813f26710efe047851d27f635ec1ea815f0aae444c027837b1c4904f621f94e70f0210fc3358155240245f4098889b1c1a1e6c37a851d1d220efca619339180a10946fd896d0b6604f24b6ce0d0f32429485392d927e119ae72f931f294d10fe30b8e97080e43f40aa81230f020a6430b8e9707c20cdc0988e0d0f361d249f28eed080e43548b693df0f3242944b6855306f606840e0819d087e16cca98866b2a0d10fe9f28e0d0f361d242e5865d293237ec3168417056210fca2a8efea5d719742e54e978f020554091823319a21974a118e970aae444c1bd853922c64f840e04e97866e443c9758e96a96f53bca5b52e38c964b8a09ed17d084a38046fd813d05e23dec13480c8a98b0b741664b118bce48440174a859506136c5424aef9112057a335c2af0cd529fe5888a7f05b61b7c5774a6f94de1b7c529548789b6137462653f185ba5472708c0b904f52de605f827a95fb0f0c29b8e808f034fc4a8d939902624fc40aa81230f0209ec12b80b91d760f841ae834b113653141358e0d0f461c8c17e948705ba5474a6f82ae94c704fc6d34781aa721e0489286190b22331a3c0d539075a4fc43cd86f50f022de40d88a630dbe30d42c28bf494c72bf45af8b6314c614c40ff8e10aa7304c4a6293f11d7609ac70687a30e462de480a81a1290e0bf416e82af2a3b161c5b94b7987aa155a53fcafd14fe06d45bc54c5a7e25314a8dd1cd252614d41ae81c1033a540e2e39490a9ff10949b854c582625314a68c1311c1a1e6c37a94c3aa5654749a391c6a867540ca9554278c222e8a9f8c131181d4e669f8859129fd4b8ea6f91d4a40304fca1951d784aa08328eac42523a9133e0c084cea2b714741e150ad818e09ea0aac65b09da13cc0aa8232a0574734a03929298e7011c86f4a25a74e3044a619399183916569f2847708f6161c65942719c1a4f943cd87990e92429477692d90b222e4210cc0c304f5055609884ed09e6303a098c1890cf60b5417d81230c22055427886650c9608641098279173a46a411c81bf037a00bc8b0821118e64bb486f83ad22124b2c1f891d7047e)))) (q (q (ReplayFast.packedGroup 6 0x1e6c37a94330cde427413882dd09811e0615e8aef0ce21e04045806529bd1e0633886010c311d461e2802e8653061c19491130a6e5482338c2bd0f022bba194c123027a0ca416b89b5037a18442a78e8129b208e414d869f1745186615e862d025211b2194c329026213b427384d3027a0b5c09189c1036206fc0de86190ea212d414d90150ce2444c522951e8ce3397c33882f112aa0b7c9f849c1827a0b5c09189b5a9aa08b24aad05703da3da2194c3292a2a25523d6d4230a1118669ed87ad0f3644949b98619213a4fb49f2495582620ca415e9113111313b427385fd025253a23c0d2e9055d1d469e6949b1c1a1e6c37a86df17b22f5c27b94a28dd308ec11e855504ea14e410845858c5a5062194c131057a13b42c28017065219c6a6b94e28b0b04f416b81230b0917365988eed167916161b18015037e08b611d823d04ea08420aad413257104f62c291cd045a4a4c029813d02aa04c4308837b0382068400e802308e61734540422d8b0a47349498535027a04c402981b1280e07040ce841123f64f349ed8671297a543ca75878108ea08b2338d1fb279a4f6ca488617183e16cc2d0c2dd25921b7a2c2c585082219c409885a11a022b842d88a248b4318442c281550ea204c42d086718b0a1044098813d0ce218442c2815508e622240a98e588ce304c43388585027a52d4585931f1b162b7c30393530e2e1c740c3830104da26d2338c585082218440988155027a11cc2c2867111125394a5b9501030e054c03e845906be11cc0c3815316da0b14792871d0bfa1ba437a85530362070436f819d14ae2a449b3889b83fe088a444c5290b9a17e44aa47518c9614a40a3c1470a0119c62c28a7b0ce114062808e008ce3161409e81310ce252dc0c393e52a0211fc23d82dd0866271a338c6430c0e524c53f88f90ce21a14a8091c70e37446c9a3467189ae13646264585827a11cc0aa85850e364f6c1ac867108b2356c66680f327b91c6e2c2813d08e6055438d813102aa04f42c28751279a47eca5e94eb0f0208b423a81b52a1d1e062198bf28ea311cc2ca871b86b235d22c2c13d0b0a4f6c4e0889b0ce34ec42c88cb88b0b04c409e847302aa161433888b9279a1654a758889045919c62c2864b0c8604c409e84730c2219c497a93a70ea253c411688891fde107c1a6835f299214e43c082dd12da154c8ef871b034653f4852861509ea1bda444d1fb2536203ca5e866d1ffe3042338c585026204f423985951fde396c1a6835f01e619c423985f10a72402ca64467188e6396c079807b058a154c0e0819d181e52aa2c2c131027a11cc0aa86711aea1612338c671026229ba338c131027a05542c2835f069a11cc444808b0ce217f42f8853908a65324079900a911311cc9df94b1070643f42374671a44a154a2e6c5f908a631cc44481fa8b0b4f342ca867129e104f609e84110b0a4a4c8e680530a6a184409e940706f607040d0801d004606742e68657150310749b845cd8a5217bc378935f0ae9161609e8411027a17345858adf02624c7c5128d8b0b0928966478ae116ca30eca7a826d036a35b49a3458595021614a5d8a2509b22a222c2ccfb0b0a325a544cd410b0a32ba512c60714492a063038aad15b62b0c30c948a8b434e9c2d094f08b9b04c409e931f0b9a4e9ca788d8b0b4127860ff93470e8b27842ce45a18b421d1416e8433168a2d745958b61076645fa3a2cc1d180613643a245a18c86322c5878c8717c2316463881ff0c1a16d41d984d90b411736098813d0cf24c7ca5b8d8b1c1a1e8c39185cd1c1a1e6c37a860711f249845e99347160a13645804a7f950216145444a7ba63e362a336c2dd086519ae90885e68b9b540416e90a7248e0bf228ec281298910ce0da9524843b085417e413d826204f421991cd043a4bdc94981b106be0d64308837b0342070401185cd0a3a42bc570451d95be181c9bd85cf297510ce10e92f7027a055409184330cd60f84047851d25fe107c22b8e0501e219b2335cb0b15be19ac5a08ae08cd72b7c3358a7b083e115c889855701ee4f8a219c21d161604c409e92f702aa0d642198adf14fe2d066ad8b651a0230ec30681b509ba20d253fc35918b62b7c1af834d0c2229ec3258fef083e477c268813f005a14e42a981b103461854892879b2a461bd43168a7e961719243228c3894f7181c9cf937b1b8e18645af8a25836a173a44dcd5b16ca340461d860d036a16c426e8649106910ce3358ae0843b04f40988611043a4734949833706b20d7c0d8837b0342070400e802308661736325841f26e110ce3218433274e1d449e5938b144a226c6bd82dd12da13dc38e871b0e2e42942e686f6944b4e9c5308add155629f480783b316d110ce3218e0d0c2e1e8c3918433144a25b43038a731b8e29465288c1509b22fea539c5b10b563002528c4d509ba2fe2512ce0d0f3242943cd86f5144a0b7436f915314ba13dc52d4a2594f629cc5288a790b524eaa219ce0d0f36181c3218c4f086623e438b421d827a05540988123043a0d641f0808f0a3a4bfc20f84571c0a03c407990df058a19b400e806316f207047af466daa5200b210ec643027a04c40aa821d0cda53c49d38751045a19c420f845701c61e0416e896d0e3a1c6c37a90a5246a2d745b093231db11e0657d8c030c1a1374a0f4671845a) (ReplayFast.packedGroup 6 0x207627185e50be647ac26e857f1312190c98585b125122072441c57f1105210635680c1017a215442084931d82142445c884fa5220d4c2bf884e908320b43e58485218a4a442478b811d82210427a84dd222924f626d847726f120c606080bd10623b046128508906318a431686251062264c499c85f1286006c00792f5093a1ff407c80e7111e26a405f80bd00ca018c46082f9246a0b843798feb1ff642942b18ed8906318a43168625017e02f40318933105a219442a9291093a0be441882e10582263a499c6ad08e618b404b893310ea21e424e84db268a1f3a499c61508e61ab4892879b012e1894977862904fe24f461289330c8e30e424e88f701261064a27890298731e6c3a48c3912924fe44004c3989aa506a499c61508e644943cd86f5012e24cc47d849d0fd2039c91a88aa984b0b542f291eb09ce381a49ec473224a1e6c37a8097127a241c24e92df0ff125d6247912292df17fc2f882ac91ff126c76046ad8d5a25d404b941d11fd1ab6356896e981f19ec13c85ca8d5b16343564c018c5604c42ff82b097f30d4c8e64bd7835608425e9c56f29c10ba60b282e88dab028436a4bcf8b4e52325dac5a72575140627085009757139c9004b0b8c862c2a45cc4e311712de630692fa96d3442401746218c8a18821d7c087075d2d7e30491889683182c73c427384e60322582c25b1da92c06a1b8b6c95fb12740964aef9ff23dc4086901095b713dc3bc4ac3808e01ea556c089011e0f82548c08b011e1342544d4df29e52a06a8b942e94ff180471e4a7b870216f428d4a6f84ca172a512c5f30bea03824e0d3bb270526d629b834d22251ba626b84df123919c693785568c3331142da8c468adb17fc2f882aa896b15b4301420782f20bd209ec3f1082904c6315857882474e245d54093827a0b5c09881230126081c1ac86710dd20a6c0fd82d706b21ba40de81bf0daa023c278861122262e8c2fe85370472115c9539300840f024c10391cd069a04f416b81230c22186409884b5111352c420a44b5a25e024a103c093027a0b5c09881230c2212d437481bf0ce2081c294818700f607ea338c4f1058a03cc0948458840f081c09e812305ae12d437481bd0262024c2ca81bf09e2427c22b80f12a2a00b225ac093027a0b5c0918611069a12d430cc5290c9646b41e3c3c7005d12d604984f1027a0b5c0988123096a19c400d80bd292a0b1457780f322c6107c30c4671826204f416b80930b2a048c278834d09820d7c84f802d01e2057c30c8be925d2076c1534619a95e0b1225ac131027a0b5c0498595057a081c25a459589e24edc07993b8896b04f409182d7098231cc0fd84b509e2184409e82d7069a0d7c09184c1005a03c40af816f026209d489787ee898314e40de8552840f4bd404b8c8c812704f416b812301264a4c29a81bd040e08e41389161292109c62df8210840f024c8e68207069613cc949813d0262048c308829b0b2a130416281fb04e1165627982d7174646b401744c1a5260a6c16b808f09824a4c0de81bf05ae0af4577862b244200b4a6f817b01be37fc37890b0840f04f40499293037e473409886111cbe081c16b807b058a07ec29484b106c60c94a8642078126473409e9293037e0d8c1928e5f037a0b5c0988123040e061ca6c823905361864260c1fb284d081e0498535239a04f494981bf06c60c940de82d7024613b425a8f091bca171c78c4093827a0b5c09881230c22081c1628093136a06fc03d81fb0a5206f416b84c104e313cc16b9426812704c410382c5027a0b5c091861104e226d40df81bd00f607ec29486652962024c260c239254a0842194c16f22c5024e09e82d70c2206fc03d81fb0a52084c0918229202a171457e84b10982024a138c131040e0b1409e82d7024613b42588329037e06f403d84b5202a09c4260c595279109c682f81ed1ee1024e83c909120be3f447b89095049206542cd8092840f081c2088123027a09c497a8207065206f40df84f305ae130411c808d0422031c33886d5222614dc969802d027e03b40af4671827a048c16b84c1047209c497a8207065206f410880c7018602340fc81bf036213cc19b834b1af200b4076815f025e04fc9ec94c10a124ad4a1a92a3279d130609e820709e60b5c3088a25040e048c09884c10279081e091813d05ae061c103823d0472067ca6c420784e204f416b8131024609d44e088890aae06fc0de829b202a061c88985ff0a6e4bd43388f15040e439487d802c840f203c537820691132704138813d0262134c27384ed14f60a6c80a8207222629bc29b85ff037a2224a9a4a7b8aae270613892f5027a0b5c308910f138206fc0de829b077e1a7c5d18271027a0b5c30889c1202a0a6c97a81bd221e06fc1df869f0a52203c0988e5f09ce081ca6b94e314df0af41788bb512a91e065e78c8e86530b5c4da4271865204f416b8123138206fc0de8781047202349538211018e09c436a91130bfa17fc29b92d3005a04fca9642718652270409e81bd02460b5c3c0823904220a6c12f92a7205a023420881bf036213cc0988337069635e401680ed0852057c30c82a7025e04fc13889548f030ca4279813d05ae18443c08a25a22617dc5d14781824604c409e83290983270430881bf0696405414d827509e60b5c3c081fb174509c62ca93c3224a)) (q (ReplayFast.packedGroup 6 0x3c7c1648f30820302340458f211eba1e540808fe29cf33ce473c4f7785923dda73cce7913453e0605c80b7231d39e60478f89130e39e42088413125a443c489833b1f013ce60448011011a008c87e9245038a3ce45ba8e1103e23d9287ec0b9004607647a4801121f9443e0128011125a0da41d98fef12c539e64c38641017602dc04780250022022c73c81810a1213947f7892d06d2251c19f8f809cf3022c794808f1cf225cc4b14f8f9f1e15747a450fd83ce071479c50e5817602e436185c09a5f02347ac808f1f123e3c2cd89a325822642670cce128ee34ba865c2dd28fa2db2862c3ad179d427e84f8b38a16305c42f485e51fda4314064838121621eca862c5e90bca098c1338574a1632a542b950af833a2f4a84fc33f165542768f88574820b034c0824197831e065c1445099969206dc52e5091837206d456245df8bbe0a22712ce2500e542160b48526a0f332c49478c9c8d4f011c35350718c22184c3534a218c222884209847f08ee18142bf8a34944318443098413144615fc5108d0e944734442428a22946f275c0dd8a408c0b11dc23f8a368a2317942f5817308d510de2398437087241c221bc47320e210dc30285109cd7291c0738b5c8c0b41c42c1858d0b1e39ac307840f20f22d7467c81b90b5a183c5ae8605280220d461950798bca17ac27d4e6b8bd2179432c860f12222c7c4898cc501ce28440bd8e6b0a36172c2ba838123e139ae2df921a8d5716fc2e5451188e641c4308860f0a2211f423d84751482061c6a6451188e641c421b86110bca183c2f5907916ae32fc0738a4108da183c30884730cb217ac1be8d5d0a224c9467d8bc303a2435473545118c1e18442098d4d09ea061464183a1073614446cc877303ea1aaa83cc47320e2184423b847f210a41e45058187196141e62c3837d20f1421623985e50bd611b283cc6110c1e184c2098d6ca0e318442f2860f0c2617ac83c8d1d0b0e1644838846ca0f3179430786130bd6160c2c6858f1a4613ec65150718c22184c64e837d1a31215601e8854a0db0e042374f8b88e211ac247920885a30a040ff82d099f733ec7c585caa057192486350178c260b5c8944a77850229da4f1c01513c53f1e7e38e58a02713bc1ac845095132a240164b0588062c12184c6350611403e0ce8da2a0171074804c62d08d93ffe309864b09c619927fdc663047130962788c249ff354fc193802e9c5b10747164e2188ee38827e8c3b109d212347e3c05108a13eee170828305953226305860d13952f76842855f20ad2e1e6448bdd05c22e1a7c6c26104213c9684d82db24613c1e78381f103ce414a783d03f03d640ca3dec7bd23713c1633a84a322393bfe77f906d0ab641c277fc55f0aba4262534c1b5036e2d5a527ca4f15d206d45344a4f837206dc527487b90f6032274bc1df03b60a940d34e799f1a12ec7c44e258d361ce42444e07806201ca67fc3f119fd371e0098dc6859b0a0c1664df9810a020c7dd4dc780520d926c5c045222607126bdc2d7290106960d2825d03b135d602180f89adb352468c84771ab9358e19393fa99f709940ef4c97992e2a9655585870b1a16445538aa5151e33be1be86290a6a47346779292992f516ca0e8c9699df0d5c9078578992f2a3c2c4858f154e40ac5524c738c4a511a62dc53b06fe15e262bd0cb0ded313e325940c987318042fa846a984b427c2284999885211b24c9d30f1ac2263e2d68cfc931305bc04591c892f70f9402f808702c651fc8de493382e24672491c16b0a4d22561f5921c910b0f94191836e8d7300cc35c487782d6042242ac31f070e10e41a0484f910a1c723fac4e31e091f7e82f8297211115562aa87f48c2b136c936446192460ac2188c6250d5a118430a848508ee0c443ef88d50fb344bc3ec47df8d5a118430a848508ee11cc31686291d8213d443b88950fbe4a4442a88450f96213c253489590f244bc3e747df8fbe07c4a20487792f644bc4004873a25a48d230ac31110e626a443b84f50c5a223c4608e1f0f7a2db2230c3110c2a21cc44a850d017e02f443b84610c5a223c4d482f705be0af484448958c2a13d431288778c5a18a476092f51326123c49948738c4a23aa30ac3110c2a21cc92a87d890e70c4430a887309ea01947c892f28c2b1ab404b861509b6137444a862d10ee21e45c08874912b21cc356861509b6025c27a92f11d82245424789488c2b18548bd86ac90e70c44316898910e623c43db82e11129262631686290c2a44943cc90a51312263c44982dd10d9263e70f82db118d262689287990dfe1edc449899910ca07449eb49838abe417a4bec4f11bf1248e16c87b6910b1afc42048838afe1fd2420c281059920c62789116903b019403190172012158c80943118c4a20c440e885f0c4a18b4447827f0d5a26a432180c1017a4bd42478b811d820c44494850901c6137445c8353130616b4893481d906218a431685f30d5a030405e8841012e20744cc8885120e190c2478b811d82248c28484dd1172138c1a9897d0b5a4c2a40ec5f30c5a18a44188841012e185440e887504fe220c4c4929f09de038c228847320692626418862d0c52210440e8f06910720743128883003e003c490c09306c9220e04b83590afe240a40ec6ad0c5a030405e848f17023b0428488b906a6220c40e857f1241) (q (ReplayFast.packedGroup 6 0x1342100c42502650066047808b12e607dc00c80b7017602e443d81ed04020bdc047808d0116081480e904f209a12ec45788db05b621fa102c1f7003202dc05d80b910f607b4100808b05ee367c02c808f011201fc102902520463ee481083e70722032c1258292840b07dc05c80b705ee07b400c80bb10f6023c1d5906720ca12ec1c8941d11f9080605c80b705ee0234045905120d20eac81341f7a48a42ca0c0c1ed03ea07cc8184137918a060475e8101134607cc0fa81368303040446281f303ea23bc43186df0dea1c745e689ac826f20a42d5889b0dd6446c36f8862820302e401181f70402076c08083b91e0e0224008808d004608140e04101820204dc0fb82010a2e265c2c48913118a268c4a080230172076c308808d03021b5c20781ff03d624b441485510b523af42944517816e49143138673127e447415b91f2840304dc0808611017202dc0478201248a189c28b86730c721a7c177c2b70fdd080646285c504d607dc10088ef0172218c17789970046076c04586e120b640a40f382c914961b7a370c55b0abe171c83145c583ee080408080b904f6265c2c4891313461914308808f07721a7c207892d0b5214a6431860d0112023416b85290b2a08ec40784af836220d21dcc01121cd0bbe0fb8997004602e40ed8011011a0604873904b0abe41d2100c1f7132e268c01180b903b604dc008808d1d7a231441481ff0302442c15988290022023401181c12a6e218a0fbc1010022008c94981c102024a4c0d881370a6a04c4100826b03960bbc43181f70dc21bd436f88c485df3af478c85c50a6a04c43158611017602e405b80250c720adc151953f0fdd0806044808d252608148a84137820204dc05d80b9016e006443d921f0aee188c39f41819eb2157c79f41378202080417780bb017204dc2e081811a5d0bbe1dc80110046437c8858ebd05de19cc2578e7b1cfe17c48b68d8a85df0af417743b9817242cc13d42ef817202dc177802303c2224447788c5132e0b6c5ee42018772080236bcf650abe3d021dcc0b9016e42cc17742018202023c044807f011a022c41c83b90e7a1f0c44889a311de231443882db1e4e3d547778f791ec23c4410081ff019a0f940b180d712f6199c1d986d702691cf608080bb01721cf42e086730b95060605c80bb0b82008c0f081811f1d1cf605c873c90e302340458f591eee3ca20c0c55f03011cf629a86230af23e5c94943b98e7a20e41dc88ee9073022404682e305a608e21dcc891118a0b6c17d8019016e02ec05c887b0772265c15e8bdc877345b48e6410182020ee439e89870b06265c05d80b9016e006443d85770e7f16cc39f47958bea3dba39fc891135a187c46290b3219623ba39ec011283a437a1dcc1010772145e313801121be442c257914087730ee408044ff83fe40ea1dcc9a3130e022404688c5077223bc87a84ff046e20a413681b703fe40e227fc0b90112008c13d82d704590ee60088185221504061dc8101017202dc27f8997133a22ec92282f511ce0b7405c80110046076c0e28f4503ce3cda27fc3b9020239e42af8583017202dc0118987131622d492282f511c60b740ed8f44877b3ccc79743b9820204dc73c4181817202ec2e0818087570b2444c90cd10e1060605c802303c2023c7a5808d07563d442ad8990826f02e401181e1016e0be409b888d1322269c45f855f05c23d1209bc0b90046078405d808d0b8204dc0c083ab0abe221c4ce82e111750eae79f859b1ea106067aa859b1efd04de05c802303c2023c7bc8f171e963bfc14b8886820302e405b8101026e18ac17c4137830204dc959857902023e044848181026e261c4d689630b1e244c209897909ee3dca0c0c08f011625cc08083b907563fbc32580bb016e023c045818109ca02e405b808d05f20bd49228ebd130e251c49689a3118a20a419f81ff1ead0ee6047808b09c213442f985fd0af23e0420986790c72261c2c7891287573fbc04780250022022ca358368826f02ec05b8509026618a41d58517082204da1d5c41d091a11b209bc947130e39e4012801106d224b41d5833f12260e347c241019cf2023c0448025002202340458f311efa3ce46cf81011e163b947868f1b1e2e12ec1f58323026e0ef41dc8f1d07960f348728f1307460d9209bc4bb05921cf436b8136826702ec05b899b0a11040641c8f7d0ab2023404581011e5a3d741648133011e3e4c19183e506e904062ac808f004a0044046808b07d604047958f5b059213fc1ba81d3063e0e147c192cf06cd13fe045808f1e5604ce39791ab026504062ac808901161e5439791ab0202220477382c901ae3f8a080c7950e661cfc87f83eb02d202340458f2101ae12ec3d3810105c213fa440c5590f2a47641f5816900be01fc045824b1e3e476c0668f231102171c2bb4f7d8ab2023c0458f791e4e3ce47888f1f1ef93ce63118f390cea145c88e4f39811e02ec012953f016e022c0c085090cb613940cc84149e3f058c06b84bb0f2a499c3974bb78c46242241cc6231212491405b82b7176e3ce441c88b50b1e227ca3d818a9073004401181c5011a022c16e88e31e3e20e279cc01100460714046808b1316232c4348f1f83723c7a5dbc0110046071404680891e6e02e40f88bb71ec13cc6431898700220234011808b118a07140dc8f371e3f) (ReplayFast.packedGroup 6 0xe5c307827907121b8415e8ea700223642370c39307120e142f485e50bda19843708d9d1d9e171c095829b240a15cc156902d04751b86005827504f200442e387850f861b843e6c60f058a36423e1cdad0c22183c11582311b1236042a587bd1b42166c2c88d608f7b0f6498446898d1248141188e4903e6366239fc02b002e44ea367c0b70c2217a42f2860f0c26384c70785c721aa0d8483885750822005425886cf03b11cf6307861302160b14756852509611bbe1c2821307321cf437782310d1207cc724473d8d82479c06587aa8ddf18442f485e50cc2183c3098dcd1bb243541b090710b8e15d4208805309621b5c11d46e1866e0e14370818314891b8606280b700ca197c13a83e1065a366c0b78eda8daf0694816808d0d9f17942f690b102520aaa008c275070a437c00887850a22049c03e4689809a41c231ec63d03da079c79a463da06607cc7a144ff89fe3bac0f58ee889ff07b40fa8fc8899f06840e144af825606021dec1e703da3cf21d5c2dd05be2dba167c509040a0322095c12b1b050606167818107790dc60ed82b085c70b7ca8542cf83e207cc0f38f408527189ca254237825601f203bce8106c1002e344800b11760b3c1d582130022008c1b8400b85c60b3c10983ab0d120044011800b06e2239a005c0b905c60b3c109827b001601dc1d58689046e181c2c8826d099e12bc487840f0526269c16e902a895f191c047808d0b5607fc32890730dde0ecc44d93130dad0b3e00583ab0d1208dc2c882cf117e227c45d86e1239a228c1a988cb076622a46e1841311610b3e005859105c61a241d58077095e0b3c2d486d70d9e13fc31e46d79216103c49244ffa52606c436f86fd0f4618bc04982d7030e165420790db1c1a24c2167c8e913224a4c42e81b1059e269a257c3ab00ee08dc0058591099e1a24323860709fe264494984af10b913fe03b82370016164426786890756191c30384ff133a4a4c0d8883510d113fe03b82370016164426786470c0e1ea43ab82e30d120eac27f84190e7a1b5c1d981872386237a39ec00b00ee08dc2c884cf0c8e181c375c7170dd31c745b644ff8c8e181c38b871d16da239c4678bf911ad0ee62d490a885c701dc75e83ab05c60acc3448011011a008c0e092930772264442c88bb036a13fa344c587001517161cd91128757002c2c683aa899f12cc267840f030e17121d5c0770022023401181c513020eac75e881f0fe622d417181ff056640ea1d5c8e3116a214c0088023038a1a2421983ab103d1b8644f92c711751b5e46988e7258e233a367cc97258e2042344c00b05ba16344c5466b89b6474211bc805001608dc207859111f908de03b912f046e247442580770016181c0c390d90cd60eac0d885cf0b52256a335c00b21b208dc3038819052651842e7895103624a4c4a0934f12ad18f641f840f108514a6850911f2135133e26c84d511ea104448042ef86a61fec7154077900a002c30380b705de062c33d82d500ee14a42e28941099e21343e6884b090a452c27b88688a53008427985292905133e1778077100a133c2e2c5c5123e135448e45c589b213744a745298c26023c008840f0cca01ec28b4077816e0bbc0c582d51d7a023c010829309e6520c9db903d00ee145e017806f0cd5133e05b82ef03163af4011801103820ee44a0800b0c0e133c3f9858d106a22d2267c9412526002c3038587036a20d445d43b9801616342c3881f2526208a1d5c089011a2dd2177c2ef0016104c2c8800b0b1a24121b8c1c125250bbe005862f0826024a149c6cf104a325a11bc6e9126e136448c4115858a0aaa080c7bd1c3d002e0108101022a002c11b89631fde4ee427382d5290508de05b800b0202062c75e8237022a218c08a8101105216ac306897909aa191c4d684f7226108de08a89a283ef0d4c8f4400ba25e002a09bc1531745002e08a81010016023c045813703ee13d44b941f7822a268c0058101026e081427281f6840b192c05d80b7011e022c26741f792f226b4321894709b6182c49685a9148a0df49aa8996826f268c4bc89ad128e182c4b184f7083204dc85b892c826f251c20c84f709e62ab409b839b08ea244a09bc4db155a0cdc914411580160094010801100460454a0e920a822b040405b81150c46062c24f911d0c7a196c32e811b276d0456922811520ed04064cd810110520624208892d134623140ff813712c60ecc46288ef017202dc047808d135a0bd416e907a826f022c2804101882224b44d1808b1d7a14044d688ef0b52258c26c88c505ba0402099c1d90ae9040643186490c1a0224046902b106a09ac0d8823680ff04347f9401985022c02005c101001602e405b81370c1e07dc00c8627040a01fc7f2867305de18e203fc01903ee02e413d81f303ea0164047808900fe0044046802301160704099903f208a406c8218fc52072076c15183e506460e440658559200a41041b8816304961a22102c1f303ea006431381f70172004404680230116197431c820505ae09ec0e08133203640e415182c92081081616b81f303ea016405c808f011201fc008808d0046022c13d81c10266406c8218fc52072411415183e50646032c0189005208222fc0b180d71016092c0fe91a0840304347f5413381720044011827b0382060200cc0190266023c045820109ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x65614392ae82831b640a086e5032a0a5c3cf826d05cd1bb60f68ee2827304e41f284b324ae3eb22b8c1e91dc5159e00d802102c2486a124c5690ae2180a0d4c249047e009c0ec82490ace3ecc12981a88acf0fdc11f801b0042058406444b58ace12d2124cf9f04923e8411f802704211b760b08c188d6b096c90d424fa30a3d32114c24f0005058611481610ccf07b47cf45bb87aa4c22174c0cf0453001c77141a98e4a3e9a0b0cf99018606a414880071dc6058417480711f661b740b78173033a3b8475a8fb117a615647d5887707d616ea0d4c0c303b200540ce81a90216442c36e8ee28353030c0ec801502c2437c1d080c303b206747ce81a903e21bba0d4c0c303b206a428d81de82c33b8c0b080c31b6636c40b981f303ea3ec47ce8fa51f463e5c15182a105220a947cc8fa702de3b747cd8eb504521bb47d086c10d8e0b248d581411fc604e48fc8fad09664b0c7d945bb8d921cdc0e942e983da3e7c7cc805b00d605c47d3825302e63ec433483ef02de3e6c04181610186199c35a923b0e3216ec2ac81df205a0a441748fa08fe700147d083750ab240b23e6c1f51f451bbe2e38fa28dbb07cc7ce41e785220762003cfa503ce001c005806109723e740f88fa304ae04aca6641e79f4a049402ec3a100f9001e7cf81e70dde3e72001c16900b60a5c00191db0d06481c003805c8007000400186dc8f8708fc12b82591f3e3e9c0ca82970f7b01748c887a68f1f0e440e9478183ea3b8a3a9cc191f49092e042824b23b50cae1958eaa8e7f0c4c7d2473da67e437a39ac1ed03e63e7c7cb8f9c8e4b0a8c7d246ef89723e92370c3d519fd1b5e26391088d9f07a47d14699a7a239f49d24689a79253749f384870902287a32fc41d1f1516de9508c828a23318416e8c0a88c72e1c61a82db179111765e28c8505b630ba1d5c3ab170a0b845ed43ab85be0b745b84295970e0b7c16e8b72849b118c22e8602846f2e2c3c0422b84560b741d582df297d08aea5c847717060b845ec411b8a0e046a099d4df1c79046e27393c0815300ac0d4855306d1004613c801101521f3408d80111b2202a630782790152049416240a981523ab408cc1271b0502a636782370c2604646ba4035863e3a72008c1f3015208ac114873f0c22184c008868900a6103c1b440118c2208ac87a80a904ea004401a81330b8e377c1f783ed1bb629b46cd4133802209e411b822b0266084c3c74035815208ac114873f0c2243d432f85eb04ea00d42e3824d1baa0fc49869257081e0a540b7817309990a562f485e50f0a47c42b98510849b171c6ef82290bd236fc30890f50bca09d42cd824d0f0a373c2b9855b202a2634288840b0d3109366ef865f0bd605bc0b881731b6a13346e48ddb0cd212ec6a2403584f208dc11581330426032c01a8e348267183c309810b058a3afc36b810d1c1100d6054822b04521cfc30890f500b209d413c83cb026636fc6e685c7010a00d46ef930d049a37541908295021601cc34a872d0e4a3a740b087851b9d0a5630782c51b8904ce1e580a9045608a439f860f04f2084c9868133079a1e3c08582c51d4904ce099860f058a3aa2115c0a904f2084c6dc80110b6d04ce085878e815302a4118822b1c6e022413a85c70266004472b824d052a392c1f686e0852b08c41158e370112197c2f586ee815308c41158e370112197c2f5827504f202a405585c70022395c14a86e10ddf01941f987850f7a366c718816f1c9e132c72a8e4524ca3862370ce490b8e395c725831f1d3a156c370873500c61d4c6cd85bb1caa19a44998e44852b02243088613009a0f7c1b0836902a20e8c1cd840b003e379c72992d702260a522dbc78f0c1e042c96e45118c22183c2888cc50b1a32ea099c5c70c2217a42f2861304ea04cc1b0839b0ae616dc0ed92ad0dc307b471945b78c22184c00a85b68d3318443308dff1ba2022488342958bd217942b9860f058a3acc7568ea71442156c5234133802209e410983cb081e0f7c34482291b7200c414a86a30d3204ca11bc60f04f21b8411b80ed058908de39e82370c223e1c71f802704ea09e417a86ee8e7b03143088f871c7e08dc00d8021004e09d471886ef8bca17b415581d903ca398a370c6e10bda17aca8b46e184ea006c01085e50bd61e1412084708daf183c1628df28d9f10dc6f94237846e004c86f84fd8bca17ac1d084fc8a2314442ae855f1da5144673b855b1cd908de13c82750022171c6d686111f0e360400982370052006c010860f0c26366c6d4851106ce36642a58cc1197e19a42c38d95216232ea288c01b0042102c96b411b8252046c6d284371aed08de88587cc8267183c039810b03e64b72008c2790dc2004409983850bd217942f686610b8e15cc3678ec3071a0e447648d99046e481428882ac8d9f17a400885e50b8e15cc13c86e102660e1430886610c2649ec1b083df0a221a2404685e50bda17ac1588b891bf51a2630886610c2608ec39f93508a2340b480a823a8267183c15e8ea71d4a0e448b68d9080231b841c285e90bca183c13a82790b8e004415e8ea520e2435400a813280231b841c2868904ea002c3c285c700221b841c285e90bca198413c86cf1b321f3483890d500a615d411d86d70a211b3e13a800b0f0a0e640b082910dc20e1413a82790e7a1b3c37781068dc3) (ReplayFast.packedGroup 6 0x20145a684771c5d210e4028b4d09b638ba417c843161a20bc5b148438ee627544028b4d16c618ec4218b609097303c2d993ac8ee71dcc405c83f16c620145a6880b16c21214421483f8cf60b5441f4843a22a383241fc805169a136c26a8b371ffe2d0a405c67b0c4a491488e8aeb08e6124459b8805169a136c2878769214a1bdc1708af88ee720145a68b0d16c620fc339878b09222cdc414880b0ee520fe5868805169a2d8c5b08485105f20bc3db483988ee1214a38483585ae3a3a417c2dd15f120a623c922e904b18ec4ea48238946114a40fc4df281502ae1fb80aa9033313c5a147fb8ff62c72405c72310152046239893885cf184c173480b96da2be23fdc62f0ff520162098b1d13362d843fdc0930b162d523f9c359239906a6169867b03510496092807c8f9b169c2d78a8a8f8718243058c9c8f3f13bc228478f8a4a10523c2c64b24591e06339932c8ec712448a647538c16385a39fc41d1cb211440288365064a11b239ad13505391c9632482830f251c66996819913c91bb670686ed0f451bbe2428e0c8ddb1c8c5b646e58dc253f236ec82f1c191b6626d931a8d9f136c30692c481a303442ba46b9857a1ad699682ba8807100ca9846838bfe0a1c14294088ccf0d442ab424b87f6092a1b3c02700564fbc99c83668c0b0b6c1708c4a8ae3035435c45678b3a44dc16545638ce61a3a27dc2d31ffd0f8e2c68cc0877b54fc3014383893a13ea195cce30b622b02107c02b041d048609091d285d319e485542e78cf225c2154c60d218d0a961de8f5103e640da12ec35b1de9093e29d837f0ae5092e193925684770fc41ec83c483cf181451141d3811e0fec76a41c795de071c7ed81131e1d071e088810f1df906a613c831a800f018c0034169883a404a0b0c4931cb105062f88e26827343dc9cd410783fe3eea07fc337036238a2070c58d1a9d037e1a48ef081bb34c49e28d1481a317fc2f882a88157099c76b406787b64e52010c04d077d001e0ce832a8007000c00387808007000c7d14005834a379411d4003800615640104003800e3b8c00180630ccd000e00580071dc6000c0b08db31b6207b40f98f9f1f3a3e948f882571bca067415283e3054200141958fa907e63eac2cc810b1ed500860038ee303da07cc7cf90151f3900160688f990016058403380210f0a3eac1c880ab014e037400281d300c6157c7cf40dd8e6643fc08382910e6903461748fa302c2042c765873f23e5008677182e90dd900160b0800b05d23e8c35a8fb30f0a03247d583f1000a0c8c7d6400587223a72001c02901fe3eac0708f9b00060f8c1f583e51f623eb42639256800700147d8802101ba3e7c07f8fab1f3206a406880df1f66158c0018fa704b21b3a068c0c701ba3e7c0028fb101fe3eac7cc80d1014e0ba47d186e504b609540848fb31f421b1c2b1824e81bf03747cf8f990352034413382611f4e3e840b482971b7903760038ee301be15647cc805b01ba095c7d182e9035209747d0808504c63e9c0b491db23b203fc3c78faa81bf037412b8fa305d23e641318fa702d209747d080850db103760028fb10043006c0108d9a800b009c09c8f9f000a098c0f381391f3e0014131802701b9001609c8f9f004e050400282e91f46095c06ec1c70ab2076a002cfa701be03fc7d580d11f32050443b86c90e6e471409c8f9f02d603847cd80dd00b606a40138683049600147d0837504ba156471e81e081bf03fc7d580d11f32050443b86c90e6e471409c8f9f02d6016c0d480df0d06092c3f940df81c23e6c06f8db31b620ba47d182571d2e15640e3414182723e7c14880ff09ea03847cd80df004e3a540ee41399f3204e414b82e71f4d04e60f58fa301fe3eac09c8fb30ac605040e342e783d63e8c07f8fab02723ecc2b1814102c20a443a941419f32034412a82591f423e9c14b86ef10ed04e60f58fa304b6159a070c0e105ce3ecc00d802102c2096c06482e707ee3eca070c2e71f660fdc0b08fa301c200843b140e185d20b9c7d980e11f3e3e640b180ff1f56034401480c704ce09847d38fa1052e0b240a0813907050b9e0708f9f0d9e0b9c07f8fab01c23e7c2b18f9904aa1f0c7d042e781fe3eac0708f9f0ac63e640b082e70ae20ba40e38fa3052e1d4c7d3457181c23e7c2b886cf83d63e8a2b8cf9901c23e7c2b88fa5052e3e9c17386dc8ae303fc2b88faa85cf03fc7d580e11f3e158c14881c781fe3eac7cc80d1003600840b080c907ea0fc47d88d971f59038601380e105ce0ba40e38fa285cf04bc07086cf004e0b9c1c146cf81fe3eac01383ed1f6609940ca81e08ae30fb41c1cf990106058c06881a90d05038607f812f01c209942b340e1944a4d042b985fd01c103fe38c8f9f1f3203fc14b8fa707063b8c367829102c23e942b88c191f4515c61c185708d9f0964367471987063b8c07f8291004e0bcc3e6438387060df400990de8dcb3e6400d802102c21b92376cfa304ae199a372cb891f4e47c414b8f9e870703fc14886e507063e7a372c02703b90e0e00386ec81ff0fcc009838301fe437c771438387423b8c07fc7cd1f32034401486e504b6095c12c82551f663e7c7d38fa107060e7c2ae8f4d230a0e843638ee31d9603fa1c1c3830ab24794377d1911e991b9601081610f091b660d480d1004e1a0c173c29103b9)) (q (ReplayFast.packedGroup 6 0x55c2a184f50aaa185c400455589b64de22a1c4db0c1601944728471246e1f3c20b84250c3609fc92f90a10fd206c43cd86471c421c5c3c983370a86155224ac0e3092a019441087fd251a3fb43fc88d100ca018c4c1908c85ef2354470829705ee3b0430a87fd030e232a30ac065251a10bc30a86ad030e0194031801b001e03e47fa8fe91fda157c3fc42f788e6127424a87fd0cd61ab214bc8e100c2006c007810b052e10bc07c81c7092a495214bc8e111aa1f64030829710be250c4d4848f038e038c00c88c0852f1f64475810b11c202fc05e806303161284436829105ee0a5c3ef9010852f02fc05e886d05220bdc03087d900c6231c0888f69052e3d0a436c0bd02160184470818b0942071c07187d9292a20b4449801910d923ae085806300c2006c00780f91292071c30b8473224a4bc43d188790e4637d415348e580ca018c3598dfa918f434c80682df118d2386a4a88d525ea025c3ec887511c211cc47248e1a52242843d1872324be0c040d8826b11c1239676084f5123123563d788d491c3018c0308f5e91ab31cc05f80bd05ee1f640328063012e21d448a82df0ce618e43118bdd120d234623b84130d591f664788a2525e6507447586ad25e6103c46884dd0c2e1f6446a847726f213d4760923707463fb488988e50afe23823ecc61725e61f649bc84f5091e3b023ecc4850fb1289620992f294470144a074a21944235742c78cc4944316242c18cbe943f17fc2fa85fb0c0215e4a16934090430184096444188820a2c2ed85e1257d12961a984a5223a196c41049d58c9e49e24d3c539033a154a4d2c2810dea1b7c9988792933b424484c499785ae08d24c0c08b252d10b616b8980808b011421690de932302040438fbe931b18243058d1c8b0b1614544442d875245b40ce83a1251a362a1a1c439007a0d0a215c42d085600b24c5d1610471261e02581c480ff01fc7b449818cba33ca4bdd0e929210236046909692f3184c5e34909921243a24b9c64315a125c60db945092b710942354905920a13048df417782ee0fec8b2802924b1255e2fa85ff0ae9254605092fe929f253c67a85b115a5253e2d785ad1555251ea338ad30b563582427c12f109d217627b885c8def187427b86f68e6b1cd417f4941a23a11cc47e4479928211e4a108b309283271c4e78475139511e62418479162524de248816892670b6c89c88e89263120c9c048bb883a058424988a911760c94228492585c62fd2427c84f05fd247e2398e590d11247616d828305161bcc37a86ff0e3a492a48cc09710ea040448a490f8a064c9217ac26705e924164829112921716342c88c42921354bc94649059c0606fc2ab49018c5e0af2099c0b929be04ca25ec08309760f9c25e41338c5a46c409948fda4563ff247ac2d9055523a616d82cc91cf06e463048e3a65a521246fca350b4e28e246dcd0f0b4e344a330c6610cae092415848d79856209463f48d38622448a439c87324d5233e1d190d52519117616e87b687570eac22e48cb862248ca45fc5f50bda17ec3008bd6917703bc07a802c870718a41c1489b8b56226a45ac173186121de0138876828f13b40a347778c861dda458c3e524c5202e1cf880a904713a441144fb8cf613ea127c629049d22be0658e06833709e40cd48a98926402a451c62918b5227e08789229133123c739412187520482446c0811bf1221e20e8fd0910316bc9b744318c8610c243fc6731d89173e30685ce90f716b487c44418c16110243bc01321f51dde306877690e316bc7f842258b5e089242ec4db2829216e278930282af11cc0ab48578c964752426c2d31739212e28594428e9b135c3a6432f864a0cbc22b480b87e61e3a35dc39b148915ee901857b0d751eae027913e823f047c8e94217842e1eaa402c04d064e0f6c1b247fb82ea3ada3b9c39f21ba14045224035871200d2359c5f31ed905b60b686690d651c8607b80f11c8d12064028b4d10162c343908b61109a2d8c3b984f7168612049788aeb084a2be441289d5264a12743fd482596da26943774481900a2d345b1877309ee2d0c212872116c22134239848108ee2c7459b932109c62d6c0fb857f16a91dce390877316c1204620b85fd10ad1c86339878b28922cdc4028b4d0e422ca426e88250c1e20444258b430832126c58e83391d7120463908b2928922cdc8ee860b100a2d3426e88109097139c32590bf14ad20fe77684f722651c863908b550332163c58e472195f220944028b4d10162c3442d885d107e2cdc26d8b6305ba0bfc4018720907f0d644da91130bfa14e47788e05260120964028b4d283a2c74241847528e120660ed901529a9202e40582d50cf620145a6881916c22d8c27b8b430c96139c93b88709033202c16a8805169a2d8c27b8818901720945b0863b13aa49145758b630c3e202a412c8250ff520e63178092904b209442591dd0cf620fc41c8b2910d621c62c68b54907320145a6860714be16c48a54825900a2d344128b1d283a20e45b0484b96c621c45b0883f100a2d3442592450c3e2baa438cb63107e20145a686171095067e0cf8f8c90d309e49118b9c90b313c48f44825900a2d342408483104a2d82429c6232582487c94982651f2d213627a877396c6185c3b9484385aa19ec7ff482f85ae3a223b9c77313aa1e045b08843105e) (q (ReplayFast.packedGroup 6 0x3294625877927b64be23bccb210c3601a40c38a1280d311fc034460597362d9c5bd86050ef22e4c412883ba25e27723bccb9b16ce18142788b7b15c610741d8848d01c6114486b84f510e5181630b8b7b0ef22b8c0c38b8f0c0a01a44ee4779aa261bb2166c2e1214a47d43bc84f510760b3242dc4f724a12116080893309ea20ee09787f48c0b2e3c23f89dc80d713cc03542e385c62dec171860517a10b8e49282db05c62e6a07dc2890df21d9c07d8c0e906314bc2d7870b0e1a1dc41018767077621c41e6859e905b184c418482189ba325240ec5871975204e5c984d51721025e297896680cb019404b8a9690033e3411c442389e2396c22984230ff51ff60da81b716311fee194815e8ff313c472d845308b2108c210832914460d923f7d35d106902360468b1e8fd30b5c91f408d83762a72007c00f01191f8e00789808857003c2154585801e16123f0c00f11751eae00787aa8fbf003c4824133801e04ca390c00f0e4102ae00780aa8fb7003c3fd4683801e1a0a0e9c00f03a50d9e00783668fb3003c72347cf801e51ca3e5c00f2395008600780208f93003ca8847af801e380a167c00f059d1e760078c2484e7003c1394793801e486a356c00f131119ae0078b048c43003c96b43bf801e0efa2a1c00f25c5143e00794c8880b003c202450d801e537a24ac00f26711026007885a875f003c781438b801e46fa188c00f239d0bde0078ed4853f003c7184241801e37fa0bfc00f02fd0806007824083df003c6cd41e9801e2a520f2c00f1711073e00791188193003c06441cd801e1022016c00f0059071e00790a282af0a0434c8a96829316b42d38c9281fb0bf40fc826b238103ee2d98bce81f30b54a0140c1983e2fca05fd28f1961025e2d58cbc80d70b5c05086d502be0eb49d040658b5e169c54d40638b4e2fc2030c4931cb5007e324864517e1007632390b480370d243cf400f82ae062400f850d09ea23fc00f801d02ae018c030801b001e0c440328df10572025c94893c722aa240c47b80f90372039c77b81ed1fbd019600f850d09ea4f5400ec01f00ca00748aa849480cb030405f81e500d606c400f80650f92455431286ad0a1a13d42388417084a025c3ed88f710ea20eca1d80e7087a406497040c18f5e007a05fc157003e19dc8c0406b803e11cc91c801d803e47ac007801d1af6070200fc01f00d64bd205ec67b202d01ae04b801f0b1a024c481406981ce40ba02bc5a90fc1007e20982f7003e104c18880bf09a61ab43fe897500ae0a7c3f1401f8826042c00f82c100ae030405e81ee80af139c05f401f88260c4405f84d30d5a0304031806100ae007c00d800f0716042c4ba80f9029213cc27383c10a86071c447885f128624a44af80e71dfa3fa47ed8ff700d601a40e781cd01f603f41d741c792ea071c42281e91059071e08580c1003e0f04030800f003625d407c81c708e6080403081c708e621e443e80e70f3a3fdc7ee84bb0a1d0e2e2098311017e134c4ba81e50fc61ff4273838a8a87030405e850911c90e2e356829f818202f40f487cf03df14241c541e988ee08020f2c18502ad02fe05f84130a8502fe0ab818508261ab40f280bf0fc620040f784f509ee1fa421281e883df185c49e40bf83ca104c356815700c612140f78949114a1bbc3cd87a10dea1dbc05f87b7132a143c16c887909ba0a9c48b8313062e1884422883505024e9440940bf83de252433580bf10f107be20986ad03ca019414f87930c2e24f427a84f70cd607bc43e438b82ae0194031838a8f271ab426d8485112619ac287879d01ce2192335c15700ca018c27a838b91ca18b46fd830707150a7e20986ad09b607942428201a2f2428205fc4130d5a13d403284f7017e0b8445581ef884a0c4423840bf88261ab427b84f5017e02f414882f903ca1214032806300c2429c2d981ef1156380491b814325a222dc0e8881d04023d120f7c4130d5a079424284f721421e6437f84f5017e02f414882f90c360184141829f0cd601fc0a192371c0207ba335c29122d2055a0f2c157030a19ac189831712861ff400d800f01f2188442f80e703c919ae0ab806300c219ac44782a706160c343108f5e8cd723044d480bf017a018c030829105c20be44aa4621801e007431081c083df019403185871e12254a0f4c06508e218a42c387f883cb018c03081e903ca3be40f18efa83cb07940f78fe68c43055c16991eb001e00746c9866483d3018c0308fdf1dee07a47f0449582ae0ae415a809700ca1ab4286831109ea23fc238927510ea4a449e38425285623ea0abc01d001e055c0318061017e09ec0e0818082af02fc0ab849523d602f400887ee892b47ac0318061001e00740c084951b26147a24ac157017a062a14bc12f11d1087616d821d2135055e0ab841305ed055e0ab8297056e4bd404b8c8d012e18ac910858d12050a5e04b8495052e1e0448846158b5618822aac0a700e512560ab82bd1cf6104c18842979202055e47088d5052e055c24a87fd0fc6155427484a124fa07dc44187f88aab0a5c0ab84950fc623842a1c48f11a512560c388e105ef019424e88cb1f21055e46a815710be055c14b87cb05ee061c35642f782ae0a5c3e588e108ee136c032849d1f22208427a80e32005055e14b88e111aa018417b80e3092a2bf418886ad0ffa) (ReplayFast.packedGroup 6 0x381440541838c5e0b14030862b030613d447a87b6830701a4127885f10ea075420e861300c218ac005818304924ac401684f11c0a03dc22b804d085a1feca7e94b1078509263098569049a01f40fd41839d5e0924233406984fa13d403080690b6625ac1f1406987c601a421d81d70016060c2c593408307018413e84f50f6e0b64315831500d210ec155812903050c562fe84650ae5060e127950d070215a42a583bc80d309f427a818300c2242c1f186170f6e1174288882510ca1de418a8068887709f4030862b12ae11841f1427d87c6190c0c1806108a610ec2d9827d1216185c70690a70f360b7428886f5104a0a2424c86d90b1a308224cc5490c0910ee22985b30306018424c856f1bf6105c212843b102620843fc8591195e332c66085a728c510ee4858e0d214e1e6c16e87490a2220942e4843b266a151c302c59117d9172626b84db1829126622985bf0b7a18ac317800b055a18841624453830618ac317800b08a612c424c81d70aca15cc2c5c3810c41152e00586590b9647c4281c011043112660c184530c5e12c4094887488a7114c005897b20da075c310445383060184485862f058a114c70690930f461c8c8a785c920fe01f40fa8f7088a7204c410854b0ef21fe20c1c4110932114c2df85bd0016060a24cc4110a06126422945658bfa15a423845038822114c33c88730a06220c0eb917710f9114e2c685911416324464e858b163103460a485a919210186239862f00160344100841d0c0a0bdc2df87ad1146114c454856500c2150e0b9921880c3184c03080f50a85114e20e87ad058a114a3d6c56f2a19114e10382a685ef002c22988a907021eb40eb82f68f5b1074315800b10fa52440bc853d0fc2138ca174453849e107400582c510ea54341c0856908a613bc27187ac88a7184c2298fc723a607ec3e4487592ae3c52302c0d104021074239862b08d510362788fc6840318bc2c8860481a3242c00580d10a0610342df8200881b140c27a83e31106075c43e82d910f2454a068c47301a2002c83688750b7e060a068c4730c5e002c16280d10b7e10342df85bd00160324487846f0ade1aca441c00b040121f64ab82ae87c716441f1487985b219e43e08723229d21d62398873801625ec83681d70307060c064440d8a060802068c62f058a03440eb847300161034064890f02e229fa068c473001652442bb85fd0702243c03e80c901a252aa376c61709aa1bb2436c65b0b95162e26f93f28a2314442c58be690cb27942c589ee90bf221c246841106ca4a12230c4f508c121163d584569077140c28394c6904b2bc42c58af690432c842c58b589027353c2c58cb88ff332942c58d1e8a97290c2c58a1280d328d40348c20862b039c8929283206a1e6c2a585e1062904c6005838306fa17f47c881310a06075c0e640d18c56096412d80d08f9f1b7c73e8bcc8c6301a43188c168f4b0754098477989b64d12392c0f100591a4e26e84db19a511fe5ac86ef13a111a617680c8857f109c3e74297813a0d92079d37707610236079867b00c632fc3048b9917e63334170861f003e0b5414b8cb7011a33242d3885b195a192c166897910421ea2046ccbf163e007c65184db057e2a7404685af23690afe13c8ccd05c20afc8e0883503f206c453b42bf997e007c64a85ad037246d214bc18901e7018c0798cb7199a31245f98b99197e2c7c14b8ca3057e211465642bf89ee06e4a2042978c12136c23482e10c3e007c42d87a90f4a32b48fa84f509ce0a5c70040f380c62c7c33c8ccd18922fcc1788b99050632fc30482e1003e11a43da80f31946061c15f8ea3202e0234a9d44698b4e3322079c4df0183104464a40bf891a4a12031c06305aa19ec23f8469017e11cc06086930e4a12144098779104a03cc4be87f90bf225e2412c4f1275214bc2d382e1090a185c303801f138e259c42d89b309f6281a409d12f13c91c962c68cb08d272e4c242883a8183030465c40bf85aa1a4c05f8e0d0f3619ec00f8b9517261c9432584fb12f229945c684dd16bd1c965c986171722204c376c4f726f11a4e2788607003e2fd46608b9b1972332c30d85a70a5e44943cd8725082e2c84994930b153e135427d8cae88d311fc23486058b1a41e2234c47f08d2181405fc0bf0b1a265427a82e11c1a1e64852879b0d7e32c456d8ca709ce380409788411631181666093db164206e492f446988fe018c5cd81852a2638343d0876f0c2e2e4c5c7893d1cea13d45c8842508d2539a23fc18900c502fe2c68bec80c7181403180bf0d2611fc3768c41225e27e424286ef132a1e6427b82cd187d1bb6376912f08e613c472c80e3104a00644e34825904a006458b4779a25e282a23fc6050d260a0c1718063017e186c3bc841d076212349428aff01c611fc86b47798dda11cc20e928521ae13d4080469385c6181403180bf17a21a4c5f5912f13ca12146fe469397a2186c9788473083a0ec49428af101c6435c13f847f851613d434986f2817f2fd462580bf19724be4060c485275d02fe5fa83b11642038c48e40638c0a1de403180c10b1a327462180bf0dd9030603186050b1a186c64e8b1900d2061c50540638c0a1de45f68be717a2018c06092f088d312c4237846906fe3a42031c06310be11fc0c389e490bf186c00f937d09be10445f2477997ea)))) (q (q (ReplayFast.packedGroup 6 0x18a2e7cb0b1552173a3e4c06319de1f22401c9a70c3515ce2e3933d0ae51f2630383ef15522c2c3d490a500c6173c23988030f920382401c37d127617f42378cdd0a350fbe207806282db0fbc0b647cd8f9a4d0c64043ab800e16341d547f9a80a071a05ad3170dfa181c92f86310ca102ae43680ab01691f66a2f8ab30b56346a30dc629234d173e9be861b000e163452785cf15d11f2623b81488b6316c42d48ad68a5333dc2948b9e8c2b09fc3038615082e4c2a294caa718aa14a45ff47ad8f5a2a3c2d48a9a8f5b16ac2d88c928f47136465347a1883a51123cacc2109ba2ff23bcc6f30dfe4442031c83900c517760ff85e30bba37da294c1ff0a511b763ec8574870316f41c0857680c7001c317859100c51aae425936309ae2aea253d02d094d1a1e47c8c970b522a2a0fbc4f103ed185e13282b08c0b0e2c8e6454b992e137426c8aba8a2713b433e91168a2317c415844a783b6095c11a4007800e104c28843bd80260d7c30289b50c22002c88985fd0bee17c442242ab81e23bc2098caf505ba2c1a02ac7af2225001e31780550a22001c098800b0d0618b41de82c50555126630b92e714ae4ef436e80e714e626c21dec0550a22001c316800b077a1264316800b0d06303c26094e10561126602a8511000e1a1c8b8854a8263144402a813106a6129a098c0550a22103c00586830c5a12743bc80550a22103c00586830d0e144c318837b000e12740c181310c22102c35590e909ea1e520c1c1830b0e12623cacb0b0c0e1c5c898871d0b0e31dc6f18ac68a27144424e862d00aa103c00586830a261de63ef802910ee10a40768a808a271a1c1bd8055000e002c2888683093a103c308840b0a261aae88988570b8a0e2c7c889a70a1205e41574513961643a427a86ab087e38343d0876f0a26060e0c184df0b0e33a2372c5871aa91aae30386e515be24e435546e59c1a4b9c3d0880327d5185e30b92e72506295a343c00700aa1a1c28846d983b653849c646aba6ea4df22a5c00b077a152a343c5570a87233c2a941838b0e3442098c055000e1444159800b0d06150a022c5871a49001e09880550a2247343159293008a002c341862f000e102c0c14007858a07ec0034131826214420ebc62b0b7e075c2ba4045873a011490f4631a7d611dc9de417582ea0bd22b4c50d1d99152e33d800b0a96444c029850d0ad20ac22a5c5ff0a95181600585570aa60d7c3d741a18bfe06822c5ced11586155a2b4c9a729c2303c0e0454b8a720ac4a7090150b9515261a591128a8f002c24ac557069612520d0c1a10aa514860058c0f015606a2155c2ad0a420aaa2a1d535134e3c52290c9a72a651446317809300a9001e29a862b0c22002ca658007291d13862d483b32629126626d84dd19a9119e1a2850e88c31384332405580aa018420984608893163422482010b0e235a230c05500c2103c1e1846700aa01841e18617081e1634100824909ba18b4897849d08c213d427b895b0b0e34d2233c4670b1a112410082490dde13748bc44678b1a1124242820088c31634317820126f211762c38d6c88a716343498200878716341e144498b0e28f2222c41d08e10f8e26f8d0e8787161c6af42498b0e33c2100c5871a91046e212811a83cf161c0f340618b1a164440e405580c20614030818900c20154203818382fa111202ac06102fa0184585805504920f8c127820125ca060c986842519b50806030824900aa18ac00587210d0e105202ac06100aa101c222840f07c6185c20883c30c5e12c422485070401112633d90bd2649111633d800b039e1aac064405580c2062402a42018b1a16445058b190c62327202ac3c300aa1114a6b806116160f8c1278183148a44320c1c6170402060a222c05500c20df4124844921a211ba127c67b16590926205867b00160bdc0e786aa80ab0f0c030862f001612c41cf83a908160ef41d1844505ee11241e28c01005e45848688c0103aa19ec315800b08e2093c2b285eb0ae616142e382490386361c02a4449884a141c6fd444583ae16fc938442d885a19a47ba81f3209110b67b481f3208d0f0e29083c300c219ec561842d07aa145c416443b85a621a2216c3c3085a0ec4a6b442d87620f0c31594230dca10b472c8445285d10b61e18dc713c60184224842d0f720b543fd442d84f2303c138824887870f0c08ac41d02290f0e1d1839b083a54321dec2ed05d60bda08ac48f08a9018608a8061062b1074247893a85ef102c064411580c204c408a418399a20bda0a4c58d1a3d04c6315837d02623e441c184250a860c5208ac06108160ef40ea8183029201841be81150c024d04a86827108e613d42d9896b081e171c124843f1616181c554914b01c104561de81d7030618ac317800b019205e408a43bd83060184005837d0aee1e542df883b01910bde554937c830701841be862b0306093e30084708307060c0eb824e84fb1b8c5ba424f8c5e0b14a568e3c84930b5c034418380c20df43ca862f058a18ac156414988260182068c0d1029232f2034c235130e08e2030c069083a018431581830b660f8c4b584f5242a01a40c185b300c20f8c4b584f50c5e38b416290a705b20a9a0c1c0690c5e093c42f824903060f8a124ce2d09260bda0c1c069049e217c317800b03064d04286824908be0bda124c41d1872) (ReplayFast.packedGroup 6 0x94c0b64821837620c240ec1b907790b1e16385e690270b5440946c785aa1e1230ac2d70c2919e606391568ad316d4298863086bf0d7c1a6856886ff09a4016860106fe11c22e6cb31164e2c5c19c85cc88c319e4230467d8cfa11822dcc5b90d8d206660183b31839204601180250a7d200e51883b31435088e111946927a10886a34822080d3137426d8aa08097012c03447f989e625423fac60911151f262db8d648f1b1e346b047c589b630823dbcbd909b62f523ccc4df18111e56987898e8f23475c975478d985a07fc56945e3a9a630ea21ac7151682178c3b284348e0b1c1468e8339067a33d2382c33b067a3362377c32d08e1118632584608ddb186c7a984708d1717d4300868a86630cc4236407f80fe4032372d52f08d51a4e5038a1309ee282215fd10908d909a613482bf0059044682f8111200d156e2ad855d0abe423a2add05b0ab6418a1ebc19b1f1a303a09ec3dd1afd00c61eb813c800700cc01880028d0f17f42f987f88c6307fc21f461b818e47ba30ac64b09ce49da2b4c7af0ad1152620f8549064e134224cc49909be136c675406b9ffa3bb4071806a8c0f124c7ca45cf83a234d22d8c7df01250806100943d09ae34b22b9c4df154515c652c84db14b9159626e8bf68a972bcc26d8af48a93107ca8c87f48a530bc4751451b83724c5a25bc40f012512be0dc81b714a5126666b84dd1a2504c60988b50890b17c42b2406180c2288210bc0cb042d0d9e011836681530674054447f8cae262a23bc02910ed118e29b854888bb020c4c844538c0e263206fc42101bd112632b822c8087004c32b86550c96010402187fa887f19146fb44318c86315a216c5a708610fbe12b881886cf00541b34113822615c2054c01501510f0e2578f06877b19248da42cda4b2528214ac4df10f509d66ac84db1a51092e0179109049611c2118cac509b62aca0f3c6ab03ce4d5c0ff85c883cf079c0ff822b980e13546044201a87a343a0f3d3971a2501ae19b806a838f186c9fa927281c32d2c26d8b3480d308c4051406386fa130429a93f70c3501160708069008a018c207840b038e13ec607867b105a4d940c141c781c2018c03481f7082611241e141a586a6155a0c1d531005d0386031831500d30fbc02280070c5e03840318413008a002c03487df005221dc20580070c5e0af40c181a5040211cc0e381e68403001c02284c103ba171c031862f000e0af420595310b0e52ac14a83a921110696005804500c6102c03487df034a00a4003862f057a21dc2098cd1030613040ee827503ce4f0c166839f074610a488985f108e213d49bc86e5077a1eda0f3c00b0c42079a0d2c04500d21304003806300161f7c01488770816104c31782bd030607740d2847303ce18840e3c429018608aa0d2c0070c5e0af403182cd075252aa0c1c4b70982184400385350b8a287c0e3930480d30114003862f00d203868b4852080d3018c20980690306080422e8007278645ea034c00700c601a4314837d0ae501a6031804501c20b5c0d2862906fa01a429e940480d33e3403441a58c5e001c15e804505ae08d40d28f0681c30b5c003837d01c1108e36f931716e10ef6003858705290b36178905f211242542ae8295852a118a155c5ed143d038628d85770a7a069403440b5a6b2334c26c8d04812f31d426d8c60808b018c2098063012e07dc05a83ef15be10fc58580e1000e0114a76424989e2389c1a983bd0bfa0aac3d740b580c6104c05a80e103ce025c03182490cf602d41f7800701c218bc0c182c119f612640d8855706ae442c31e422b881614242a540b587de06141248631012e001c115847301c2060c05a8791036213d487485528493025c1f7800701c24f0c0318183224a4b9c12487990d0e14a485286ff08ed02d60c18b0b000e161c05a42498816456c892879b0e924b9c9de93eb10224de437684f5294e1e3204bc0e10786018c209845301c211240318453049211cc3828aa909e2038416a8185084616c407180970f8a001c23f8795090a2d2491a842d059a1bca242c48509ba285a23fcaa90c86181c23f86851692393461040978afe025c4dd8485158d025e32185cf0c2a354404b8b4a8c2b121426e8a188b9f190c3038717270e1e6c5a586ef13a51126897844884930384031840f155208042c6824909ba4b9a1f1c69307c6339a229c0630826038422e840f08a6173a23fc6071552190c38b879b090a11fc50b8a3f1372138430a84e314551f166a48485147916c600389df090a2eec2bf8bb888ef0b7c96c85b50aba4f5c24040b588ee02d499d8b3488ef2eec23b8ba68a5316c429440458dca11dc022454ba1d2435c88944b78bee07ec8b6911288bb1634317845c8403163410040e180c60c54070442d94a2338491a86f90de61d9c8fa854b020e07fc16893b526fe36ec25b8bac884739c4800842281c3018c20980e100c647341a392c70f92002c668887710060e2a1d5c61124b5098e5918b3109be2c9a070c0630826018c070837d0c5211cc3e4840f0f8a3342070c063082603820e7cbbd09b62ea20a4cc7d09b631a2070c7c900c6001c0e782f107560384003862f03860af485387b7211216cc1d4842c81c3038426d8148839f05f4031837d08160b5433d80070c5e002c0e780c90b7e15dc1318813a2d20c6a3e4c7c90826)) (q (ReplayFast.packedGroup 6 0x183c269867300aa01e4417864b013206be2e4822a8133134c417864b1072134c417864b119a20ec16e80fd19a101e63c286aa80ab0b5c02a8231116e16cc47b85710d56497437c8767013204bc212807881330b5c2b88a8500aa08c447b925d0de647d428e886880f31aac26984d1218a23fa02ac8b705ae01a43558a8509a6036402a81b10aae4a4c333855306ba0d9ca7085fd1522125409f83d5035d015616b86ab00d223fc2d988f70ae2134c32786df0df21d9c02a85530bfa14ac548854d092a0eb4531405591ee0b5c32b84cf06f615c436f86f50e3a1be43b386ab00d223fc2d983cb096619cc269864f081e171c14d80791036026402a854c80f301a4207829b0b8e15c436f86f50e3a1be43b386ab11fe16cc259867309a6193c26d881700f2153404cc5d10b4221a203cc4cf06f60f2c02ac3ad1202070402a87af033a1ee427f878b096a22c403c86a901320334180478b8c1e09343c54901813e0d741f048ff9592136c55a48b785ae22dc11892eb04d623dc2b88a8500d21aac269820510d21f3c0d88557092a22ee09f88ba916f23dc16b8a8510d222dc13592ea916f22dc2b848f785ae29d426d8a78916f21cc3e7484f8c4e183c32591cd0a6a0d2c9fe442b9606136c58343578c4644720d7cda7035e10aa0bdc3d50a2d03b627982d71d1212da037c46300de03b445b406f89e60b5c308808f1fca01bc5d140ed909e118c25b817b05de028427982d701da057c09f83570ff243240178e88909f0bbc05084f305ae12dc7448c4f235a118c0179257082252c23f4d2cb22c91166050884c85df098413c91c084c3533c1308c0e842b30cc10a8d688437183432486510e220ef40d882a9152609ac0fc899681fb086c07192350de61bd48fa871d01fa2a4a10dc4f301420b5c427815e842b2d7410a86df0dea086a10ac2ef190e0b7410a8a930d7e086e38e8900842b06c410d826b03f208544cb8ad884370bbc64382dd05fa1c8c30682ef190e0b7432482fd0f9e1c740d886f50d7e48d454980e303f21164328821b15b21fa447f445983f206c422c87e915b207fc6b3445999f2116426f88f691ff23fc67c490185de2db4643484185ba02845b6871d0dea1afc91a92d5108123ee2e9885a8883182c22047518ea2199247cc24901250bbe0c28b5d0cf623e461992350df61d3c14082ef1a46291c16a86490312354c26d93f91a7e449c3c2861112010bbe47c88fb05de354c6198b5d0502192489384d5108634fa177c2ef08260182177c2ef012523ee6b385a90b4e33e425b8d5c91f335a40718e6b1a4613c472c8473083a115c47c8d5311f634fc26a8c3316ba183432484f7229623fc67c8359120335742d38d6691ff16a46b348fb9cd6210c69148f981c639ac47bc3b11a4523d616e822291e3190c9b548eb81ce2754746487b808a08da369c60910f51b461718a69037229821dfd46514990b8e5348ad2848f005c86f82470a2e005c014802b075a0efc36283890c6d091e00b90df03f6005c86f802b11ea154412388f111d5091e00b90df005623d42a8864b0bee17bc47b87070da21a7c36982510b2e442436282e3059215e42af8279048e07fc54c48f7802e437c0f585e691eb194c1798a6f03b123c60e588a291d72d9c0e88bee91d344ac91a46e584fe0b7ca1c434d883a124431293a3069a1b9423648e588be214a145c6f50e920a2a2b3c5ab13c110f6170856685170a2c2f0843c8e8b16ac0ff87452469238613688d7836a091644d8245268d235659086df17e9234e33d86c6837b06fc0de802c91a30aec31382c48007000c03944b5896a07d40f58f48896b3d940f690548543099474b84b505420aaa257c4af161206d454348cf956606d4599474180a6013411645bd8b7a15f225fc419097d0d461a8809287a716b419f8f470362303c0cd884d0b6607e40488bb50e820f4a270c4d909c1232e0d883bc918f183493f479f937e07fc4fa4169883a1e7c19b81691a9a4a040718b4f03724cdc6ab422384da088a454c8a902bd23068fb83c08c6328dc4df43eba0b60fac830438b8b5618c21abce0b1ae208e21a3d015047104ce1ab834702660e2a19ac427066a11c41fd8508917713941ea90e2916f130401681bf092904ce3bd813303b522ae27b91331ff922a60b7818a8ef718b43bd48a59946137c64a489386a638aa447c5b516a1222e298843e9107182c3068b128b0b444c2a980530b0921f666084f7194d0d2e1a5835d0a1921ee305860d166521e669384db1aad21de0dc81b714a921d616b8c4e90e706dc0dc857090db06e40db8a5a886b182419e84348ef70a1c1564467891e119c1aac0f706aa3bc2287cd5b09b634aa22ccd5309ba33e21adc01b0a1e0d6c07b84588baf2d3c26d8b388ae7319c26d8c7a886b10d42eb85d90ef60eea034c0690ae62ac2434cacd09b62ae241dcc6b107521965a884db1675208663284db18f10b460ff882105a1217e213802c9097030c06285c08f3b137c62f46018c021612233c4670f39211616b9223106920ee62e84d518bd20e69a48b2f16611eae2a487aa906319ec85d47958bde4aa22a4c02b255500864f18dc7004112962a087948843138c2a4401b8842006a0a0c14109492096325910900dd198632187b48bbb182c2ee44e18c8a138225ec167097918ae315866082db) (q (ReplayFast.packedGroup 6 0xc9c4cf90dc80cf1a8c8e2804980363fa403c80488043008400d8f01009a0f6c1938369011e400408e8067175606f43d78552823b0f6c6b1402187b60e8c74280210922024a088c3a307e20f543c7410f8102006c7f4807901a605ac758823f0fc5016600d8fe901aa1a5434b806d23ce016409a410d80363fa480f8f430196035403c90590226417c3b991b3115e1a5434b806d23ce016409a84b326c901660b3816520c2415c1fd8311053e0162023d059064e011c1d28bde821712cc86440c9912a505c4de40499246401a01cc4bb2405006e7338e63003600e47e58049014600e47e5801b02b6398c73382e88147147c0514059a096085c829403981923d0c01c90590036050c80f8501030e032c02c850b00f2146429290c920c2417c82e810b097a12ec82d823f0fda0fcc0bf40c9807241641d29102807300e406587b11e8500e600d80390a4a417a01cd007003600e408687330d4a043c04a905b07960f34064410d80f20432087c8950a324182028c8af0196306a00dc1511f96006c0a187b1203e0e1403c8f43115e1a548dd8050821b43fc4b28143203d002639691bb06de00248ff401ba4a6006a07ac3cb079a508c5f487cb20b9006e07a801b21c103d682f801b0f124f6c071810d279a03d409191fb04fe1de47db40f5a20603d47318e670ef618b415386b3233e03647af410da0be006c3c481850d1103d63c4809281c30e4407040ef8a9e18f2028c965200d006e03c801b00a203bc07a8a4529ae4184a7e846f024246cc249869281eb0144077905d070a4164190842f00f247a40ae8fcb00720f341a087270e561cb434e8885115e416c1d08f4281df006c1f8841501de123c82f40ef80360fc4028847311720f0401580170811014637080ef074a3d0c00d86bb20b6113482f844f00a2417403c8e631cce042c7e58edf03ea2e8c82940ef80361aec226841507ee1e242bb855b013f011410a401b8036399c0a989788037027c08e809f0c0e006c04f80ef01ea0d3c2238359021a0fcc86a91050b86002c36e410da0be416c1c6900908da1894046410b871e038619183e5249a22ba04fcb8109de474c32e8e631cce2e8ca55407981c23d0c08880e11e86398c7338079013e202c279900703ea043482981371fd1027e831800b013e3f2c0708f4301960164040810b0ab652ac8cf905702da418445a827703dd01e60708f430b8e01e2070c10b1b0603843d88fe8813f042c0a88fe9021e0f2c04f83d907be417482c832102923d0c90b90ed070a0e8482f905b07ca21549248726829305447f4810d200d043e08781490097012c31e4149a956043e0a88fe90216485c1d480e1a0be043c80340d9a1ea1eaa064d30920b9025e7a1839120b501e60fa905280d3269c9fa405580f2025c0348055019207fc1368f2480d301a410740c9890201a604b805500f201a4064814901b20376083871b0e15032602a809700f20b6c219409780f201a402a854b04fe1edc064819f0d3101e606e809700aa01e40e788e10391037604b8069092903660348820812f06bc04b806900aa09d40a4886511c2032661484db1825025e26982050446189c3398293041a313c88e8d830c72183c325809708c6213c2078d79084a03240d885471176155a064c0550426036403480dd019212040d493470b121bd4623871d12d9037606e858917d6136c5f340c980d2015432781ff11ea10ac46b826b03ea07ac2e582a11e7d025e02a8069040203240f38097096a542411840c980aa084c11181c309a60814313867305260834627911d1b0601a406490ad04323aec2e3840f04f647c4212822b0b06163c15280e101ba06a4470861884574e3c4ab862a8193015410981c3041a360c33985cb080e046c06482650301036606c87908447083402a80070a1e08ac2b284b7044607fc43c422b80d2159416e8572844701a402a864f0ae617240db8222835f2334034883b00aa20e433681ae841f01a4215420d80aa01a4180849904562384131420180aa084c439899d09b6233a034c04500d2175c034820104c5072657384db15c901a626980690c960eac0e485c907c60806034864b01f1079e6a584db1a35072602a81bb09a60b54034864b12fe19ec3c280550426159443c81ff03ce172c8eb81c883cf0154109856510f207fc06c81c9838638da0d4cd5109b6348206ecc0d09b6308a03ccb6b09b62dba034c4ff00aa084c03c81c319a20b54269897f00d230140f393df21be165a03cc83900aa06d416a821309a6011406e897f03ce38e410781c9041a031ca9f40698cee21aa02ac07904e6037402a806903520bbc2c6820084e7015403481a909a608142b8865904e60c4c04c8c0e84e7028416a817d0636363c139431ba34a0c6a2b8c8d300a913fe02280dc896b1f1460542319692136c59941a98d56192c03c84b500aa134c2c683ab046101e60d480550cee183c16a8078835301a402a84d325fa028427f802f0352103c20382b5048e496227fc279235101a603484d319a2192c4178045101d015602a857109fd172668e84db1a9915c60228573101e0b5c26985d70aca210428745659822136c613454da58e024a27fc055008a12d655b84db159512565bf84db17050c06a43879d18a108ae115879917f508ae26d8564833f0b8416f87b6813320d40cf91c080ab) (ReplayFast.packedGroup 6 0x437c8c6877f1a05017692286110d8614d49498853099e093202cc0451a29012e30681388093344c60488e11661011e13682df0fa5010663d8d571596309c4708b4e807316ac0ff8283087900de01b800b0c5a1a0c15640378016184401b8535006606740e3800f03f6532c302403780663dec77080b9033a04cc88980331ef6459c2b640338aae4a4c2a1400f801e155c2a9839d074e4a32010c045057a006e10a823717b9003e1d28075093a444c1d0928c8013096c84e4003806a0024001839b20b1000e01a8385001e3d0c03c8e631cce000c34b88af1f9635f4a55400380363fa401b905f087201e40078f4300064174190803500660e14394918b06820f347e58145004226f201bc035073e002201ac00f1e8600d482c8397006e418400d8fe9001e3d0c03c8e631cce012487f869b17c622bc06780ef1f9500de01a9059001e3d0c004801b1fd201e422f8465025a417c22a8439072a281201ac00f1e860024001905d00363fa47318e6707e6401c01a8fcb019600dc1cc905f08be41841f3816b0092043c360901f235600e201bc01b1fd2034c005800f1e8601e44578695237647fc842816b20ae41840f294aa806b0f7c0268034801f04648b6801b1fd2417c82c843900064174190803d00120e8403c800f030e401c52280d3079603ac35e872b07260d02007c05d0013002400d8fe9200e034c001905d20b60c8c1f2805f010e011c360929d23ce22c41bb800f20c212ec80f81451f9600dc04a80cd013619fc8298213031a07f4105904a801f416c001905d200e002402386c1253a22c425991e7235601040b9800f2096006c7f480d300b2407c5e0804b20ae06247b1405980363fa404581450cd63f2c8298037019a0252025c173001e412c00d8fe901a62f0417a90568083416c001905d06460f94803800900960dd402386c1253a0ddc29888b1110a0e14020801b1fd2034c02f80871cc2399483185610b260a6c819803b0cfe064c02c8103203d016602f800320ba021c00d8fe901a60c8c01d867f00363fa401d918b23ce01e40a280e91f9606cc04d40478006417482d90070012012c442838506460f94020801b1fd2034c02f808700f2398c7338105045e2594842829120c2407c82b829b206600ec02383770e761a040c6819120963a6c36d830b06060c346c3823c808f022c0f48003008d012e00d8fe901a6000c82e832307ca01e43978733253a43fc1bb8105045e2594842829120c2407c82b808b03d2011e6d791ae8083401c82d800320ba006c7f480791e8600cc04b80411109002600d8fe9200e000c82e905b07ca01e40239059079a3f2c0048f43236600f45be80418e661cdc87f869d0aaa149a004c01b1fd2034c001905d07ca01e4020814521da407c82f8163070e26f400486b6808f0f2c82d80471f96012c7a186b1074a11bc028c51929ad012e001905d00f20382023d0070796000c82e905b07ca006c7f480791cc6399c3dc814502b2407c0b18d7d20a645b47a18033019e011c82f83a30f1e0fdc417857701260182023c38f00e6002434a403581462912010c0d5203d000e0239059004201e47318e6700063f2c1f883d910161e3c82d83a900be3d0c028823f00b2418c938855b006a0fb42568599014e012a02cc5c31b0d012e7a191d923b6033c025905280a300841f880031f960f643c783851016416c023905900363fa403c81d30d5a41841f5901f200e035402c4003804204647a180cb0122006c7f4804720b200f4010808f00f2398c1f8852500ce416c8d9831f00a2000c1e580f50d2a1274086872d02de0dcc2ad91f30b861b1c1e2406780363fa40239059007a0084405845f07964184033809480b308bc364873716f9011e08880218036011c7e580770082008402c905907b60e7408e405980420cb41fc8059203e02cc830816700363fa406a80471f96417c03c89bd0d6e01b409a84b307b20f02010c0b320c2417c82d801b1fd2016480f80d5008e3f2c03c80c90042416203bc0b320c2011c7e583ad1cc6399c7a18077019e03be6be90528167011c7e583d9016641641fd801b1fd2016480f80d520be01e44de86b700da0f14259813502c6401a059c04700423f2a02cc047028a3f2a023d05f011e006c7f48079008e3d0c06580b320b60e3c45780ef203e044c02c810b20b103be0238f4300f2417c059905b071e22bc34d87390d2e1ca434a872d075a04dc830801b1fd2131c864905908720c7c0a98f6681670eb4023813720c23d0c82f80b30dae407a059c0cb00363fa408985bb20b1011e02383a101de4422023c01b008e416c82f9007070e416c18f801b1fd210e403c8e611cca048c0a4921d1ece02cc29386c10d921ca43aa8153868615fc2454149887200dc39787330e521ce41a0848909ba0f3c8984123913e440444a40ef80363fa482f8e6301de0f5482c8439065a0fe4882812312b504de7a180cb00ed048e259801b1fd201e42639007203e058c2bd40ef87f2437420a814708c101de82e905f00363fa47a1803300f20fc403b80ef082a0e1403986950e5a1b8482f9059112a4c2482d40ef80363fa4019807907960f641ea8fcb20b20e54028407788223d0c00d80ef2192396c03b40ef8a16417c00d8fe9006601e482c83950872389203bc41300ee03bc1b0412187ba10542748360823b))))) (q (q (q (ReplayFast.packedGroup 6 0x163403541458b8e026209cc2dd01f904de2769298808f187c02341358c961fa2099c4f106b504c624194da8247135c6b7411d8a7a1e9208cc62906fd044e32489a481bb109c19840d185e2192c12383c680f319cc8c9858b057603e4418817b222501ce3139245223a11cc0398a710e322f440da80e7264d01ce059842f00aa007c140807901ce449c03987ac80f326cc33689f880e701bc14080b308860cdc88985570a7207049ef811b031501ae5f68b1900e601ac5ca8079248a310a03cc07919820b742198a9701fa034410d406b99820b840358c4301ba1bcc36f81b102261c0435f8a9303f2066c08c411381ba1bcc36f81b100d6310c66082e10c3e0a0414e81cb036a2a5c13c884d240a060206eccc105c247d454981f900d6310c14880dd00e619cc0e182792382266c119406b998201ac37a86e880d701cc089806b14163edc96f80e328ae3272089ccc105221eec3e086f50d7e1c8c211909b179a06c410e811280d7330470f84f5030e32c443e849f00d503766608b951f7607e40cd80dd152d04663fe8a96822707e4135811280f301e40394113932e2a5a03cccc100f2310c16e8157198201e462182dd01fa0b5c6488c4f0f4501e6269807905a601cc744864b194e13540c48cb080f301cc54b8079172a037665e80dd198101e654b867b056a070c0da8e4300f21a3c64e407989be03e46484073997e001c046406d8ce601b40398078821b16d42d0407980da01e415e86730d6901e626081dd000601149299497177d01b6036807902190446037824e80f3148415c82790cf601e2086cc0f07ee130433d82d3021a04447fc810524ed0446036806f049e3af408683a321aa303c0f4846e821b303c260852122260b042fb92fd020b09e41698159100101b629091cd0a6a041416088530b8a4e4c0364105981e16fc75e85210572041460791cd098209e4169827104720f7c0319422820b0bdc04940799026303c1fb953080af14c402b405d820a00d6a0e8b17006a16245a54035a83a2c5c02e803520ee0ad49c9858f00f22d2202fc7490cde017a01ac105021a2c5c240805d006a2d2c361847302220b5c0378c4f16922cf42d3939328620122088c05d006a2d2c16b8c4f022612045938b3d138216a401a8b4b0d8611cc0868b170c8a0ce49a5410da83a041201ac105160e507401a86730c4e447423981310ce601745a8861d090216d476c87d30f7609ac16b8c4f0e92172c04c94490b9900d6a0e86730ab22b9c67d81d10d7200d202ec481021a2d2c054805d14ba07fc0228b4f0ce6188c31c85ab056a2c1c0888b49252606c447a8b50822301145a7858f0221044e9c9804880bb12040868b4b14ba02a40ff8045169e19cc31186390d86507424f86b9162e163c5a491cd252601745358ec68223507458b410d808a2d3c339848114ba02a40ff9449090214c452e85ab00aa0124305888f087d042e2d38480820b01145a740cd883a119a01ec1bb0a5e16ac14081ff0dbe4a8c91e86f90de600f4101876723ea21c444d859d0b3e2a4c06683cd04a60fa40b291e2815304140858111184e163461080a917f20122054c10b0222309c2c68c21239a14d408292c7021a10bc0e380a9232d0446a0e810482170414611941d021504360828007283a309a082c1110226043408c8c23020a4a4a08cc58917d5044ea2d811181260432087c473232904365f5858f1841042e2c38c26820b015402481b1283a46543c08beb08e627b457a80e724f20cdc8e685891845040e36883bc81df14bc3fa40918c1a019e0778091020a02cc03340ef81de040c4e880f5a8b6024a033c48113b2042c07a89c90b52019a085c1050902042c4e6941d08f2271c3398055139632248e6911313a614ac2da810d13920ce40878615135d043e2d486450bba2712086c64b09ca271493b82d7071626ba085c9cf283a11e402a84f7020627448e689d3228e4d3207ac0551396276407a89cf066e042c41f89cc821719cc08189d10c96139493b82d7135e16ac03340f588e603d48ca89d6820b2744081c0ef0b1e271a077c0ef01eb18bc04840efa83a275a075c59b090103a65038a0f0766280a070c803149103568b780d3843e154a067c4810b6a2d92065c1ff11e9032640c8c368167104c4cd8092812b2cac5b280951689029e3089306814725c456a81b516b1026e3688e3e812f0df431484710f661a2c2fc85fd04d102562708480812301144eb408f83a2000a033c9c500aa272c4e7864919121c5c3cd8067283a11e464489cf00aa192449c406b8d861094312941d2656539a033d16b13ae428400389c280bf106403540499662017c604805918be0124558805501fa4fa410d405f9812016462f82dd1a2d016602f808f1a22016403386770332162464d4053a39a4a4c429805313fd023e03380590cee06640248ab100b2326c2c78d0f00f34734036d29310a6014c192806f06c5019e5d2805500ce343c68b8b310372236c4b9406780da06c4033805900ef19cc039c62311c501b602c8673174a4a4c5d98cfb0d72000a033cc5f1a222e94598827f262e1bcc37f949f1a2d017e922805880930164598805f1a1e16bc68b86430092317c02a924500962e9202fc059283a012462f8059248a084c64d85891a221b0c8e6929311ca0174029917106f6192c378953f24b2) (ReplayFast.packedGroup 6 0x7ec012900f05463fe422b4025804644bc01f802502a20134015864b0bee18b42be8da30762531c222404d883a01ec044804d091a4022044c64b0bee18b476881fb0b7a0a8c125407b8caa17dc316841d017e115c026900f0b790136325862d2a7e3d4c222403f8046192c884912f1da2145a011d12f02a20094316841d0c26013401f8023011220442248602807f013401f8859068a10741aa80cd01e201ec08c862d0c2600b406e902d034e0b1413e81fa81bb01ec08c80250c5a523a066c48f1e0101ee309807b0c5a00fc012841d009a05447668811019a06ac0cd407b807e123c5c0862d05ae1074325865522ba11449ca802f05da0bac0e6942e809b0c5401fc41d007e3bc406e807b009a07541eb404d80f603740a8803f083a228c026825d07be10ea026c365009a213206ec03f083a3bc427882d700f600940a88119083a184c06e823d242e01340b186531d3e20d41b241638e12199206ec2d702a2184c06e9217100a058c34f866482c701ec0a8804d004a107430986531d3e02841b240dd883a01ec316861316ea09545eb8b750bee4584a8140d7852e3bc203dc15100b70464030403f81ee0b5c8ae862d083a184c01f805b00f6069c392407b80b6009401f8ecd02a2046420e861312de035c03d853f0ad6303c162407b8c5a0094158803f1d9a25bc02d82d70c2614f403d890881af18b401282b1007e3b344b782d7083a184c236807b88960c24332405b804a00fc76682d70c5a184c015853b01ba112c332805b12de18b401282d702c5016e16b803f004a3b3429d802b094d00fe16b807b02ca02fc148841d0caa12ac31b83b708a200fc02d816700560c74116814b1c3a09bc3d380d70d8219fc0c781910aa245842cb41678c9610740b3816b21e600bc1fa8f5282d7192c316841d08e2197c88491ed0d3e179a0b3c3b703f6192c31682910ab2059c2389109005e0a8c90985510d3e09bc0c785e704861ef20b3c64b0bee18b422f90f3005e0a8c7b1857c82cb0b5c8ae8151004a18b420e844d08da4c9419283ff2a5e0d940b2864b104a54fc11a825f1ea605e420241658e423b320b1c4a706120ac20a8c1f701260466248862d013a194c88e409d85ae13c4744404f961608549c5912701290096142802502321244249848f110e0b5c3a0809d045a013c7794119883a1032012c0250bf6405a012c5fb05ae0b9c16b80250a1a3f9418c8594804b19ec32d8285004a1f840b282870bfe17ec16b861302ce058c0a8818b018605cc0b888bf054e04641a341638cb60a1401287e1083a058a0b3c65b050a00943f082d7083a059a0b2c287050a0b5c18b859502ca00b20b3c22d02a2058e197816282cb0c5c32d8285004a1f840b294530589059614280250cb6033414385fb0c5a05941a4835f089a1cfa0b2c65b062e0a1401287e127220b120b1d4251bf5055e32891270dfa0a0414781b514f905561bc899910be11b2021c5510086437a0a9c4d308a201520a4d10304ba01ea0a2c2472a7d048619e88ea820f19443fa86fd0bbd03a607384408197377433985ef202d0246254867500f34474468863e809701cc03c809113de0504004804b0b1227c2025c09113de01e403986230fe63c144f380a913ee012c4f9407980f2276c039899b015202444f789f313d21f5c33991950e3211cc2c489f1239a27dc19b804b13ce01bc42789b127a627aa03cc0730ce602444f78719283a0a442c489f100f2014a048c0730ce6163c38c4073808a27d2025c04b13d60244039404b808a27d433985a909ee0ecc9ad89f10d864734239833702aa012a039c04513ea19cc30a89b100ce13742d486430d0a446c02289f50ce6465438c944908e627a4a08881e809751244f4404780aa1c5a004c009141d00c630682a9077a194413581b10e220a6411a40098292183c33980470012012c50985b5141a1b0c23980310bee148c5048c4f2182405c50380e9097e2812018c0470b66012c0a48073142616d45068c0f0d862edc31180090c1e4af42ba83f301963a242918121006203ee36a8a448197192c8db8b6880e7055c025c0470b66052433987dd136601cc025806a80e726cc0a481b7142601cc922806713ba09fc3e8870b020e2792039ca13136606dc4fc89e50b56032a004c0470b660524339860f0fba195c33182d7136616ac039806b142618242da8a0d0c462edc2e5826b061e27e413d8219215a3aec12b80090bfa266c9c9822b00aa23c44ee407385ae26cc02385b3029219cc3ee804b82a6172c50985b50096283413d8219215a188c29a8008808f01cc16b807300fa011c50980fb13f2279416e806b0b4e18240a4860f003e313c503815d1412147c357825122b2099c10386f1028a4ba41e2877e82bb135427b93fe81f727940a4860f00e60b4c0ae8a0908c2011c035806703720a0407d841101d10576023806b00ce06e403982d30b4e0524339850b13ca0ef402a84d51ffe281a039c04700d614bc4d980670ace2792023c1490ce6054c50981571366012c4fc804713ba512403380731409012e2d58149003e4914033804b13b9055e0a480b30ce6055c36191cd08e60cdc5098a09029218540378a0701d251240aa8a0482af284c0a48673141a18540378a072892280c64484e0822302cc08841538166282402a84dd126e280a0a4c0931422)) (q (ReplayFast.packedGroup 6 0x2fcc4b68c4880b318443634001808a000404180590dce1d64059808880b3000404288270106016447680810166089c4c240858002230c047870d0ece0214495806f011102160008083011e47d43248005128a182c26f87a90b5a0272041c0011186016400088ed10c202b441389770106021485c92a30d7e06c438e87ef011502b60008083010a218489e88c2812b11dc2d8408b925613740458dec8003016404a8000810f039c372401581ce0122000c0870002020c04280af015a020c0428015105502be000880901020214419826d036a08846f140878002203444b8083010a021a056cde90d7e1ba2052c71d05fd021e89e8836802b44f44334001819602f405f845d0102021c0428fcf00021f6c7e94001810e02fc04080bd014a3f5c06b88751f6a03347ea8dd3000202c405680af010619a400a88f3119225a4497894b05b6106408483b90b71029606b80cb10ea02f405f845d019a021c04081751fa61894052846f08e2126c2148daa814b021c0408fb5010a3f3c17280a50162021c04085590ade08a47e640d7810e02fc04080bd1bae035a065c875017a02fc22e8087010202147e780c7018a082205fc0bf0195035e16b94028197020405e8085019a22346e0887505ae500c06540bf90ea0ff406c8e0b017e033443a80bd0106021c0408fc11f863ef4334801501ad036643a92ca819b05cc43a90ce817b0b5c62780bd1c3a19cc80b8083010e033406bc8c912d2252c6db87610e2242e443340cd85ae313c83580bd1c3a19cc80b80550142035c066876901b2246c49a860b0f5216a44ac40d98106021c26187610e22036444b90b9106d0366041808709861d7c3df87610e2213dc0428de91c3e2284453886f10ba20a4313889d1cf61f5206bc083010e021446e894d015201243878de8819b020c04291f5019a23644b48de9115903368fa87570106021c04284c3098a385446440cba1ba183c312929508e2230406284c8817b053c05e409589da025405ec0bd105d02fe96592ed22c502f60438081010a192c70e80bf1b8202f46eb40bf9c3a550432580a1017e1c4c108802f018e0f1205fce1d010e0214741879702ee3a1a04ac0870102021404a8e1d244e49a46e040958826125c04a883d01662144361858109590256a408187019a02fc0738095101202cc06540bf8106021405f8815227a229a05fc14709da514c05f815b029a432422e40cd810202143e387d521721c34101887101661fda065c081010a039c1128095116502f6976813480b3016405e80c9892e448205ec9a110c203244c28dcb017a1e1a064c0b300b102760598984811f42e44304059811e016404e89ab011e016404e886112c2020c04384c30ec202f638890b91185027631d80bd0192027404380830196130c89084911295032e89087610e2242e424888a6819344842398083010e02146db87470eba0cdc3b380c90902372c43388510b46473425640c9810e020c6db87610e221d6c3a593f921721f5205ec63b224221243f58491126a039c45680959ca242e202cc08f12ee25348908473092218ec01a80590fe2039c70d408f812a023a04ed1210922211a04ac2d50cee183c3c2408f8c96139c43089a1118642e438687671b960eac4c2408b8b522682044c9851b96268203dc4912241013e14783bd13ea039c608403f8c2612c43448eac80530bac2344005804a0054049800509e20b5c0148025007e18a40af80a1083a0ec406b832f29ae111201fd12f002a008c1608029083a00fca3a8ef10d6207ec05e403f883a00a4778800509e20b5c0af80a1004a44bc1d8801500460b0c022818b254a0854425807b01ae278c19781e10ab500a60278025225e440c01480e3002a008c05e82c3008a00fc178823721120e647b4404f8052008c02780bd05e1013e01480bd089a00948979103002a008c1618093011a21ec84183971ed100fe6248ccd17321b9458f4029802a44bc0128023083a00a4246844d007e0b0c02282370a5100fe32585f70bde00fc376802f23061fe40be8334807f192c88480fa80531f9432585ef08da0afc01791d308d620940f491ed0bcd005604e86532891001600a814b01e244bc012802305ae1074309804f005200148e982bb0ac6024c15d81fb0c7a03643148060805300540a582d7047a03dc078808b009a00b411c804f00463a6c0148673004a024c2a44029a02e04d40174015807e0054014804f89f60ca200ac025083a3bc42789453009e248420e8ef105ae00543a0404f807e09e420e8e05014201bc422403f804a00fc278912f07620b5c03d804f014222a203dc4f128a6016e0128092809f13c4897841d0762009416b80d7115100fe89783b101be2222012c315007e009405e404da41a08f201fc2d7004a0b9c065803f10b20d4c2478023083a51d4071804516ae320c5e186e51ac900fe42c8353019644bc01182c316f2123c5c0841d008a00fca3a80e3272a129410a82f1046e013c04a90870502032201fc48f1cb621645c08143084100ae0478890804b123c0118b810c9619548f49395005e0bc430d841d127654c46074023883a008c2478859127618b48af402382a2016c27880250c2618b4011841d034605449b681c4804b44bc01181510c5a10742fb8655007e00942de8089201e115a012c023225e107432a81511da2) (q (ReplayFast.packedGroup 6 0x4a4c248940680d312440348053005501a63c092530ce6172c0348633003606846c1861100da473429a857907aa145c126406d8ce61e0492982bb0b96006c00b83f701f20b54166818280c7195409e402b8ce6172c1fb80b317d2170200bc01722e226d42318670803719cc014802b0be218e400d82b701e1006e01585f1001e00a4339863905760b5c05993b9003500b633988e28057516c03791130ce6034c0cc86251cbe27fc0078470804302cca2d8055009202a40108553222606c419b805d00da1b7c313893f056e1bec8a1874f08e6490c77688751451008616b86730be218e4059806d056e00a49dc80b300da003c00dc01b0a6a14dc33981991af24ac200dc537098206f401687410aad000e01484c100420bc415e81dd0006011410a802b046e006c05d855d2116100412081eb20f900860318092801f13040148611001e008405b80c3018a05e428392cd005e029c05c8045046e0af40ec8003017614d406982688177212c10a855d211502e63088585055e14d40ed40a78ce618948ca919308b61ae405383708043003c05980210a6a29ec284864b0199008600784c1005201fc01085530a6e0b5c2608029017201141788033094e0af4a97801a8173008c16b84c10042155c3a0822d00660f7c3384021801e130401481b100fe008402280ec804302cc014800f098201fc01080950a110086063867907fe3b84157802080ff19cc31286390db21ae41588d710806172a007c0b3001e02dc05c80bb0a12139c167400f805201fc3c0800f057a1a0c049400f80fe1e04049849d0fbe003c06d812c80ff00a407f82c501261f7c01b800f01b60114178823700fe009a07fc5ff222617d401480b30ce6066431c82bb0696535a07dc6450b520372076c215118a26b44d1886311de023e30e810c805303ec047867b05a63af430884c1181e0fdc088840f005203b207dc1111d7a1f7c2608521181e103c1fb8261033603ec13382f92a6204ec29a85c510a60aac343952d058103ee1fb808f0cf60b4c30880ed820a1d4204ac64b01da025207bc2df04fe1c8c37e869105fa4c5c0f1911081e319cc99686730576464a070c0f101c2318ca0e85891879038607080f1808a319a070c0e10c464c7461e80b30b1e3182070cc65160601545ea80e1150603c41de85a90b4e31340378c6081e32c0c0d8929311cd03862d583bd036206ec9498c6081bb449c2f0875281b309ec2e5400d8f26303a000c0010019035e01184b0819b109405340cba24221fa05fc47d285102c64368120810b11f40904083808a351c041941d195d020e04185911a8d020e4cd808500aa343404180cb0161021605f8083019628cc0388623010a1fcc7828ce51a6604c43b686cd28b2045a041c0831a75032e24f86c3017f16246a040b1816634cc5198085168e022607380890d9624c2044c0e705150216042810f1a8e11ec8978d0c810b28cc24384831a8e266c6994083810616346a34083a83a163c6574073865a0ccc2be4067808a1b42027c0b31325009e0278a1b016228ec52480670c1a020c520852f149a009c51880e1077e13742d486450f5239a485b87570ba6130c42d82c900e5009e0588a3b1492020c520804f143613740138645010a280403384e3083e13eca3789be8107009c3ff88f8809f009c3ff804f11f22902027c067004e0214500804b050219ec0588a3b09de2924322860d0b4e14bc42190bd146213543428881051a26fc0d88458804f009c5138a49010a280403382d5010626fc0258281009e286c070864b09ce0eac5208631067e0b440449311025e4e72027c4f300ce02c4041804b050229244df85ab010a280401383ad00aa191430686511f5e1bf416c802f075618c40274083810a2804013808300de0384047c67b0c29020e52080851402019c13c80830efa1bf405f81f9132e06c404740bf9482020c3ba91f5010a280401383ad00ce02fc07084e721c6378402540bf84f20b5427980a1106a0f8402692ac810702145008279004e0eb40588055144e29241e98a1b09e6028441a80ff07c1009e06581f9017e289c5248067004e29046dd81b90f061dc4714928701062842013c085140209e433d80b1147629243ff861500de28c450d874d14221f7c0138f8d0b95032e0428a01017e032c0d8819a819702fc0588055019a29240378a1b0b52032a066ca491482169c05880550197019c1de8072817f26fc03381b500ce012c52489bf0b5602c405ec055077902c60428189140102be05981c2807b000401e40ad8b5a0ef2047c6df0095021603380ad1482023c042840f0b1e0022047c08f0822286a04ec8410095023e52480ad1482169c04e808f1462191c033860d09b20ecc38a8743000a289c19f83d0815b0274056806f143502b60478a31016628ec26a8a490c8e019c30687ff0b520ecc398875f11f2289c1df8122813b29244df806711c2012a047ca4d00e6019c16e82810d3226fc04780fd1435023e04785a91491023e03382dd05021a644df809d09be023c3098a26813b0b7410d8066811f137451d82d708c1022e3058abe811326fc2d6879f287e3d1a02fc05f2291021650d8a41149202240428a26811329043048a490b4e28ec50d84dd0c8a194437e852f000a18c414787f501c60cdc19d8115142102160dc829481070cfc2078a1a8103) (ReplayFast.packedGroup 6 0x28413c91a9081e101c04c847f005e54fc0398060807b01ac6a18c1d12ba2d14297867b037600f412292470e8901ae60e808318e20b740358ac101fa2d12035cb45183a020c3368c7080cb0b7c3464059886a0022029c33d0011011e00b8c6c807f005c5d74035a83a0022015c017182d007e0dc81208037005c5154019802e2cfa005c0171a59001e00580190972006c00583a9000e007c74c81f11ca5007e21b800b0f62001c6f381f11bdd006e00c81250015006600584fd0012002c00c8ea7071a0e2475686b11d49006600c860f007e0024005801b1d4a0e4c0938eac8037002c30886130d4d0066308860f0c26104c208800906c23a9402287048017007c2f485e5001615e4307801b0032367200dc01f0bd217940058579000e183c0fa8e931cba157c04f400b800e19642e5801b04ca002c0f7401f806a00ac00f4035800e19642e581f503e607b471d90af1cb900ae00386590792172a00dc02b03ea006a015c02b008e002400d800707323a62015c047005600d2023c047073e1eca023c5e50bd611aa01ac01b000e07d4745401b8bca17ac23587b3073e001c32c85cb003615bc00fc01f1b09006602280191b0900b620980088057183c309852521dd007e00381ed03d6363200cc55f042900460228026800f001c189801e800f006400380110c22183c0e1809a8033184400881c30c1e00640338e3e8033006430785eb05820e0c02280090c2200440e185e90bca183c30986d10b8e15d4179873d06ce36041cb8e48803f007c00885030c1e0af430881c31c7e12bc527948901460b7c750401f8bda007c12c8257055d007e008827a8033006430880110386183c2e38045042a1b44719855d1cad006e308860f00c1006612b801103be3b742f68d731c79002600d899b00320024016801f16350066004802b005a006c00c80350ec6311200cc02d00322fbc01ac009003f4e4c00d4019801200b400d801700d6497437a871d16da4e4c6634009808e012400d802b006a006402c806b00aa007ca2686c3001211cc0738cb50b4e0372023c01900b201ac015801b003e011c5908ca5289a332c00485a70d9d011e00c8059008e01540298c9909ee01ac441801b003e1b0c65084730b4e452a029c01900b201ac02380550036007c02986c3195611cc2d3806c80bf13dc02f405380a6006402a802b00365134361800908e6039c45540538032016403580470056220c02a8b15003e042c27b801b0e2e014a00ec2dd09ee194400e885b02ba1c442ea80eb0595014e3b58829289a0022023c0790032006c0158077056e0ad42738205008e47349498535109e0352023c06b10ee002444180550036007c361806508e6011c328871d0dfa2354029941f16da29c2029c01f01c2014c57f407990ea006a00cc01b005601dc15b8009056a00b46638b1b193e3114073801917dd01de015893f003500ae00d80770c76006c03b802b05aa01e427a8081011a25fc27984150702121453d408d80561bc40a2408180ee01f40d6861b00ee006c03fc2d521e225fa03cc01b00ee19dc16a807912fe13cc03f801b176e00aa03fc313046501e6123807d03f616948f040698c1613dc03440478036007c00b93930f86011a03bc01b00ee00aa036c6091271019600d801700c900ae0168cc7172e0164035802b188a01b400282df005a2a6458d827f037654ea036c02d172e01640358cc7193e2c6c01681b9085a330a015c02d172e00ac0168c9f163609fc00d86771966183c3638ca90c7645cc0044069883210c2031c82d00fa12aa02cc0170035014e07380dc805b006c2c1801700d500ae03d801b808a00ac54e801b0006023200dc093163e006c656806b005a32dc26a805900a6325202cc02b153a006c666802d05ae32dc5f98b1f050232b448984f3014221046248279030a013400480d722e604cc651402d80d62c7c00d8cad0822013c64a84d9005900ae5f98093163e006c656806b0b5e06ec1de84d509b2030465b401b963e006c54e809300d606ec2d78ccd17e61b7c37a871d077a00ac02a8843010100ae00d8a9d012601ac0dd8bf30dbe1bd438e8ccd0312020200dcb1f0036325432582d7012600ac03580538b5a00b640e8bf28057325445284dd05ce32da00dc093011a2c7c664806b0b4e244c5f982d71b1e008c08d80a1048208f420881b10179005e00d8673002e49141498627223a50742c5802b005a030c06c806d109500b60158053002e491400d81a10166184405b84e5040a213c42b853900fd00ae00b92450ce6189c88e941d003600ac8568068802f19cc0cc8625005a014c00d8017034219cc308912124a618cc472807b00b202dc0628179109654fc03485cb00f20c3c1ae8062816f014c05990ce80f319cc40340598ce60162034c0b30829014ea0e807900d219cc02983052325014e339919300a6101c03c80530036005ca9f80f880a7006c03c8017248a448405b8d790922014a05bc079224218cc2488e5f08e1029e02a88c680f301a400d90ad0ce603c4313911d0936005c708893f034201e475d82b080f318441f789a705461214a9f858480d319cc3c08069224201e2034c6730332006c3c081a10ce6360c2e592530c6601a4015806d07ee54c430b85c080db006c0d08611239a4a4c29a83d506ba070428b824d023900ae00d802b239a)))) (q (q (ReplayFast.packedGroup 6 0x2bb205dc045167102e60228c8a816f011469340b5808a355a058c045134502b60228ab6814f011454640a5808a2b72051c04515c102860228c8e813b0114680409b808a30ea04cc0451a5502460228c36811301146014085808a29f2041c04516ed01ee0228c1080cb0114462402d808a2d92014c04514c1009e0228d6a800f011401680070cf600a40058189005e405c0218d571a4e4e5c67e8993067e12040748026805b0194003c04509022b7403d800b0376251c61b867b005a355c003800109aa0ef2016c04500f6002c2c7802c80f702cc0228d57186e120414089a30cf623e46938007000245cc013c185004d01e65d58000809b0eb42658000805f061401782d504f208f4371802f05aa09e411a9161058d00be0c2807503f6192c0148307005e08ec18982d5005e1954325804d04724bb46d187fa8017002c03c80888017002c6168b57050201ec042802680172d5c61680791906002c9c28947020501ee03c8185190501e65ab807b185a0bec3e48d6500f2026203dc2fb0f9230b43068083000201ec04884d909ae33d468e80fd0762038c3c688e880f730b417d87c900f630b417d87c9013310cc5694085810600046a691730109020e0058c8316f2026404d8cf51aca30b43e480830122001426f8d1c81372d5c0058c831aca30b43e480fd15a6002c641866d16ad02664a3800b1906192c6b2804700f1024632487b4811b19ec01040658cf60192044c189190502160028d1c8107320c0448d4d15a6192467a894f0b6e02140418d1d08a6022c815871116ae2f2c1de40859a9a33d426c84df0002347424680848107020c1d84089929e33d426e8b5705c60ef203ccc2d2542190c16b800500aa01e45ab8993006101e661692a100f1021e30687a8810b35346b28e5b01c62d5c04286f3246a30b2042cb5723ea1404616812f03121474641408381c643ac5ab40818c96011a03dc0fd009d01e607e8b5680cb0b5c0324007800e1b1a039c0070cf9019600387848097001c2894047800e147a021c007218100fe0038d86807b001c1d7402b800e47f2010c0070cc9007e00386028037001c2fe860080331394000400b800e234a000c03d0f02000400c80730012002c01e82bb0b122edc6374019803201cc004801b007a44842488055003e002c00b80791a0a00fc59f833904fe02fa00fc03d002e007c03980090b1e28aa00fc63b0079006e064803c8033006401e863b003601cc01e8677001603e403e81fb003e1bc41838144803f00f400b800b00e6002467d858f0086173c5d7401b999e00f400b8cdf00e62c948908473001218ec00f8a14803301ec01e400b807a4914000803d00f2011a000c001007a01e400c4001800200f424f91950079000601e80830016142c00d80210056000401f402b8036008401e803f09e2020c01e945d0dc9006e005802b010618342d7801b09e206ec2d78de30f421c7a00dc50b0c860154a0f400b807a012c010803f0036012c041800b00ca03ca005c00b0079006e0258021007a005c01f8d050036021c041404b8096020401581bb0106006c01e808928f600240428c072a123422044c01b005606ec0408089010a00b2044c5831a0d020601e802b037616bc04180810112189c7824089807a128c36180cb176217cc29688231c46038c19b8fd9051d02060329318809700ac041866d015100ee21780e7014d00ae041802b0076012c002800100f200845d74079807a507403bc58f001101b62418008809700ac55e801b007a012c239849b092200240588aae809700ec55d802b003600f455e941d001221b40e1848300e201f479d403b933600f2015c2fb007a1504010802b0cea00ec09b806f0122034201dc02b00361504010808314ce00ec0438aae807700f433a814109460d5c1a6402b8a820084041803d0076299c01594590dc900ee2a0808300760014000403b804200fc01e401b810600ec4db8a2f003606eca84804a8037006c01e403b84260b5c041803b142a13cc04e403b936e0f2c5178005142a020c3228a1d09be16a402582d7006b0b74018400180aa0b7c01a806d143a0294321860d0dea1c5c7db80e5262e00ec0d887e705be187c13f81010e6a0bfc27c81970e3e1c0c737800108361ddc2a2853314564a4c516406d85be00f437282ff01ce1c7437a80170a36341201ac2df009228a434692de8057299c5578087136d008601e8017004201b455e8083006a001405a803d1a6e00d466f85a90c1a198416e802a806b0b5c2768841182d0086036802100ee00d401e8673157a001414980551a0a28ac23a8088806b00d401e4077802e00f2010c03d157600846964073a83a00f2036c03d002e34dc470802a80d72104240403d808a2d140358d390372350c0358d3900da00f46718295000a342a036cac1183a2d140358d39037601b401e80ad19c501b601e9479271601ac69c806d001212842c18deb042901b6035858f1a7101ae01e8ce300d616a46a1406b983a2d14035803d016600a49c58c7104360b74041406b807a02cc9c5832b183a01ac10a929303620ef45a2406b9582307401e80b327160cac4b188f91a16182c04185691a8500f64b18083183a00f469c80b3012601bc124854d1a862b046858055042a16ac0ff85b50c16222a01ec0070a8213cc03582d50cf619943ca803d1582) (ReplayFast.packedGroup 6 0xf402a80c50f521d64007404d804a028432180c101c24a6c00180d3268e1bf40458651018a104402a4025804a01ec04c80bb05020b7402286990159011604c82dd000604e410d80d100aa1364040402581d64a6c0018025017e00b400282dd0052011402684df26d1013620780ca808b014c01ac093001500960758003004a0b5c01c8055010e1d6401e8035001f0cdc19f800b239a155c04f88cb000e03c40328057001d00f6037840f024500d6075809d006a022201cc0b30016104c0294025a536000c01280390016014c209803c80831044552403d80060154022403981660102012c33709b600e40428025077900e607584db283d00960d8855700cd000e01280e5004a000c00380ff0b52036c007c00f00f216c2001c021004a000c09380888007009400181270139000e012803d00720a4400180fe807b009409380d08073009401c8127009e030a01cc097007203fc01e82dd024e031201ec28122e6004420c864d0216027c29a81d7000e16a404980db0816188201cc12701990096012800b0b4e001a012c02506a220c48894025812e00f401c802500de0244051403d80de0244053403980de0244042402586a215340038557013e06c4047402382420ef200ec0bb012e002c033801d00a6103c080401d800e03ac0774009a8b60074005800900ed007607a8009a8b6002420e8b81004a123c011889306a6226471381a517f2054c071852b0362027c07280eb024a0072011c31528b6027c012806728b60094005852d091e002420e885928ea0cdc0718007266e007600380bd005200b405f80cf007100260048017001200741a98092803b002442c806a801313c400484912289002601e801d0046038c0048859066e001c0058067266e045c7144009807a44bc00e8023058a004403381c323a6002201ec03d10b2007416a802300a2047c0264051807a216416a912f00fa07ec046404d80ce070c255808c807b00740c4802301e6002c20e8337028601340308051068a4fec00380eb019214bc01e405180c20074028804c80c3007416a8189089a44bc008841d1702040c039806d0d420232026c44d0c5a1074235403d823201a200ec12d28a6107422b833707620074005805d0152007e0dd8130803b514c075800b025a16bc20e8457066e51b41d88161123e18b4011804d1c0a037c031801d277206eca37850d288a135438f80a5003e14ac1dd877d0dfa1b7c6f180d2803b2de431680d7005a02fc28680c1003a0294030803d0027004c0ca40638cf6019c0e18062809b03ac00585af16f204cc01680cb09ba41bc8a5874309ea13dc02683d0826703ac00581bb28de13740448131850204be91e8006825b514c0118029010a0a0420e8457066e002c00381b924790476014811d000d049e2d48006821b06c401940b98196022408d83bc806700cc04940b780ba45ac05d40b1867e041a02fc4d5021a017a000c0b1000202dc05c82ce824b18340178d3c8247014c0054121817606d4056400980123cd208ec00b0a5e169c08487f4820f1824083411b801606e400280668233135426c80c2822f001401480c1005a1df4391811592da02fa038c64300590026038800882271624004411187120022087c47d0011043623a800881fb12cc2844001899a0002064c4d1000102e62828000816f141c00040b589ce0002058c4250001029632580008037006c992400d9d7a003200dc5f90035000e00b800280e72e040a4406b802e024a02dc42f00e5007616e8643012e135400e4005817e001401080c1005a025c321805b16f21baa00ec8fb00390016002864b00d6000204ac411019500161098047000a0152035c4d700d5016e02d80d70129016e02d806f0196000426c80bf005a190c04b929b0176106401080b30182007402e4097800e16ac2d485a70052032c037800a812316ac003407380aa135c16a8072800b0014014407380e60002035c005017501a603387f4808b0174054899d077900be140827f0105009e493802c8043303c13c867b05a600bc010817d02b20ed47fd4013827e0002003c069000a011400380f3096e0392003c0450026000400380b9004e02c427382d7012a03fc0358090810302040004045808a01a605280070172009c04882dd000e02e42198480808b02dc2408027000e02e404882dd01fa032426f821a802702dc009802709ae001c05c810d000e02e430580eb0f69004e0138045016a02dc26b801301e603fc02f840f2515004e24080690982009c02280b5016e10643058007017202c4007809105ba024c3ef80130216025c04f410b8c3a1bdc08987ba80d3009c02280b5016e001c05c80e50902024c2a68091117a027c16e82810a5618740344045808a042c05980f28217120405b84d7008a042a086c2dd0121042e05280b3001606ec1de8090808b024405b84d70c16001c05c802701d61bac013800701720b7402780fd0901002e022800a82130114534404f808a013a082c04502ad033e02280ce808301140204103808a05a2080c045213d03fe022899281e701144a340f1808a178a076c045121903ae022940081cb01149d340db808a24b206bc04510c5035602289ac81a701145f040d1808a3362066c0451741032e0228b2a8193011467e40c5808a3162061c04519d903060228b0e817f011457d40bd808a)) (q (ReplayFast.packedGroup 5 0xc7a79121092e01fa007c01500b9002ea0e8002800f000c7a780030bde37c415c807d000e190408886370dc2145a003c003248a17bc6f8836d048e0ae403e86c507e60eb4a9f87071621001600181df005617f495e40038012000a000c0190001000e00280030042003c02a80070016008c03d400b800e004c0738011000e003c0058005056600bc07580552536008400186852236006c1444007801e03ac002805500164a6c001802d00ba1cc43b78007017a0acc05b8e75000a0b5400e4007801e02fc02e80bb000a008401480070059004e007800b000a0084009802d005202ec02e80bf003e0acc05e8007a346001a00fd29b0006003c02a80eb00261cc43a7805d0176001416a80112102007605280b50119004e002802101d6003c02a929b00060412007c1890009002e0028185000a008400581c3000e02cc8a8800f0362000c008807503f60eac055826b002602b4122807a802703ac01d400f800a02ec02d800b000a0084057800b002606c40078034802702fc00280210052002c94d8007038600b401b91990179002e0098055001600cc00280210039002e00580050042006a005c0051c86002c16a84f30119002e720801300aa00cc002802100060ef405c807b00160212009c0050166046c721804a8017002c08480b0801f02ec00191fb00b10016012801f001e0014014802d2536000c02a86430e2e1c7408a400f803e004c007805500060ef400dc1b10066019a009c00f004a007c02a929b000603aca0f8084801f009400f8055001e4a6c0018039004e004c075809b0ca203dc041401381d2004422080e300ca03ac009800b0236041a009c62d0982024c3418033093a1f7c0df81550852004ca8b80fd0035009e0018025003e0154075828105ae00f406a8027006206c416c887b02361304049855325261a0c2538510807b0b7410d4039807a009200fc025003e02ec01c80ad007b011403d4039803e026405d802500f603b4219401f801e007c04a8071000a02cc26f811c803f02cc005800f2536000c01e86f90dfa1d9400f809b007202140dd8e29000d007e059800b0c92022c32884d7014a011c00f8040807b02cc005925d004a02cc005800f0006026c01c808503764ccc144877d06d500e605986430016011c00380a50a5e135c0dc87f4804b0304069828101c2003c01280b3001600e426b80a5008e029c0dd812e8073009405086432536000c32886fd0166002c069925d0181009606980a10c86030494d800300aa194437e802524ba002a012d29b0006028432180550ca21bf406980c1021a1b7a007c025009a029c05086430182038494d80030072) (q (ReplayFast.packedGroup 4 0x14008801e802f0024002801f005600a401680150026039c01384df01f5004e002800f000e00045a9400f801601da001c0a50005003606e85d90bb645d2002c00b022500060048013002e00bc094803102e21494019803d006a006401680010086430c8cd86ef2a7d0006009802f0a4a04a400b800100320074018816f007a04ac00384731dba070c002800d07920602006c6d300aa2c2c2798033006a37ec20b85f9084e00fc76d83e1066e145449c876b09d61f62000c013005e14940948017161600c40b7803d000e00b4054840f0026017402486d300aa006400680010072003c01088df0dd5005e009802f025214940208019002d0076009802f02520072008c011005d000e05a8002800b001406c4041800a222201ec005254900ee00287cc800720bc00140399282000a01bc781000500d600288b480670014a584031800a47ca017c6c3000500b63118002805700146404029800a0382013c00518a500960028c74804700144fe4021800a27ea00fc00518fd007600282ba8037001464240198c6a000a00bc1990005005623991430005004e92980028023125c001400d8006005c03b8d4e800f005c0014005800618948908007248a37c40be83130022004c06383f7000a005c00681c30785004e0018f4f2242125c07c8a448023) (ReplayFast.packedGroup 2 0x580070002001400180770011000e03b80370026001451e810f01ce003400188fd1855003600980051abe003456781b504da1f3c615400980123462006c00f0036003401b8022801b005c2088009004a005c00680290016017c001400d801200a4002801f005a005400980e70076004402a800c8023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34971 : (runProg 6 (evenMask 217) (s34971,get4 s34971 0) p34971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h52 h64 h75 h78 h80 h84 h90 h93 h104 h107 h116 h117 h118 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s34971 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4046 u127 127),(R Z7185 u75 75),(R u1 Z12 1)⟩,⟨Z1038,Z4836,Z1038,Z1038⟩,⟨(R u71 Z2022 71),(R (R Z5538 u93 93) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),(R Z6180 u75 75),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4344,Z7714,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1242 57),Z5235,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2259,(R Z5639 u117 117),Z2259,Z2259⟩,⟨Z3321,Z6468,Z3321,Z3321⟩⟩,⟨⟨(R Z515 u43 43),Z4488,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5341 u90 90),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2428 107),(R Z5752 u127 127),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3574,Z6740,Z3574,Z3574⟩⟩,⟨⟨(R u80 Z790 80),(R Z4680 u117 117),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R u107 Z1808 107),Z5435,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u52 Z2669 52),Z5974,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3803,Z6856,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4235,Z7323,(R u65 Z28 65)⟩,⟨(R Z1097 u30 30),Z4862,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2117 121),(R Z5566 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3033 57),Z6252,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4379 u93 93),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1369,Z5258,Z1369,Z1369⟩,⟨Z2279,(R Z5668 u117 117),Z2279,Z2279⟩,⟨Z3373,(R Z6534 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z587,Z4530,Z587,Z587⟩,⟨(R u1 Z1666 1),(R (R Z5362 u90 90) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u104 (R u80 Z2495 80) 104),(R Z5779 u117 117),(R u104 (R u80 Z2495 80) 104),(R u104 (R u80 Z2495 80) 104)⟩,⟨Z3618,Z6767,Z3618,Z3618⟩⟩,⟨⟨(R u65 Z845 65),(R Z4715 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1851 104),Z5462,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2743,Z6006,Z2743,Z2743⟩,⟨Z3863,Z6889,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4270 u90 90),Z7513,(R u65 Z62 65)⟩,⟨(R u7 Z1132 7),Z4892,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2161,Z5591,Z2161,Z2161⟩,⟨Z3124,(R Z6363 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R u71 Z329 71),(R Z4414 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5290,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2318,(R Z5697 u127 127),Z2318,Z2318⟩,⟨Z3424,Z6600,Z3424,Z3424⟩⟩,⟨⟨(R Z651 u93 93),(R Z4576 u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1734,(R Z5392 u90 90),Z1734,Z1734⟩,⟨Z2560,(R Z5831 u127 127),Z2560,Z2560⟩,⟨Z3671,Z6807,Z3671,Z3671⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4783 u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1919,(R Z5495 u117 117),Z1919,Z1919⟩,⟨(R (R Z2877 u117 117) u127 127),Z6056,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3886,Z6929,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4307 u90 90),(R Z7594 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5206 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2221 107),Z5611,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 Z3206 126),(R Z6409 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z436 u75 75),Z4446,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1566,(R Z5312 u127 127),Z1566,Z1566⟩,⟨(R u126 Z2377 126),(R Z5728 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3509,Z6708,Z3509,Z3509⟩⟩,⟨⟨Z705,Z4643,Z705,Z705⟩,⟨Z1759,(R (R Z5413 u90 90) u117 117),Z1759,Z1759⟩,⟨Z2630,(R Z5858 u117 117),Z2630,Z2630⟩,⟨Z3741,Z6830,Z3741,Z3741⟩⟩,⟨⟨Z969,Z4808,Z969,Z969⟩,⟨(R Z1975 u118 118),(R Z5519 u93 93),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2947 57),Z6100,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4008,Z7084,Z4008,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4199 u93 93),(R Z7218 u75 75),(R u1 Z16 1)⟩,⟨Z1049,Z4842,Z1049,Z1049⟩,⟨(R u104 Z2061 104),(R Z5544 u93 93),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6194 u28 28) u75 75),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4354 u117 117),(R Z7737 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5242,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2264 u43 43),(R Z5646 u127 127),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3328,Z6492,Z3328,Z3328⟩⟩,⟨⟨(R Z519 u43 43),Z4495,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1639,(R Z5346 u90 90),Z1639,Z1639⟩,⟨(R Z2451 u127 127),(R Z5764 u117 117),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3591,Z6745,Z3591,Z3591⟩⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R Z4690 u127 127),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨(R u52 Z1821 52),(R Z5439 u117 117),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 (R u20 Z2676 20) 52),Z5982,(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩,⟨Z3823,Z6863,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4248,(R Z7355 u28 28),(R u65 Z32 65)⟩,⟨Z1103,Z4876,Z1103,Z1103⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5571 u93 93) u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6268,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4384 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1389,(R Z5264 u117 117),Z1389,Z1389⟩,⟨Z2285,Z5682,Z2285,Z2285⟩,⟨Z3380,(R Z6546 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u80 Z591 80),Z4546,(R u80 Z591 80),(R u80 Z591 80)⟩,⟨(R u65 Z1694 65),(R (R Z5369 u90 90) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u104 (R u80 Z2500 80) 104),(R (R Z5785 u117 117) u127 127),(R u104 (R u80 Z2500 80) 104),(R u104 (R u80 Z2500 80) 104)⟩,⟨Z3633,Z6772,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z853 65),(R Z4730 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1862 104),(R Z5469 u117 117),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u62 Z2780 62),Z6018,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3873,Z6893,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4283 u90 90),(R Z7530 u28 28),(R u65 Z66 65)⟩,⟨(R u7 Z1141 7),(R Z4899 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2173,Z5596,Z2173,Z2173⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6370,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R (R Z4419 u93 93) u127 127),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨Z1461,(R Z5294 u117 117),Z1461,Z1461⟩,⟨Z2339,(R Z5703 u117 117),Z2339,Z2339⟩,⟨Z3430,Z6614,Z3430,Z3430⟩⟩,⟨⟨(R u80 (R u78 Z682 78) 80),(R Z4586 u127 127),(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,⟨Z1743,(R Z5397 u90 90),Z1743,Z1743⟩,⟨(R u52 Z2573 52),Z5838,(R u52 Z2573 52),(R u52 Z2573 52)⟩,⟨Z3708,Z6811,Z3708,Z3708⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4788 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1923 u117 117),(R Z5502 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 (R u104 Z2924 104) 120),Z6066,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩,⟨Z3984,Z6960,Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R Z4312 u90 90) u127 127),Z7602,(R u20 Z155 20)⟩,⟨Z1177,Z5216,Z1177,Z1177⟩,⟨(R u107 (R Z2237 u75 75) 107),(R Z5616 u127 127),(R u107 (R Z2237 u75 75) 107),(R u107 (R Z2237 u75 75) 107)⟩,⟨Z3231,Z6416,Z3231,Z3231⟩⟩,⟨⟨(R Z461 u14 14),(R Z4456 u117 117),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1579,(R Z5321 u90 90),Z1579,Z1579⟩,⟨(R u126 Z2386 126),Z5733,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3528,Z6718,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z722 7),(R Z4647 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1763,(R Z5420 u93 93),Z1763,Z1763⟩,⟨Z2655,(R Z5868 u127 127),Z2655,Z2655⟩,⟨Z3758,(R Z6839 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u20 Z976 20),(R Z4816 u93 93),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1993 7),(R Z5524 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2951 121),Z6116,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4018,(R Z7097 u28 28),Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4208,(R (R Z7253 u28 28) u75 75),(R u65 Z20 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4847,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z5549 u93 93),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6212 u75 75),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z247,Z4364,(R Z7755 u28 28),Z247⟩,⟨Z1341,Z5248,Z1341,Z1341⟩,⟨(R u107 Z2271 107),Z5657,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3339,Z6504,Z3339,Z3339⟩⟩,⟨⟨Z555,Z4506,Z555,Z555⟩,⟨(R u80 Z1644 80),(R (R Z5351 u90 90) u127 127),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R (R Z2478 u16 16) u40 40) u64 64),Z5769,(R (R (R Z2478 u16 16) u40 40) u64 64),(R (R (R Z2478 u16 16) u40 40) u64 64)⟩,⟨Z3596,(R Z6755 u75 75),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z817 1),(R Z4696 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u52 Z1828 52),Z5446,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 (R u20 Z2686 20) 52),(R Z5990 u28 28),(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩,⟨Z3833,Z6870,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4258 u90 90) u93 93),Z7490,(R u1 Z36 1)⟩,⟨Z1114,Z4881,Z1114,Z1114⟩,⟨Z2141,(R (R Z5577 u93 93) u117 117),Z2141,Z2141⟩,⟨(R (R Z3094 u28 28) u64 64),Z6292,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4396 u93 93),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1393 u75 75),Z5270,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2294,Z5687,Z2294,Z2294⟩,⟨Z3386,(R Z6560 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z615,(R Z4552 u127 127),Z615,Z615⟩,⟨(R u65 Z1701 65),(R Z5375 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),Z5821,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3645,Z6794,Z3645,Z3645⟩⟩,⟨⟨Z864,(R Z4770 u93 93),Z864,Z864⟩,⟨Z1876,Z5483,Z1876,Z1876⟩,⟨(R u62 Z2792 62),Z6030,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3877,Z6898,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4291 u90 90),Z7575,(R u65 Z70 65)⟩,⟨(R u7 Z1148 7),(R (R Z5194 u90 90) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2183,Z5601,Z2183,Z2183⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6380,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z387,Z4426,Z387,Z387⟩,⟨(R Z1472 u30 30),(R Z5299 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2346,Z5710,Z2346,Z2346⟩,⟨Z3441,Z6644,Z3441,Z3441⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z4628,(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨Z1750,(R (R Z5402 u90 90) u127 127),Z1750,Z1750⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z5843 u117 117),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3715,Z6817,Z3715,Z3715⟩⟩,⟨⟨(R u20 Z926 20),(R Z4793 u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1945 u40 40),(R Z5509 u93 93),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u57 Z2939 57),Z6076,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3992,(R Z6997 u28 28),Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4316 u93 93),Z7622,(R u20 Z161 20)⟩,⟨(R Z1206 u56 56),(R Z5223 u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u107 (R Z2241 u75 75) 107),Z5630,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R Z3235 u64 64),Z6428,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4466 u127 127),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5328 u90 90) u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z5738,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3550,Z6724,Z3550,Z3550⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4655,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1788,(R Z5425 u93 93),Z1788,Z1788⟩,⟨Z2659,Z5918,Z2659,Z2659⟩,⟨Z3763,(R Z6844 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u52 (R u20 Z983 20) 52),(R Z4821 u93 93),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5528 u93 93) u117 117),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2955 121),Z6128,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4023,Z7104,Z4023,Z4023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4224,Z7308,(R u65 Z24 65)⟩,⟨Z1082,Z4854,Z1082,Z1082⟩,⟨(R u57 Z2089 57),(R Z5561 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3020 57),Z6238,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4372 u93 93),Z7822,(R Z271 u14 14)⟩,⟨Z1359,Z5253,Z1359,Z1359⟩,⟨(R u107 Z2275 107),Z5664,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3353,Z6518,Z3353,Z3353⟩⟩,⟨⟨(R u80 Z583 80),Z4516,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u80 Z1652 80),(R Z5357 u90 90),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u104 (R u80 Z2489 80) 104),Z5774,(R u104 (R u80 Z2489 80) 104),(R u104 (R u80 Z2489 80) 104)⟩,⟨Z3613,(R Z6760 u75 75),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z828 1),(R Z4706 u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u52 Z1838 52),Z5452,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2732,Z5998,Z2732,Z2732⟩,⟨Z3858,(R Z6884 u75 75),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4264 u90 90),Z7501,(R u1 Z42 1)⟩,⟨(R Z1126 u118 118),(R Z4885 u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2151,(R (R (R Z5583 u93 93) u117 117) u127 127),Z2151,Z2151⟩,⟨(R Z3119 u116 116),Z6356,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4403 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1439,(R Z5276 u127 127),Z1439,Z1439⟩,⟨Z2308,(R Z5692 u127 127),Z2308,Z2308⟩,⟨Z3413,Z6576,Z3413,Z3413⟩⟩,⟨⟨Z625,Z4562,Z625,Z625⟩,⟨Z1723,(R Z5380 u90 90),Z1723,Z1723⟩,⟨(R u121 Z2542 121),Z5826,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3663,Z6799,Z3663,Z3663⟩⟩,⟨⟨(R u20 Z879 20),Z4778,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1893,Z5488,Z1893,Z1893⟩,⟨(R Z2849 u56 56),Z6046,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3881,Z6919,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4296 u90 90),(R Z7589 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5198 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2188,Z5606,Z2188,Z2188⟩,⟨(R u126 Z3200 126),Z6400,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4439,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1553,Z5305,Z1553,Z1553⟩,⟨(R u62 Z2356 62),Z5715,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3447,Z6664,Z3447,Z3447⟩⟩,⟨⟨(R u80 (R u78 Z693 78) 80),(R Z4635 u117 117),(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨Z1755,(R (R Z5407 u90 90) u127 127),Z1755,Z1755⟩,⟨Z2613,(R (R Z5849 u117 117) u127 127),Z2613,Z2613⟩,⟨Z3735,Z6822,Z3735,Z3735⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4798 u90 90) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z1954 104),(R Z5514 u93 93),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z2943 57),Z6086,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3998,(R Z7039 u75 75),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4330,(R Z7648 u28 28),(R (R Z190 u72 72) u84 84)⟩,⟨(R u120 Z1223 120),(R Z5228 u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2255,(R Z5634 u117 117),Z2255,Z2255⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6448,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R Z490 u90 90),Z4476,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R (R Z5336 u90 90) u93 93) u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2411,Z5745,Z2411,Z2411⟩,⟨Z3568,Z6735,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z751 71),Z4668,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 Z1796 107),(R (R Z5430 u93 93) u127 127),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2663 u116 116),Z5960,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3780,Z6850,Z3780,Z3780⟩⟩,⟨⟨Z1023,Z4826,Z1023,Z1023⟩,⟨(R u71 Z2016 71),(R Z5534 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2959 121),Z6148,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4030,(R Z7133 u28 28),Z4030,Z4030⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4192 u90 90),(R Z7203 u75 75),(R u1 Z13 1)⟩,⟨Z1044,Z4838,Z1044,Z1044⟩,⟨(R u71 Z2023 71),(R Z5540 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2964 121),(R Z6184 u75 75),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4346,(R Z7733 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1248 57),Z5237,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2260,Z5641,Z2260,Z2260⟩,⟨Z3322,Z6472,Z3322,Z3322⟩⟩,⟨⟨(R Z516 u43 43),Z4490,(R Z516 u43 43),(R Z516 u43 43)⟩,⟨(R u80 Z1635 80),(R Z5342 u90 90),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u107 Z2434 107),Z5761,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3575,Z6741,Z3575,Z3575⟩⟩,⟨⟨(R u80 Z791 80),Z4686,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1814,Z5436,Z1814,Z1814⟩,⟨(R u52 (R u20 Z2670 20) 52),Z5976,(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩,⟨Z3805,Z6857,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4236,Z7325,(R u65 Z29 65)⟩,⟨(R Z1098 u30 30),Z4863,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2119 121),(R Z5567 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3046 121),(R Z6256 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4380 u93 93),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1372,Z5261,Z1372,Z1372⟩,⟨Z2280,Z5670,Z2280,Z2280⟩,⟨Z3375,(R Z6536 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z588,Z4534,Z588,Z588⟩,⟨(R u1 Z1672 1),(R Z5363 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u104 Z2497 104),Z5781,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3619,Z6768,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z847 65),(R Z4716 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1855 104),(R Z5463 u127 127),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2744,Z6008,Z2744,Z2744⟩,⟨Z3864,Z6890,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4272 u90 90),Z7515,(R u65 Z63 65)⟩,⟨(R u7 Z1135 7),(R Z4893 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2162,Z5592,Z2162,Z2162⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6364 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4415 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1445 u84 84),(R Z5291 u127 127),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2319,(R Z5698 u117 117),Z2319,Z2319⟩,⟨Z3425,Z6602,Z3425,Z3425⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z4582,(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1736,(R (R Z5393 u90 90) u117 117),Z1736,Z1736⟩,⟨Z2566,(R Z5833 u117 117),Z2566,Z2566⟩,⟨Z3675,(R Z6808 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4784 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),Z5497,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 (R u104 Z2912 104) 120),Z6060,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩,⟨Z3966,Z6931,Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4308 u90 90),(R Z7596 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5207 u90 90) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2223 107),Z5612,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u126 Z3209 126),(R Z6410 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z440,Z4448,Z440,Z440⟩,⟨Z1568,(R Z5315 u90 90),Z1568,Z1568⟩,⟨(R u126 Z2380 126),Z5730,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3519,Z6713,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z716 7),Z4644,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1760,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1760,Z1760⟩,⟨Z2632,(R (R Z5859 u117 117) u127 127),Z2632,Z2632⟩,⟨Z3753,Z6831,Z3753,Z3753⟩⟩,⟨⟨(R u20 Z971 20),(R Z4809 u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1977,(R (R Z5520 u93 93) u127 127),Z1977,Z1977⟩,⟨(R u57 Z2948 57),(R Z6104 u75 75),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z4010,Z7086,Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4200 u93 93),(R Z7224 u75 75),(R u1 Z17 1)⟩,⟨(R Z1072 u117 117),Z4843,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z5545 u93 93),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6196 u28 28) u75 75),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4355 u117 117),(R Z7740 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5243 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2266 u43 43),(R Z5648 u117 117),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3331,(R Z6494 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z546,Z4496,Z546,Z546⟩,⟨(R u80 Z1640 80),(R Z5347 u90 90),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2454,Z5766,Z2454,Z2454⟩,⟨Z3593,(R Z6748 u75 75),Z3593,Z3593⟩⟩,⟨⟨(R u80 (R Z809 u72 72) 80),(R Z4692 u127 127),(R u80 (R Z809 u72 72) 80),(R u80 (R Z809 u72 72) 80)⟩,⟨Z1822,Z5441,Z1822,Z1822⟩,⟨(R u52 Z2680 52),Z5984,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3824,Z6865,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4251 u127 127),(R Z7358 u28 28),(R u65 Z33 65)⟩,⟨Z1105,Z4877,Z1105,Z1105⟩,⟨(R u121 Z2126 121),(R Z5572 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3059 121),Z6272,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4390 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1390 u75 75),Z5266,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2286,(R Z5683 u117 117),Z2286,Z2286⟩,⟨Z3382,(R Z6548 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z592,Z4547,Z592,Z592⟩,⟨(R u65 Z1695 65),(R Z5371 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,(R Z5788 u127 127),Z2507,Z2507⟩,⟨Z3641,Z6773,Z3641,Z3641⟩⟩,⟨⟨(R u65 Z854 65),(R Z4731 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1868 u116 116),Z5471,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u62 Z2781 62),Z6020,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3874,Z6894,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4284 u90 90),(R Z7568 u28 28),(R u65 Z67 65)⟩,⟨(R u7 Z1143 7),(R (R Z4900 u117 117) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2175,(R Z5597 u127 127),Z2175,Z2175⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6374,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4420 u93 93) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1469 u30 30),Z5296,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2342,(R (R Z5704 u117 117) u127 127),Z2342,Z2342⟩,⟨Z3433,Z6620,Z3433,Z3433⟩⟩,⟨⟨(R u78 Z683 78),(R Z4587 u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1744,(R Z5398 u90 90),Z1744,Z1744⟩,⟨(R u52 Z2576 52),(R Z5839 u117 117),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3710,Z6812,Z3710,Z3710⟩⟩,⟨⟨Z917,(R Z4789 u90 90),Z917,Z917⟩,⟨Z1924,(R Z5504 u117 117),Z1924,Z1924⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6068,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,⟨(R Z3986 u90 90),(R Z6961 u28 28),(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4313 u93 93),Z7605,(R u20 Z158 20)⟩,⟨Z1182,Z5217,Z1182,Z1182⟩,⟨(R u107 (R Z2238 u75 75) 107),Z5625,(R u107 (R Z2238 u75 75) 107),(R u107 (R Z2238 u75 75) 107)⟩,⟨(R Z3232 u64 64),Z6418,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z462 u14 14),Z4462,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1584,(R (R Z5323 u90 90) u117 117),Z1584,Z1584⟩,⟨(R u126 Z2388 126),(R Z5734 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3530,Z6720,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z723 7),(R Z4648 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1764,(R Z5421 u93 93),Z1764,Z1764⟩,⟨Z2656,(R (R Z5871 u117 117) u127 127),Z2656,Z2656⟩,⟨Z3759,(R Z6840 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u52 (R u20 Z977 20) 52),(R Z4818 u93 93),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R u7 Z1995 7),(R Z5525 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2952 121),Z6120,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4019,Z7098,Z4019,Z4019⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4214,(R Z7258 u75 75),(R u65 Z21 65)⟩,⟨Z1076,(R Z4848 u127 127),Z1076,Z1076⟩,⟨(R u120 (R u104 Z2073 104) 120),(R (R Z5550 u93 93) u127 127),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6218 u75 75),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4366 u127 127),(R Z7763 u28 28),(R Z268 u14 14)⟩,⟨Z1352,Z5250,Z1352,Z1352⟩,⟨(R u107 Z2272 107),(R Z5659 u117 117),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3341,Z6506,Z3341,Z3341⟩⟩,⟨⟨Z561,Z4508,Z561,Z561⟩,⟨(R u80 Z1649 80),(R Z5353 u90 90),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R (R Z2479 u16 16) u40 40) u64 64),(R Z5770 u117 117),(R (R (R Z2479 u16 16) u40 40) u64 64),(R (R (R Z2479 u16 16) u40 40) u64 64)⟩,⟨Z3608,(R Z6756 u75 75),Z3608,Z3608⟩⟩,⟨⟨(R u1 Z819 1),Z4702,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u52 Z1832 52),Z5447,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2722,(R Z5992 u28 28),Z2722,Z2722⟩,⟨Z3835,Z6871,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4259 u90 90) u93 93),(R Z7491 u28 28),(R u1 Z37 1)⟩,⟨Z1119,(R Z4882 u127 127),Z1119,Z1119⟩,⟨Z2143,(R Z5579 u93 93),Z2143,Z2143⟩,⟨Z3107,Z6350,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z315 7),(R Z4399 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1426,Z5271,Z1426,Z1426⟩,⟨Z2295,Z5688,Z2295,Z2295⟩,⟨Z3388,(R Z6566 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z620 u14 14),Z4558,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u65 Z1704 65),(R Z5376 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2521 57),(R Z5822 u127 127),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3647,Z6795,Z3647,Z3647⟩⟩,⟨⟨Z869,Z4772,Z869,Z869⟩,⟨Z1879,(R Z5484 u117 117),Z1879,Z1879⟩,⟨Z2825,Z6032,Z2825,Z2825⟩,⟨Z3878,Z6900,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4292 u90 90),(R Z7578 u28 28),(R u65 Z71 65)⟩,⟨(R u7 Z1149 7),(R Z5195 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2185,Z5602,Z2185,Z2185⟩,⟨(R u126 Z3195 126),Z6386,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4428,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1541 126),Z5301,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2348,Z5711,Z2348,Z2348⟩,⟨Z3443,Z6650,Z3443,Z3443⟩⟩,⟨⟨(R u80 (R u78 Z690 78) 80),Z4630,(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨Z1752,(R Z5403 u90 90),Z1752,Z1752⟩,⟨(R (R Z2608 u116 116) u118 118),Z5845,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3729,(R Z6819 u28 28),Z3729,Z3729⟩⟩,⟨⟨Z943,(R Z4794 u90 90),Z943,Z943⟩,⟨(R Z1950 u40 40),(R Z5510 u93 93),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u57 Z2940 57),Z6077,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z3994 u93 93),Z7003,(R Z3994 u93 93),(R Z3994 u93 93)⟩⟩⟩,⟨⟨⟨Z163,Z4318,Z7637,Z163⟩,⟨Z1210,(R Z5224 u93 93),Z1210,Z1210⟩,⟨Z2242,(R Z5631 u127 127),Z2242,Z2242⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6436,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4467 u127 127),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5330 u90 90) u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z5739 u117 117),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3563,Z6727,Z3563,Z3563⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4660 u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1789 u43 43),(R Z5426 u93 93),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2660 u116 116),Z5930,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3764,(R Z6845 u28 28),Z3764,Z3764⟩⟩,⟨⟨(R u52 (R u20 Z986 20) 52),(R (R Z4822 u93 93) u117 117),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5530 u93 93),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2956 121),(R Z6130 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4024,(R Z7128 u28 28),Z4024,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4228,Z7309,(R u65 Z25 65)⟩,⟨Z1083,Z4857,Z1083,Z1083⟩,⟨(R u57 Z2091 57),(R (R Z5562 u93 93) u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3022 57),Z6240,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4374 u93 93),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1360,(R Z5254 u117 117),Z1360,Z1360⟩,⟨(R u107 Z2276 107),Z5665,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3355,Z6520,Z3355,Z3355⟩⟩,⟨⟨(R u80 Z584 80),Z4523,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1654,(R Z5358 u90 90),Z1654,Z1654⟩,⟨(R u80 Z2490 80),(R Z5775 u117 117),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3614,(R Z6761 u75 75),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z830 1),(R Z4707 u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u104 Z1845 104),(R Z5453 u127 127),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2735,Z6000,Z2735,Z2735⟩,⟨Z3859,Z6885,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4266 u90 90),(R Z7502 u28 28),(R u1 Z43 1)⟩,⟨(R Z1127 u118 118),Z4887,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2157,(R (R Z5586 u93 93) u127 127),Z2157,Z2157⟩,⟨Z3120,Z6358,Z3120,Z3120⟩⟩,⟨⟨(R u71 Z326 71),(R Z4404 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5285,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2310,Z5693,Z2310,Z2310⟩,⟨Z3415,Z6580,Z3415,Z3415⟩⟩,⟨⟨(R u78 Z626 78),Z4564,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1724,(R (R Z5381 u90 90) u127 127),Z1724,Z1724⟩,⟨(R u121 Z2547 121),(R Z5827 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3665,Z6802,Z3665,Z3665⟩⟩,⟨⟨Z882,Z4779,Z882,Z882⟩,⟨Z1894,Z5489,Z1894,Z1894⟩,⟨(R Z2850 u56 56),Z6048,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3882,Z6920,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4298 u90 90) u117 117),(R Z7590 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5200 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2216 107),(R Z5607 u127 127),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u126 Z3202 126),Z6404,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4440,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1554,(R Z5306 u127 127),Z1554,Z1554⟩,⟨(R u62 Z2360 62),(R Z5716 u127 127),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3501,Z6672,Z3501,Z3501⟩⟩,⟨⟨(R u78 Z695 78),(R Z4636 u117 117),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1756,(R (R Z5408 u90 90) u117 117),Z1756,Z1756⟩,⟨(R u52 Z2619 52),(R Z5852 u127 127),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3737,Z6823,Z3737,Z3737⟩⟩,⟨⟨(R Z966 u84 84),(R Z4799 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1957,(R Z5515 u93 93),Z1957,Z1957⟩,⟨(R u57 Z2944 57),Z6090,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z4002,(R (R Z7043 u28 28) u75 75),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4332,Z7654,(R Z191 u84 84)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R Z5231 u93 93) u117 117),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2256,Z5636,Z2256,Z2256⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6452,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z496,Z4482,Z496,Z496⟩,⟨Z1606,(R (R Z5338 u90 90) u93 93),Z1606,Z1606⟩,⟨Z2415,(R Z5746 u127 127),Z2415,Z2415⟩,⟨Z3569,Z6737,Z3569,Z3569⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),(R Z4670 u127 127),(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨Z1797,Z5431,Z1797,Z1797⟩,⟨(R Z2664 u116 116),(R Z5962 u75 75),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3782,Z6852,Z3782,Z3782⟩⟩,⟨⟨Z1027,Z4831,Z1027,Z1027⟩,⟨(R u71 Z2018 71),(R Z5535 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2960 121),Z6160,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4031,Z7138,Z4031,Z4031⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4196,(R Z7204 u75 75),(R u1 Z14 1)⟩,⟨Z1046,Z4839,Z1046,Z1046⟩,⟨(R u104 Z2058 104),(R (R Z5541 u93 93) u127 127),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z2965,(R Z6188 u75 75),Z2965,Z2965⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4350,(R Z7734 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1276 121),Z5240,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2261,(R Z5642 u127 127),Z2261,Z2261⟩,⟨Z3323,Z6480,Z3323,Z3323⟩⟩,⟨⟨(R Z517 u43 43),Z4492,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1637,(R Z5344 u90 90),Z1637,Z1637⟩,⟨(R u107 Z2438 107),Z5762,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3579,Z6742,Z3579,Z3579⟩⟩,⟨⟨(R u80 (R u78 Z796 78) 80),Z4687,(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨Z1818,Z5437,Z1818,Z1818⟩,⟨(R u52 Z2674 52),Z5978,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3806,Z6859,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4240 u117 117),Z7326,(R u65 Z30 65)⟩,⟨(R Z1101 u30 30),(R Z4864 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5568 u93 93) u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6260,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4382 u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1376,Z5262,Z1376,Z1376⟩,⟨Z2282,(R Z5671 u127 127),Z2282,Z2282⟩,⟨Z3376,(R Z6538 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u80 Z589 80),Z4536,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u65 Z1689 65),(R Z5365 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u104 (R u80 Z2498 80) 104),(R Z5782 u127 127),(R u104 (R u80 Z2498 80) 104),(R u104 (R u80 Z2498 80) 104)⟩,⟨Z3620,(R Z6769 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4718 u117 117) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1857 104),Z5466,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2745,Z6014,Z2745,Z2745⟩,⟨Z3866,(R Z6891 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4274 u90 90),Z7516,(R u65 Z64 65)⟩,⟨(R u7 Z1137 7),(R Z4894 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2167,Z5593,Z2167,Z2167⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6366,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4416 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5292,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2320,Z5700,Z2320,Z2320⟩,⟨Z3427,Z6604,Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z4583,(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1740,(R Z5395 u90 90),Z1740,Z1740⟩,⟨Z2567,(R (R Z5834 u117 117) u127 127),Z2567,Z2567⟩,⟨Z3677,Z6809,Z3677,Z3677⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4785 u90 90) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),(R Z5498 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u120 Z2913 120),(R Z6062 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩,⟨Z3982,Z6948,Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4310 u90 90) u127 127),Z7598,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1174 71),Z5210,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2226 107),(R Z5613 u117 117),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6411 u28 28),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z450,Z4450,Z450,Z450⟩,⟨Z1569,(R Z5317 u90 90),Z1569,Z1569⟩,⟨(R u126 Z2382 126),(R Z5731 u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3524,(R Z6714 u75 75),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z719 7),(R Z4645 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1761,(R (R Z5417 u90 90) u127 127),Z1761,Z1761⟩,⟨Z2651,(R Z5862 u127 127),Z2651,Z2651⟩,⟨Z3754,Z6832,Z3754,Z3754⟩⟩,⟨⟨(R u20 Z973 20),(R Z4814 u93 93),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1990 7),(R Z5521 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2949 121),Z6108,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4012,Z7089,Z4012,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4203,(R (R Z7248 u28 28) u75 75),(R u1 Z18 1)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4844,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z5546 u93 93),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6200 u75 75),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4356 u117 117),(R Z7750 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1312 u28 28),Z5245,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2269 107),(R (R Z5649 u117 117) u127 127),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3333,(R Z6496 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z548,(R Z4498 u117 117),Z548,Z548⟩,⟨(R u80 Z1642 80),(R (R Z5348 u90 90) u117 117),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z5767 u127 127),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3594,(R Z6752 u75 75),Z3594,Z3594⟩⟩,⟨⟨Z811,(R Z4694 u117 117),Z811,Z811⟩,⟨(R u52 Z1826 52),Z5443,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 (R u20 Z2681 20) 52),Z5986,(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩,⟨Z3825,Z6866,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4254 u90 90),Z7367,(R u65 Z34 65)⟩,⟨Z1108,Z4878,Z1108,Z1108⟩,⟨(R u121 Z2128 121),(R Z5575 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6280,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4391 u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1391 u75 75),(R Z5267 u127 127),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2287,Z5685,Z2287,Z2287⟩,⟨Z3384,(R Z6554 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z596 u75 75),Z4548,(R Z596 u75 75),(R Z596 u75 75)⟩,⟨(R u65 Z1698 65),(R (R Z5372 u90 90) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2509 57),Z5817,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,Z6776,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z856 65),(R Z4732 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,Z5481,Z1871,Z1871⟩,⟨(R u62 Z2789 62),Z6026,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3875,Z6895,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4288 u90 90),Z7569,(R u65 Z68 65)⟩,⟨(R u7 Z1145 7),(R Z4903 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2177,Z5598,Z2177,Z2177⟩,⟨(R u62 Z3188 62),Z6376,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4422,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1470 u30 30),(R Z5297 u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2344,(R Z5707 u127 127),Z2344,Z2344⟩,⟨Z3434,Z6632,Z3434,Z3434⟩⟩,⟨⟨(R u78 Z684 78),Z4623,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1746,(R (R Z5399 u90 90) u117 117),Z1746,Z1746⟩,⟨Z2585,Z5841,Z2585,Z2585⟩,⟨Z3712,Z6814,Z3712,Z3712⟩⟩,⟨⟨(R u20 Z919 20),(R Z4791 u90 90),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1931,(R (R Z5505 u117 117) u127 127),Z1931,Z1931⟩,⟨(R u57 Z2933 57),Z6070,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨(R Z3988 u90 90),Z6965,(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩⟩,⟨⟨⟨Z159,(R Z4314 u93 93),Z7612,Z159⟩,⟨(R u20 Z1193 20),(R Z5218 u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u107 (R Z2239 u75 75) 107),Z5626,(R u107 (R Z2239 u75 75) 107),(R u107 (R Z2239 u75 75) 107)⟩,⟨(R Z3233 u64 64),Z6422,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z467 78),Z4463,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1585,(R Z5325 u90 90),Z1585,Z1585⟩,⟨(R u126 (R u78 Z2390 78) 126),Z5736,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3531,(R Z6721 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z725 7),Z4650,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,(R Z5423 u93 93),Z1765,Z1765⟩,⟨Z2657,Z5906,Z2657,Z2657⟩,⟨Z3760,(R Z6841 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R u52 (R u20 Z980 20) 52),(R Z4819 u93 93),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R u7 Z1996 7),(R Z5526 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2953 121),Z6124,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4020,Z7100,Z4020,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4215,(R Z7262 u75 75),(R u65 Z22 65)⟩,⟨Z1077,Z4851,Z1077,Z1077⟩,⟨(R u104 (R Z2078 u72 72) 104),(R Z5559 u93 93),(R u104 (R Z2078 u72 72) 104),(R u104 (R Z2078 u72 72) 104)⟩,⟨Z3018,(R Z6224 u75 75),Z3018,Z3018⟩⟩,⟨⟨(R Z269 u14 14),(R Z4370 u93 93),(R Z7765 u28 28),(R Z269 u14 14)⟩,⟨Z1353,Z5251,Z1353,Z1353⟩,⟨(R u107 Z2273 107),Z5661,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3351,Z6508,Z3351,Z3351⟩⟩,⟨⟨(R (R Z567 u16 16) u28 28),(R Z4510 u127 127),(R (R Z567 u16 16) u28 28),(R (R Z567 u16 16) u28 28)⟩,⟨Z1650,(R Z5355 u90 90),Z1650,Z1650⟩,⟨(R (R (R Z2480 u16 16) u40 40) u64 64),Z5772,(R (R (R Z2480 u16 16) u40 40) u64 64),(R (R (R Z2480 u16 16) u40 40) u64 64)⟩,⟨Z3610,(R Z6757 u75 75),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z823 1),Z4703,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1833,Z5448,Z1833,Z1833⟩,⟨Z2723,Z5994,Z2723,Z2723⟩,⟨Z3837,Z6878,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4260 u90 90) u93 93),Z7492,(R u1 Z39 1)⟩,⟨(R Z1124 u118 118),Z4883,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2145,(R (R Z5580 u93 93) u127 127),Z2145,Z2145⟩,⟨Z3116,Z6352,Z3116,Z3116⟩⟩,⟨⟨(R u7 Z317 7),(R Z4400 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1427,(R Z5273 u117 117),Z1427,Z1427⟩,⟨Z2299,(R Z5689 u117 117),Z2299,Z2299⟩,⟨Z3390,(R Z6568 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z621 u14 14),Z4559,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1706,(R Z5377 u90 90),Z1706,Z1706⟩,⟨(R u121 Z2535 121),Z5823,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3649,(R Z6796 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u20 Z875 20),Z4774,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1885,Z5486,Z1885,Z1885⟩,⟨Z2836,Z6038,Z2836,Z2836⟩,⟨Z3879,(R Z6911 u75 75),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z87,(R Z4294 u90 90),Z7581,Z87⟩,⟨(R u71 Z1158 71),(R Z5196 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2186,Z5603,Z2186,Z2186⟩,⟨(R u126 Z3198 126),Z6390,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4430,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5302 u127 127),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u62 Z2351 62),Z5712,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3445,Z6652,Z3445,Z3445⟩⟩,⟨⟨(R u80 (R u78 Z691 78) 80),Z4631,(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨Z1753,(R (R Z5404 u90 90) u117 117),Z1753,Z1753⟩,⟨(R Z2611 u118 118),(R Z5846 u127 127),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3732,Z6820,Z3732,Z3732⟩⟩,⟨⟨Z958,(R (R Z4795 u90 90) u117 117),Z958,Z958⟩,⟨(R u104 Z1951 104),(R Z5511 u93 93),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2941 57),Z6078,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z3995 u93 93),Z7024,(R Z3995 u93 93),(R Z3995 u93 93)⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z4322,(R Z7645 u28 28),(R (R Z188 u72 72) u84 84)⟩,⟨(R u120 Z1212 120),(R Z5225 u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2253,Z5632,Z2253,Z2253⟩,⟨(R u126 Z3302 126),Z6440,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z481,Z4472,Z481,Z481⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5333 u90 90) u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2401,Z5741,Z2401,Z2401⟩,⟨Z3564,Z6732,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z745 71),Z4666,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1790 u43 43),(R (R Z5427 u93 93) u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2661 u116 116),Z5956,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3775,(R Z6847 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u52 (R u20 Z989 20) 52),(R Z4824 u93 93),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z5531 u93 93) u127 127),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2957 121),(R Z6132 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4026,(R Z7130 u28 28),Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4230,Z7320,(R u65 Z26 65)⟩,⟨Z1086,Z4860,Z1086,Z1086⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5564 u93 93),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3029 57),Z6244,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4375 u93 93),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1363 u28 28),Z5256,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2277 107),Z5666,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3359,Z6524,Z3359,Z3359⟩⟩,⟨⟨(R u80 Z585 80),Z4524,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1659,(R (R Z5359 u90 90) u117 117),Z1659,Z1659⟩,⟨(R u104 Z2491 104),Z5777,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3615,(R Z6763 u75 75),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z840 65),(R Z4708 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1848,Z5456,Z1848,Z1848⟩,⟨Z2740,Z6002,Z2740,Z2740⟩,⟨Z3860,Z6887,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4267 u90 90),Z7503,(R u1 Z44 1)⟩,⟨(R Z1128 u118 118),Z4889,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2159,Z5588,Z2159,Z2159⟩,⟨(R Z3121 u116 116),Z6360,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4406 u93 93) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5286,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2313,(R Z5694 u117 117),Z2313,Z2313⟩,⟨Z3420,Z6588,Z3420,Z3420⟩⟩,⟨⟨(R u78 Z629 78),Z4570,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1726,(R Z5390 u90 90),Z1726,Z1726⟩,⟨(R u121 Z2548 121),(R Z5828 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3666,Z6805,Z3666,Z3666⟩⟩,⟨⟨Z897,(R Z4780 u117 117),Z897,Z897⟩,⟨Z1897,(R Z5490 u117 117),Z1897,Z1897⟩,⟨(R u120 Z2857 120),Z6052,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3883,Z6923,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4300 u90 90) u117 117),(R Z7591 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5201 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2217 107),Z5609,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u126 Z3203 126),Z6406,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4443,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1557,(R Z5308 u117 117),Z1557,Z1557⟩,⟨(R u62 Z2362 62),Z5725,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3503,Z6692,Z3503,Z3503⟩⟩,⟨⟨(R u78 Z696 78),Z4641,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1757,(R Z5410 u90 90),Z1757,Z1757⟩,⟨(R u52 Z2620 52),Z5855,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3738,Z6826,Z3738,Z3738⟩⟩,⟨⟨(R Z967 u84 84),Z4801,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z1961 104),(R Z5516 u93 93),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z2945 57),Z6092,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4004,(R Z7058 u28 28),Z4004,Z4004⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z4338,(R Z7688 u28 28),(R (R Z192 u72 72) u84 84)⟩,⟨Z1235,(R Z5233 u93 93),Z1235,Z1235⟩,⟨Z2257,(R Z5637 u127 127),Z2257,Z2257⟩,⟨(R u126 Z3306 126),(R Z6456 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z499,Z4484,Z499,Z499⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5339 u90 90) u93 93) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2423 u43 43),(R Z5748 u117 117),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3570,(R Z6738 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u80 (R u78 Z787 78) 80),Z4674,(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨(R u107 Z1799 107),Z5432,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2665,(R Z5964 u75 75),Z2665,Z2665⟩,⟨Z3783,Z6853,Z3783,Z3783⟩⟩,⟨⟨Z1030,Z4832,Z1030,Z1030⟩,⟨(R u71 Z2019 71),(R Z5536 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),Z6168,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4042,Z7141,Z4042,Z4042⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4197 u93 93),(R (R Z7217 u28 28) u75 75),(R u1 Z15 1)⟩,⟨Z1047,Z4841,Z1047,Z1047⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z5543 u93 93),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6192 u75 75),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4352,(R Z7735 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1277 121),Z5241,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2262,Z5645,Z2262,Z2262⟩,⟨Z3326,Z6484,Z3326,Z3326⟩⟩,⟨⟨(R Z518 u43 43),Z4494,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u80 Z1638 80),(R Z5345 u90 90),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u107 Z2440 107),Z5763,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3589,Z6744,Z3589,Z3589⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),Z4688,(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨Z1820,Z5438,Z1820,Z1820⟩,⟨(R u52 (R u20 Z2675 20) 52),Z5980,(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩,⟨Z3809,Z6862,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4247,Z7329,(R u65 Z31 65)⟩,⟨(R Z1102 u30 30),Z4866,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5570 u93 93),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3048 121),Z6264,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4383 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1388 u75 75),Z5263,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2283,Z5681,Z2283,Z2283⟩,⟨Z3378,(R Z6542 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u80 Z590 80),(R Z4540 u117 117),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u65 Z1692 65),(R Z5366 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u80 Z2499 80),(R Z5784 u117 117),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3632,Z6770,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4720 u117 117) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1859,Z5468,Z1859,Z1859⟩,⟨(R u62 Z2777 62),Z6016,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3868,Z6892,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4275 u90 90),(R Z7522 u28 28),(R u65 Z65 65)⟩,⟨(R u7 Z1139 7),Z4896,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2171,(R Z5594 u117 117),Z2171,Z2171⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6368,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4418 u93 93) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1459,Z5293,Z1459,Z1459⟩,⟨Z2336,(R Z5701 u127 127),Z2336,Z2336⟩,⟨Z3428,Z6608,Z3428,Z3428⟩⟩,⟨⟨(R u80 (R u78 Z681 78) 80),Z4584,(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨Z1741,(R (R Z5396 u90 90) u127 127),Z1741,Z1741⟩,⟨(R u52 Z2572 52),(R Z5837 u127 127),(R u52 Z2572 52),(R u52 Z2572 52)⟩,⟨Z3707,Z6810,Z3707,Z3707⟩⟩,⟨⟨(R Z915 u90 90),(R Z4787 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1922 u117 117),(R Z5499 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6064 u28 28),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3983,Z6950,Z3983,Z3983⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4311 u90 90) u127 127),Z7599,Z141⟩,⟨(R u71 Z1175 71),Z5214,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2236 107),Z5615,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3229,(R Z6412 u28 28),Z3229,Z3229⟩⟩,⟨⟨Z456,Z4452,Z456,Z456⟩,⟨Z1574,(R Z5320 u90 90),Z1574,Z1574⟩,⟨(R u126 (R u78 Z2384 78) 126),Z5732,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3527,Z6715,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z720 7),(R Z4646 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1762,(R Z5419 u93 93),Z1762,Z1762⟩,⟨Z2652,(R Z5864 u117 117),Z2652,Z2652⟩,⟨Z3756,Z6835,Z3756,Z3756⟩⟩,⟨⟨(R u52 (R u20 Z974 20) 52),(R Z4815 u93 93),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨(R u7 Z1992 7),(R Z5522 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2950 121),Z6114,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4017,Z7096,Z4017,Z4017⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4206,(R (R Z7249 u28 28) u75 75),(R u65 Z19 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4845 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u120 (R u104 Z2068 104) 120),(R (R Z5547 u93 93) u117 117),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6202 u75 75),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4362,(R Z7753 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5247,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2270 107),(R Z5652 u127 127),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3337,Z6500,Z3337,Z3337⟩⟩,⟨⟨Z550,(R Z4500 u117 117),Z550,Z550⟩,⟨Z1643,(R Z5350 u90 90),Z1643,Z1643⟩,⟨(R (R Z2477 u16 16) u64 64),Z5768,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3595,(R (R Z6754 u28 28) u75 75),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z814 1),(R Z4695 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1827,Z5444,Z1827,Z1827⟩,⟨(R u52 (R u20 Z2682 20) 52),Z5988,(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩,⟨Z3830,Z6868,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z35,(R Z4256 u90 90),Z7489,Z35⟩,⟨Z1113,(R Z4879 u117 117),Z1113,Z1113⟩,⟨Z2136,(R (R Z5576 u93 93) u127 127),Z2136,Z2136⟩,⟨Z3071,Z6284,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z309 7),(R Z4392 u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1392 u75 75),Z5269,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2288,(R Z5686 u127 127),Z2288,Z2288⟩,⟨Z3385,(R Z6556 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z599,(R Z4551 u127 127),Z599,Z599⟩,⟨(R u65 Z1700 65),(R Z5374 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2512 57),(R Z5819 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3644,Z6793,Z3644,Z3644⟩⟩,⟨⟨Z859,(R Z4768 u90 90),Z859,Z859⟩,⟨Z1873,Z5482,Z1873,Z1873⟩,⟨(R u62 Z2790 62),Z6028,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3876,Z6897,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4290 u90 90),Z7572,(R u65 Z69 65)⟩,⟨(R u7 Z1146 7),(R Z5193 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2180,Z5600,Z2180,Z2180⟩,⟨(R u62 Z3191 62),Z6378,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4424,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1471 u30 30),Z5298,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2345,Z5709,Z2345,Z2345⟩,⟨Z3437,Z6638,Z3437,Z3437⟩⟩,⟨⟨(R u78 Z687 78),Z4624,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1749,(R Z5401 u90 90),Z1749,Z1749⟩,⟨Z2596,(R Z5842 u127 127),Z2596,Z2596⟩,⟨Z3713,Z6815,Z3713,Z3713⟩⟩,⟨⟨(R u20 Z922 20),(R Z4792 u90 90),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1943,(R Z5508 u127 127),Z1943,Z1943⟩,⟨(R u57 Z2938 57),Z6074,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3990,Z6976,Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4315 u93 93),Z7614,(R u20 Z160 20)⟩,⟨(R u20 Z1199 20),(R Z5222 u93 93),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u107 (R Z2240 u75 75) 107),Z5627,(R u107 (R Z2240 u75 75) 107),(R u107 (R Z2240 u75 75) 107)⟩,⟨(R Z3234 u64 64),Z6424,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z470,Z4464,Z470,Z470⟩,⟨(R Z1600 u93 93),(R (R Z5326 u90 90) u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 Z2391 126),(R Z5737 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3534,Z6722,Z3534,Z3534⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4654,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1787 u43 43),(R Z5424 u93 93),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2658,Z5910,Z2658,Z2658⟩,⟨Z3762,(R Z6842 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R u20 Z982 20),(R Z4820 u93 93),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1997 7),(R Z5527 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2954 121),Z6126,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4022,Z7103,Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4216,(R Z7264 u75 75),(R u65 Z23 65)⟩,⟨Z1079,Z4853,Z1079,Z1079⟩,⟨Z2083,(R Z5560 u93 93),Z2083,Z2083⟩,⟨(R u57 Z3019 57),(R Z6232 u75 75),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z270,(R Z4371 u93 93),Z7799,Z270⟩,⟨Z1358,Z5252,Z1358,Z1358⟩,⟨(R u107 Z2274 107),(R Z5662 u127 127),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3352,Z6512,Z3352,Z3352⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4514,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u80 Z1651 80),(R Z5356 u90 90),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u104 Z2485 104),(R Z5773 u127 127),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3611,(R Z6758 u75 75),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z825 1),Z4704,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u52 Z1834 52),Z5449,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2731,Z5996,Z2731,Z2731⟩,⟨Z3854,Z6880,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4263 u90 90),Z7500,(R u1 Z40 1)⟩,⟨(R Z1125 u118 118),Z4884,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2149,(R (R Z5582 u93 93) u117 117),Z2149,Z2149⟩,⟨(R Z3118 u116 116),Z6354,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4402 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1430,Z5275,Z1430,Z1430⟩,⟨Z2304,Z5691,Z2304,Z2304⟩,⟨Z3412,Z6572,Z3412,Z3412⟩⟩,⟨⟨(R Z623 u14 14),Z4560,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1712,(R (R Z5378 u90 90) u117 117),Z1712,Z1712⟩,⟨(R u121 Z2541 121),(R Z5824 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,Z6797,Z3651,Z3651⟩⟩,⟨⟨(R u20 Z877 20),Z4776,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1888,(R Z5487 u127 127),Z1888,Z1888⟩,⟨Z2839,Z6040,Z2839,Z2839⟩,⟨Z3880,Z6918,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z88,(R Z4295 u90 90),(R Z7588 u28 28),Z88⟩,⟨(R u71 Z1161 71),(R Z5197 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2187,(R Z5604 u117 117),Z2187,Z2187⟩,⟨(R u126 Z3199 126),Z6398,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4432,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5303 u117 117),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u62 Z2354 62),(R Z5713 u117 117),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3446,Z6660,Z3446,Z3446⟩⟩,⟨⟨(R u80 (R u78 Z692 78) 80),Z4632,(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨Z1754,(R Z5406 u90 90),Z1754,Z1754⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z5848 u117 117),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3733,Z6821,Z3733,Z3733⟩⟩,⟨⟨Z961,(R Z4797 u90 90),Z961,Z961⟩,⟨(R u104 Z1952 104),(R Z5513 u93 93),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u57 Z2942 57),Z6080,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z3996 u93 93),Z7026,(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4326,(R Z7646 u28 28),(R Z189 u72 72)⟩,⟨(R u120 Z1217 120),(R Z5227 u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2254,Z5633,Z2254,Z2254⟩,⟨(R u126 Z3303 126),Z6446,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z484 78),Z4474,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1604 u127 127),(R (R Z5334 u90 90) u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2404,(R Z5743 u117 117),Z2404,Z2404⟩,⟨Z3566,Z6734,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z746 71),Z4667,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1791 u43 43),(R Z5429 u93 93),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2662 u116 116),Z5958,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3778,Z6849,Z3778,Z3778⟩⟩,⟨⟨(R (R u20 Z991 20) u28 28),(R (R Z4825 u93 93) u127 127),(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5532 u93 93),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2958 121),Z6136,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4027,(R Z7131 u28 28),Z4027,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4232,(R Z7322 u28 28),(R u65 Z27 65)⟩,⟨Z1088,Z4861,Z1088,Z1088⟩,⟨(R u121 Z2115 121),(R (R Z5565 u93 93) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3031 57),Z6248,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4376 u93 93),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1364 u28 28),(R Z5257 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2278 107),Z5667,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3372,Z6532,Z3372,Z3372⟩⟩,⟨⟨Z586,Z4528,Z586,Z586⟩,⟨(R u1 Z1663 1),(R Z5361 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u80 Z2493 80),(R Z5778 u127 127),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3616,Z6765,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z843 65),(R Z4714 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1849 104),Z5459,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2741,Z6004,Z2741,Z2741⟩,⟨Z3861,Z6888,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4268 u90 90),(R Z7512 u28 28),(R u1 Z45 1)⟩,⟨Z1129,(R Z4890 u117 117),Z1129,Z1129⟩,⟨Z2160,Z5590,Z2160,Z2160⟩,⟨(R Z3123 u116 116),(R Z6362 u28 28),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4408 u93 93) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1443 u90 90),Z5287,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2316,Z5696,Z2316,Z2316⟩,⟨Z3422,Z6592,Z3422,Z3422⟩⟩,⟨⟨(R u78 Z632 78),Z4571,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1729,(R Z5391 u90 90),Z1729,Z1729⟩,⟨(R Z2556 u117 117),Z5830,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3670,Z6806,Z3670,Z3670⟩⟩,⟨⟨Z909,Z4782,Z909,Z909⟩,⟨Z1899,Z5492,Z1899,Z1899⟩,⟨(R u120 Z2858 120),Z6054,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3885,Z6926,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4306 u90 90),(R Z7593 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5204 u90 90) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2220 107),Z5610,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u126 Z3205 126),Z6408,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4444,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1560,(R (R Z5309 u117 117) u127 127),Z1560,Z1560⟩,⟨(R u62 Z2365 62),Z5726,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3505,Z6700,Z3505,Z3505⟩⟩,⟨⟨(R u78 Z703 78),Z4642,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1758,(R (R Z5411 u90 90) u127 127),Z1758,Z1758⟩,⟨(R u52 Z2623 52),(R Z5856 u127 127),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3739,(R Z6829 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R Z968 u84 84),Z4807,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 Z1963 104),(R (R Z5517 u93 93) u117 117),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2946 57),Z6098,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4006,Z7082,Z4006,Z4006⟩⟩⟩,⟨⟨⟨Z194,Z4340,(R Z7693 u28 28),Z194⟩,⟨(R u57 Z1239 57),(R (R Z5234 u93 93) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2258,Z5638,Z2258,Z2258⟩,⟨Z3319,Z6460,Z3319,Z3319⟩⟩,⟨⟨Z514,Z4486,Z514,Z514⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5340 u90 90),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2427 u43 43),(R (R Z5749 u117 117) u127 127),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3572,Z6739,Z3572,Z3572⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),Z4675,(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨(R u107 Z1805 107),Z5433,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u52 Z2668 52),Z5968,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3801,Z6855,Z3801,Z3801⟩⟩,⟨⟨Z1032,(R Z4834 u117 117),Z1032,Z1032⟩,⟨(R u71 Z2021 71),(R Z5537 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2962 121),(R Z6172 u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4044,(R Z7179 u75 75),Z4044,Z4044⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34971 ok34971)
