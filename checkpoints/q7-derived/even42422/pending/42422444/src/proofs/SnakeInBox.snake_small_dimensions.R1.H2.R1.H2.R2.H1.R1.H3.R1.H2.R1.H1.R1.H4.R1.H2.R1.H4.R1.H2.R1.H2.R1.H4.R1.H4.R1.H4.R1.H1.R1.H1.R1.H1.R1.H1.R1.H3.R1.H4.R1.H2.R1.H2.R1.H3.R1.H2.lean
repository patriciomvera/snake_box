import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s31236 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 57349) (lf 57349)) (node (lf 12953329809) (lf 954863182198259752) (lf 12953329809) (lf 12953329809)) (node (lf 14295834821) (lf 972886380290555912) (lf 14295834821) (lf 14295834821)) (node (lf 1925227) (lf 891813892698193962) (lf 1925227) (lf 1925227))) (node (node (lf 9740205152083120300038) (lf 116553870016519) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 90068884478223274941366282) (lf 864791188308672564) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314800843) (lf 8560199054298754662412) (lf 129207314800843) (lf 129207314800843)) (node (lf 974903) (lf 1071975471858434118) (lf 974903) (lf 974903))) (node (node (lf 792721505079361672) (lf 954868679756480523) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12953460911) (lf 8633977051981774651456) (lf 12953460911) (lf 12953460911)) (node (lf 52232641372183) (lf 999900282413105174) (lf 52232641372183) (lf 52232641372183)) (lf 3277079)) (node (node (lf 972878685320413320) (lf 7379472334386467536924) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1548461) (lf 828744803935240200) (lf 1548461) (lf 1548461)) (node (lf 1925347) (lf 118757993873440) (lf 1925347) (lf 1925347)) (lf 3227975))) (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 1035944469373550632) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821732469624815622) (lf 6051198665889813790732) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742765) (lf 8191246178216592326704) (lf 7315742765) (lf 7315742765))) (node (node (lf 10537279629) (lf 900814488306286599) (lf 10537279629) (lf 10537279629)) (node (lf 59926403915789) (lf 109956934729780) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449747535) (lf 972865490374623252) (lf 7449747535) (lf 7449747535)) (lf 136905708339416)) (node (node (lf 1220629) (lf 1035937874518523976) (lf 1220629) (lf 1220629)) (node (lf 1387172460461703204) (lf 8043735289215570313288) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610245066955) (lf 972865490777276442) (lf 122610245066955) (lf 122610245066955)) (lf 3244321)) (node (node (lf 51129505521685) (lf 7822239228152575868956) (lf 51129505521685) (lf 51129505521685)) (node (lf 12819292335) (lf 7305631303900850290696) (lf 12819292335) (lf 12819292335)) (node (lf 1892455) (lf 8560081973902582349860) (lf 1892455) (lf 1892455)) (lf 3424597))) (node (node (node (lf 2483101701) (lf 774704900767711243) (lf 2483101701) (lf 2483101701)) (node (lf 30239724199971) (lf 1035922479140732972) (lf 30239724199971) (lf 30239724199971)) (node (lf 57729259986953) (lf 6125012663782550487052) (lf 57729259986953) (lf 57729259986953)) (node (lf 1076488969238724782) (lf 1071965575314260038) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 81605370723245044590002182) (lf 109960223064116) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 846771849111306380) (lf 1117012562409111604) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1728595) (lf 7305793440084505690132) (lf 1728595) (lf 1728595)) (lf 3252619)) (node (node (lf 47832446984211) (lf 119852807929867) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015642841239) (lf 8634058127770183745620) (lf 105015642841239) (lf 105015642841239)) (node (lf 1810645) (lf 6125057710773940551712) (lf 1810645) (lf 1810645)) (lf 3522861)) (node (node (lf 8117414157133615890572) (lf 8486403079600620503068) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 869299194305118384) (lf 7305658325498614562824) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 131407277777063) (lf 828755801064947750) (lf 131407277777063) (lf 131407277777063)) (lf 3490145))) (node (node (node (lf 13221798021) (lf 1053928083772227612) (lf 13221798021) (lf 13221798021)) (node (lf 22542605918217) (lf 7822320301741961707564) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044953874296258756) (lf 6125057699778824273932) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 2023635) (lf 891820483728162884) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 136348770959412) (lf 1187857) (lf 1187857)) (node (lf 16040468655) (lf 954863182332723254) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 7305604289999667413014) (lf 1744981) (lf 1744981)) (lf 3244301)) (node (node (lf 14563860617) (lf 1117019160754192486) (lf 14563860617) (lf 14563860617)) (node (lf 136352328261814) (lf 5682227753418909384712) (lf 136352328261814) (lf 136352328261814)) (node (lf 14967062686) (lf 882806692772347936) (lf 14967062686) (lf 14967062686)) (lf 3244351)) (node (node (lf 10671579287) (lf 9150638988642703196188) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 909828288926007304) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 7305793449980110340134) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3285391)))) (node (node (node (node (lf 548869) (lf 3391869) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 1116992771199516712) (lf 2885984291) (lf 2885984291)) (node (lf 1613957) (lf 118756383260680) (lf 1613957) (lf 1613957)) (node (lf 61030076604459) (lf 972886382572257322) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 221195) (lf 5771689995) (lf 221195) (lf 221195)) (node (lf 129204227498147) (lf 981884780365135924) (lf 129204227498147) (lf 129204227498147)) (node (lf 13624713357) (lf 675621313334919188) (lf 13624713357) (lf 13624713357)) (node (lf 16712130791) (lf 999917878088810570) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812127763) (lf 981890277923356683) (lf 1812127763) (lf 1812127763)) (node (lf 864788446912544912) (lf 8486457142587358347328) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12618104419007622332438) (lf 891795194960723990) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3195163)) (node (node (lf 10404368998033136959498) (lf 8486276978811053899804) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12684992669) (lf 972859992011096072) (lf 12684992669) (lf 12684992669)) (node (lf 15504007331) (lf 6494001601647080685604) (lf 15504007331) (lf 15504007331)) (lf 3457353))) (node (node (node (lf 1335431) (lf 100064618266635) (lf 1335431) (lf 1335431)) (node (lf 29139809902627) (lf 128649974693928) (lf 29139809902627) (lf 29139809902627)) (node (lf 127007486173379) (lf 828743704692031500) (lf 127007486173379) (lf 127007486173379)) (node (lf 61030076833871) (lf 999917876343980080) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 6346382602072256233604) (lf 94563771711499) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11068532859376786243596) (lf 1117002666804314164) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6375989319) (lf 8191093040436098662420) (lf 6375989319) (lf 6375989319)) (lf 893021)) (node (node (lf 46732801187861) (lf 1117002668079775816) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 981894675970048072) (lf 1499191) (lf 1499191)) (node (lf 999920078253801626) (lf 828753601236353050) (lf 999920078253801626) (lf 999920078253801626)) (lf 3162407)) (node (node (lf 10478164982626875768844) (lf 8633895967397272535068) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 35738356162593) (lf 8191075019440519381000) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808365639) (lf 1044936279626416164) (lf 61029808365639) (lf 61029808365639)) (lf 3408215))) (node (node (node (lf 2483200005) (lf 819740897712504843) (lf 2483200005) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 7379517379178834346028) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874249) (lf 7231817308207136849932) (lf 57729796874249) (lf 57729796874249)) (node (lf 1949872) (lf 127555697705040) (lf 1949872) (lf 1949872))) (node (node (lf 1433745) (lf 9060401204) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 7379562420672666271798) (lf 3288719399) (lf 3288719399)) (node (lf 5704933395) (lf 891794095449096212) (lf 5704933395) (lf 5704933395)) (lf 3350935)) (node (node (lf 10256777044239291965446) (lf 136348502523990) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135802505322647) (lf 9150639019429028773972) (lf 135802505322647) (lf 135802505322647)) (node (lf 6376087639) (lf 8560027928508030550048) (lf 6376087639) (lf 6376087639)) (lf 3309873)) (node (node (lf 4228128799) (lf 8043735265026314502172) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 8560036922513145774088) (lf 1597507) (lf 1597507)) (node (lf 131407143526599) (lf 8560081975002093977638) (lf 131407143526599) (lf 131407143526599)) (lf 3424615))) (node (node (node (lf 319495) (lf 1116978478823964700) (lf 319495) (lf 319495)) (node (lf 57727112241161) (lf 9150485875051465343020) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044953874296242312) (lf 828753600296828940) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1728691) (lf 118760409792580) (lf 1728691) (lf 1728691))) (node (node (lf 2214731785) (lf 900819990360948790) (lf 2214731785) (lf 2214731785)) (node (lf 12819226791) (lf 9150539923744552026166) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530437) (lf 720658409120333846) (lf 119311307530437) (lf 119311307530437)) (lf 3211535)) (node (node (lf 12416360585) (lf 85765396955164) (lf 12416360585) (lf 12416360585)) (node (lf 12685041819) (lf 7305541231908302716936) (lf 12685041819) (lf 12685041819)) (node (lf 6376103969) (lf 1044936279357980704) (lf 6376103969) (lf 6376103969)) (lf 3375425)) (node (node (lf 14966579351) (lf 981879282806915112) (lf 14966579351) (lf 14966579351)) (node (lf 8338874188302428700867) (lf 1071957875511640072) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273269289) (lf 972886382303821862) (lf 57731273269289) (lf 57731273269289)) (lf 3359091)))) (node (node (node (node (lf 548875) (lf 3506557) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 1035933474257109032) (lf 11208532131) (lf 11208532131)) (node (lf 56629748359235) (lf 999917873659625480) (lf 56629748359235) (lf 56629748359235)) (node (lf 13355929156955920744490) (lf 101166881570864) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1269899) (lf 126453166161960) (lf 1269899) (lf 1269899)) (node (lf 8633859947400709554314) (lf 900825483422728244) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13557596300) (lf 7305604288900155785236) (lf 13557596300) (lf 13557596300)) (node (lf 2039929) (lf 1044957173837004894) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 1116998269764829248) (lf 12013707411) (lf 12013707411)) (node (lf 3557187603) (lf 1035933474257289280) (lf 3557187603) (lf 3557187603)) (node (lf 136354006204616) (lf 118757322784790) (lf 136354006204616) (lf 136354006204616)) (lf 3326235)) (node (node (lf 14698143899) (lf 900805692213329948) (lf 14698143899) (lf 14698143899)) (node (lf 4362592303) (lf 7231817306008113594376) (lf 4362592303) (lf 4362592303)) (node (lf 15638225061) (lf 8191102056431446442020) (lf 15638225061) (lf 15638225061)) (lf 3293515))) (node (node (node (lf 1597579) (lf 126452897726475) (lf 1597579) (lf 1597579)) (node (lf 11611185315) (lf 1117019159478976552) (lf 11611185315) (lf 11611185315)) (node (lf 1035941177416278150) (lf 7453151215494289850380) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7449927727) (lf 891820490707484740) (lf 7449927727) (lf 7449927727))) (node (node (lf 647185) (lf 1035922481624170540) (lf 647185) (lf 647185)) (node (lf 103915460059301) (lf 1053958868151468084) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966972619) (lf 8191102047635353419796) (lf 14966972619) (lf 14966972619)) (lf 7449862207)) (node (node (lf 14295408787) (lf 981901276059746388) (lf 14295408787) (lf 14295408787)) (node (lf 11437512784544503578662) (lf 9150566955237920948296) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241869909) (lf 7305703371390492999706) (lf 6241869909) (lf 6241869909)) (lf 3457321)) (node (node (lf 121506572230805) (lf 864776896133988380) (lf 121506572230805) (lf 121506572230805)) (node (lf 175926222913568) (lf 828752500516749320) (lf 175926222913568) (lf 175926222913568)) (node (lf 108203214782563847118798886) (lf 972886382169604132) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391835))) (node (node (node (lf 10000343173) (lf 954848891969896476) (lf 10000343173) (lf 10000343173)) (node (lf 127005875298467) (lf 8486322023603420708908) (lf 127005875298467) (lf 127005875298467)) (node (lf 110514274869385) (lf 972862191302819852) (lf 110514274869385) (lf 110514274869385)) (node (lf 974947) (lf 130856380727406) (lf 974947) (lf 974947))) (node (node (lf 1695883) (lf 126452897726516) (lf 1695883) (lf 1695883)) (node (lf 4228243499) (lf 8633941017687197483062) (lf 4228243499) (lf 4228243499)) (node (lf 6107586627) (lf 8781541973183208931348) (lf 6107586627) (lf 6107586627)) (lf 3178761)) (node (node (lf 12282224791) (lf 1053962168632688730) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925142) (lf 1053968763756265558) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376054815) (lf 972868789714862112) (lf 6376054815) (lf 6376054815)) (lf 3424565)) (node (node (lf 6375596059) (lf 981870486714236956) (lf 6375596059) (lf 6375596059)) (node (lf 6644342851) (lf 828759097586614280) (lf 6644342851) (lf 6644342851)) (node (lf 135805726941351) (lf 909828290939273254) (lf 135805726941351) (lf 135805726941351)) (lf 3359083))) (node (node (node (lf 1368199) (lf 100059182333963) (lf 1368199) (lf 1368199)) (node (lf 57727649128457) (lf 8634031084182186917932) (lf 57727649128457) (lf 57727649128457)) (node (lf 12175328519692063694858) (lf 7453250294686092181516) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 958517) (lf 1044953873959944260) (lf 958517) (lf 958517))) (node (node (lf 5436088337) (lf 981884783385329718) (lf 5436088337) (lf 5436088337)) (node (lf 35737416622121) (lf 8634058111277509328950) (lf 35737416622121) (lf 35737416622121)) (node (lf 119311307415701) (lf 738672807629848598) (lf 119311307415701) (lf 119311307415701)) (lf 3326223)) (node (node (lf 14563942537) (lf 85767678656540) (lf 14563942537) (lf 14563942537)) (node (lf 12819194011) (lf 828743704423596040) (lf 12819194011) (lf 12819194011)) (node (lf 193520355475488) (lf 7305793446681575456800) (lf 193520355475488) (lf 193520355475488)) (lf 3506497)) (node (node (lf 2214846493) (lf 109955995041832) (lf 2214846493) (lf 2214846493)) (node (lf 1459205866317692932) (lf 8560145008904202862600) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16712016103) (lf 118758396526630) (lf 16712016103) (lf 16712016103)) (lf 3506547)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 1035937872303685672) (lf 11476983971) (lf 11476983971)) (node (lf 56630687883331) (lf 8781650052977196253192) (lf 56630687883331) (lf 56630687883331)) (node (lf 130857656139946) (lf 7305793455477668479024) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 80999653353768227677749252) (lf 136348770959400) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 1035933474257109044) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 828750302298767380) (lf 1695823) (lf 1695823)) (lf 206716307144808)) (node (node (lf 14161207443) (lf 109960223178824) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 9150566950839874437184) (lf 12282388627) (lf 12282388627)) (node (lf 12765570287955625000986) (lf 6125039693076896153626) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3473693)) (node (node (lf 18143888236565) (lf 1053928081825628188) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732417495893667069982) (lf 6125039683181291503624) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15571108004) (lf 7305703376888051138596) (lf 15571108004) (lf 15571108004)) (lf 3244369))) (node (node (node (lf 7158066364012550996100) (lf 85764591550475) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239321546787) (lf 900814488306352172) (lf 30239321546787) (lf 30239321546787)) (node (lf 57729259987013) (lf 8559955859918876213260) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943791) (lf 108863999836230) (lf 16040943791) (lf 16040943791))) (node (node (lf 385031) (lf 100059182432267) (lf 385031) (lf 385031)) (node (lf 103915728511117) (lf 128649974693940) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040845519) (lf 891813891221798932) (lf 16040845519) (lf 16040845519)) (lf 3162371)) (node (node (lf 117108525670533) (lf 1117009264881107028) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505339063) (lf 1035944469373567060) (lf 135802505339063) (lf 135802505339063)) (node (lf 6241820701) (lf 891797393983979546) (lf 6241820701) (lf 6241820701)) (lf 3309867)) (node (node (lf 8117288054694580748428) (lf 9150449837458353291292) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691323553) (lf 8560027915313891016712) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608643271) (lf 1044925280483409956) (lf 128108608643271) (lf 128108608643271)) (lf 3318163))) (node (node (node (lf 11074117765) (lf 981870486713761803) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981061849222) (lf 864785692227010604) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668906181) (lf 7010483400919983849484) (lf 128107668906181) (lf 128107668906181)) (node (lf 811059) (lf 972886383914434622) (lf 811059) (lf 811059))) (node (node (lf 1433759) (lf 128649974415371) (lf 1433759) (lf 1433759)) (node (lf 7449600047) (lf 8043681236124437119030) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 1044916484390387732) (lf 14295916691) (lf 14295916691)) (lf 3293449)) (node (node (lf 10805764233) (lf 1117012563684425818) (lf 10805764233) (lf 10805764233)) (node (lf 12953526455) (lf 9150639022727563657306) (lf 12953526455) (lf 12953526455)) (node (lf 6376087631) (lf 828759099197227040) (lf 6376087631) (lf 6376087631)) (lf 3359031)) (node (node (lf 10805829787) (lf 8486484144393913319452) (lf 10805829787) (lf 10805829787)) (node (lf 13624713411) (lf 972874285662470152) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394278) (lf 1044936279760633894) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178861))) (node (node (node (lf 9740061023700435124228) (lf 109955994943495) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 10920940892388331929608) (lf 1116987273641639980) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 15772278987) (lf 882782498147827724) (lf 15772278987) (lf 15772278987)) (node (lf 8121147479) (lf 999907975236288582) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456909) (lf 1116992772206690358) (lf 11879456909) (lf 11879456909)) (node (lf 11215841098488869093392) (lf 7822320312737077985344) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 972894631594852500) (lf 8560036930209727168534) (lf 972894631594852500) (lf 972894631594852500)) (lf 3277077)) (node (node (lf 972865490509791368) (lf 1116978477548240924) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 104466222497946) (lf 972858892499451912) (lf 104466222497946) (lf 104466222497946)) (node (lf 1859683) (lf 972886381901168672) (lf 1859683) (lf 1859683)) (lf 3227973)) (node (node (lf 4362346513) (lf 126450682724392) (lf 4362346513) (lf 4362346513)) (node (lf 1614019) (lf 8191237149027105013768) (lf 1614019) (lf 1614019)) (node (lf 2040041) (lf 1044953871946678310) (lf 2040041) (lf 2040041)) (lf 3424633))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 864779649745649808) (lf 100061329932328) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13490495621) (lf 8191246156226359771144) (lf 13490495621) (lf 13490495621)) (node (lf 61030211084387) (lf 999900283755282474) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 900799099506311300) (lf 116557292929064) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 10994736874783047434250) (lf 900819985864507444) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 129207314768067) (lf 999876089399083020) (lf 129207314768067) (lf 129207314768067)) (node (lf 7986798679) (lf 8560289158177139441734) (lf 7986798679) (lf 7986798679))) (node (node (lf 1204243) (lf 105562176667712) (lf 1204243) (lf 1204243)) (node (lf 12953460909) (lf 9150485886046581620800) (lf 12953460909) (lf 12953460909)) (node (lf 65426780905495) (lf 8191210135125922136086) (lf 65426780905495) (lf 65426780905495)) (lf 3293463)) (node (node (lf 1269787) (lf 7822194192156302082076) (lf 1269787) (lf 1269787)) (node (lf 1548445) (lf 7231799291609604079624) (lf 1548445) (lf 1548445)) (node (lf 1859779) (lf 1044923081460154400) (lf 1859779) (lf 1859779)) (lf 3260743))) (node (node (node (lf 1597573) (lf 85770966892555) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 1053958868151468072) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768226848774) (lf 6124985642184786214924) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 200118431989804) (lf 909823887121399856) (lf 200118431989804) (lf 200118431989804))) (node (node (lf 11611021453) (lf 954857684640038919) (lf 11611021453) (lf 11611021453)) (node (lf 11068262641749675245580) (lf 981894675969933364) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5302214727) (lf 8191075026037589147668) (lf 5302214727) (lf 5302214727)) (lf 136905708339384)) (node (node (lf 29139004465171) (lf 1035937872303685643) (lf 29139004465171) (lf 29139004465171)) (node (lf 1387172460461703188) (lf 8486457146985404858440) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245001371) (lf 8191075029336124031002) (lf 122610245001371) (lf 122610245001371)) (lf 3277089)) (node (node (lf 10478164982626875818004) (lf 819740899860201500) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12819292319) (lf 7453205256490795139080) (lf 12819292319) (lf 12819292319)) (node (lf 61029942616135) (lf 891813892295540772) (lf 61029942616135) (lf 61029942616135)) (lf 3490133))) (node (node (node (lf 4630585349) (lf 85770967089180) (lf 4630585349) (lf 4630585349)) (node (lf 56628540137507) (lf 1053936877918650412) (lf 56628540137507) (lf 56628540137507)) (node (lf 57729796874309) (lf 6272586616372495335436) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927409) (lf 111063023091786) (lf 16040927409) (lf 16040927409))) (node (node (lf 1187979) (lf 109955995041803) (lf 1187979) (lf 1187979)) (node (lf 846773498580074636) (lf 1053968763756265524) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5839167571) (lf 882786896194338836) (lf 5839167571) (lf 5839167571)) (lf 3260675)) (node (node (lf 47832447049751) (lf 126452897726550) (lf 47832447049751) (lf 47832447049751)) (node (lf 100617327796375) (lf 9150566961834990714964) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832803997) (lf 828752502127362080) (lf 14832803997) (lf 14832803997)) (lf 3178801)) (node (node (lf 1302559) (lf 8633977032190565351452) (lf 1302559) (lf 1302559)) (node (lf 869299194305118368) (lf 747672310303211528) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 135805324288199) (lf 828759099599880230) (lf 135805324288199) (lf 135805324288199)) (lf 3514795))) (node (node (node (lf 1105927) (lf 1053928081825431563) (lf 1105927) (lf 1105927)) (node (lf 57727112241189) (lf 900814489246040108) (lf 57727112241189) (lf 57727112241189)) (node (lf 972888033719779464) (lf 828752500785184780) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023603) (lf 972886384317087812) (lf 2023603) (lf 2023603))) (node (node (lf 1140957193) (lf 864791193073483830) (lf 1140957193) (lf 1140957193)) (node (lf 11745452199) (lf 8043735279319965663286) (lf 11745452199) (lf 11745452199)) (node (lf 12544308438262509879364) (lf 693636811356061718) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3293453)) (node (node (lf 14564139159) (lf 1117021359509012586) (lf 14564139159) (lf 14564139159)) (node (lf 12819341483) (lf 5903588682303826657288) (lf 12819341483) (lf 12819341483)) (node (lf 122610177917086) (lf 891813892027105312) (lf 122610177917086) (lf 122610177917086)) (lf 3277119)) (node (node (lf 12819095707) (lf 94561490010152) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 101164197216264) (lf 15235342531) (lf 15235342531)) (node (lf 1908841) (lf 882796791798988838) (lf 1908841) (lf 1908841)) (lf 3309935)))) (node (node (node (node (lf 548871) (lf 3416479) (lf 548871) (lf 548871)) (node (lf 2886000675) (lf 900825483422728232) (lf 2886000675) (lf 2886000675)) (node (lf 14295801989) (lf 999873890375827464) (lf 14295801989) (lf 14295801989)) (node (lf 58830516477995) (lf 909820588586516522) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 352267) (lf 119855827861544) (lf 352267) (lf 352267)) (node (lf 15772000427) (lf 1035927976698888244) (lf 15772000427) (lf 15772000427)) (node (lf 14832722061) (lf 6125012668180596998164) (lf 14832722061) (lf 14832722061)) (node (lf 16712130743) (lf 122060286967888) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570224147) (lf 1035933476472012864) (lf 5570224147) (lf 5570224147)) (node (lf 1466419) (lf 8634031095177303195712) (lf 1466419) (lf 1466419)) (node (lf 14564368585) (lf 972886381230080022) (lf 14564368585) (lf 14564368585)) (lf 3244315)) (node (node (lf 10537361555) (lf 8633850931400998748188) (lf 10537361555) (lf 10537361555)) (node (lf 1564735) (lf 8191029983444245594120) (lf 1564735) (lf 1564735)) (node (lf 15772442819) (lf 828753601907441700) (lf 15772442819) (lf 15772442819)) (lf 3162443))) (node (node (node (lf 1597575) (lf 105562176487435) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 136347495612456) (lf 29140078370853) (lf 29140078370853)) (node (lf 927851487757353094) (lf 7010429357724455305228) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7449960527) (lf 891817192172601406) (lf 7449960527) (lf 7449960527))) (node (node (lf 139275) (lf 981879285827190828) (lf 139275) (lf 139275)) (node (lf 97318390292645) (lf 116554004594740) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 828753600833699860) (lf 7449731143) (lf 7449731143)) (lf 208914994790492)) (node (node (lf 46732801122309) (lf 116557292945492) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638307680279) (lf 1035937872303800392) (lf 34638307680279) (lf 34638307680279)) (node (lf 990912328639266970) (lf 7305658335394219212826) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227943)) (node (node (lf 88521223397525) (lf 9150404801462079504412) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926223028272) (lf 8560009900915381501960) (lf 175926223028272) (lf 175926223028272)) (node (lf 56631493189671) (lf 1071957877390688292) (lf 56631493189671) (lf 56631493189671)) (lf 3424599))) (node (node (node (lf 4630683653) (lf 819740903416971292) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 7822239236948668891180) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12101532526851584983048) (lf 7305604284502109274124) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15973810352) (lf 130854232637520) (lf 15973810352) (lf 15973810352))) (node (node (lf 1695889) (lf 5771788299) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 7822284278442500816950) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 972886381095862292) (lf 6107619411) (lf 6107619411)) (lf 3449251)) (node (node (lf 84023517546408279781031942) (lf 136347495612427) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135801968320663) (lf 1035947767908483158) (lf 135801968320663) (lf 135801968320663)) (node (lf 778331) (lf 828753601639006240) (lf 778331) (lf 778331)) (lf 3326257)) (node (node (lf 6375612447) (lf 8486457122796149047324) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 7453250292487068925960) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526567) (lf 855785095410728998) (lf 131407143526567) (lf 131407143526567)) (lf 3457383))) (node (node (node (lf 581639) (lf 94567328481320) (lf 581639) (lf 581639)) (node (lf 26940786647049) (lf 954857684774584364) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663051) (lf 7231871351402665394188) (lf 1663051) (lf 1663051)) (node (lf 135255098540210) (lf 999906875724660804) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 3288473609) (lf 954863185621057590) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 1035927976699150390) (lf 16040452263) (lf 16040452263)) (node (lf 119311307530389) (lf 8191075027137100775446) (lf 119311307530389) (lf 119311307530389)) (lf 3244303)) (node (node (lf 14563844233) (lf 819740897712603164) (lf 14563844233) (lf 14563844233)) (node (lf 12684976283) (lf 630578719991365640) (lf 12684976283) (lf 12684976283)) (node (lf 6376005665) (lf 1071957877122252832) (lf 6376005665) (lf 6376005665)) (lf 3408193)) (node (node (lf 14966841503) (lf 1116987273641295912) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 855758701360300040) (lf 1613893) (lf 1613893)) (node (lf 66527500509225) (lf 8191246172719034187814) (lf 66527500509225) (lf 66527500509225)) (lf 3391859)))) (node (node (node (node (lf 286739) (lf 3539325) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 1116998268757737512) (lf 11476967587) (lf 11476967587)) (node (lf 47834058006599) (lf 1044953869933412360) (lf 47834058006599) (lf 47834058006599)) (node (lf 13355938164155175485482) (lf 999900284157935664) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1400971) (lf 128649974317067) (lf 1400971) (lf 1400971)) (node (lf 1417261) (lf 954868679756480564) (lf 1417261) (lf 1417261)) (node (lf 14765605004) (lf 693635711844433940) (lf 14765605004) (lf 14765605004)) (node (lf 1693419988264583272) (lf 8781695136252470034526) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14161191059) (lf 1116998268757737483) (lf 14161191059) (lf 14161191059)) (node (lf 3691405347) (lf 1053947873035206720) (lf 3691405347) (lf 3691405347)) (node (lf 1794139) (lf 1044917583902015510) (lf 1794139) (lf 1794139)) (lf 3375389)) (node (node (lf 14698111123) (lf 954848888547082268) (lf 14698111123) (lf 14698111123)) (node (lf 4362592287) (lf 693629114774667272) (lf 4362592287) (lf 4362592287)) (node (lf 15235326117) (lf 8560036937906308562980) (lf 15235326117) (lf 15235326117)) (lf 3342667))) (node (node (node (lf 1335443) (lf 136348502523915) (lf 1335443) (lf 1335443)) (node (lf 11611185285) (lf 1117021358502264872) (lf 11611185285) (lf 11611185285)) (node (lf 1035941177349128326) (lf 666609716033650700) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13503516619794991923246) (lf 107764488208452) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 253963) (lf 1116987274648551468) (lf 253963) (lf 253963)) (node (lf 95119232770189) (lf 1117009263874179124) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 8560036929110215540756) (lf 16040714443) (lf 16040714443)) (lf 210014640652382)) (node (node (lf 117108525670547) (lf 981901273039798283) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957927) (lf 8634112164368642523208) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869853) (lf 891813891624452122) (lf 6241869853) (lf 6241869853)) (lf 3162411)) (node (node (lf 103914386186381) (lf 8043645193033766928412) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691421857) (lf 738665111048454152) (lf 106115691421857) (lf 106115691421857)) (node (lf 108203214755541699262988326) (lf 8191246171619522560036) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3440987))) (node (node (node (lf 11074084997) (lf 954848888546885643) (lf 11074084997) (lf 11074084997)) (node (lf 127005875364007) (lf 9150404810258172526636) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906183) (lf 8191048000041778364428) (lf 128107668906183) (lf 128107668906183)) (node (lf 974931) (lf 1044957171689521246) (lf 974931) (lf 974931))) (node (node (lf 1302663) (lf 126450682724363) (lf 1302663) (lf 1302663)) (node (lf 7449468971) (lf 9150449851752004452406) (lf 7449468971) (lf 7449468971)) (node (lf 6107586579) (lf 909808493958610964) (lf 6107586579) (lf 6107586579)) (lf 3211529)) (node (node (lf 100615985488019) (lf 1053962166686400523) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 1117019159478976598) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778319) (lf 8191102054232423186464) (lf 778319) (lf 778319)) (lf 3473717)) (node (node (lf 4228112407) (lf 1035913683047989276) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 7231916385199915925512) (lf 5033746499) (lf 5033746499)) (node (lf 131407143297191) (lf 101166210482214) (lf 131407143297191) (lf 131407143297191)) (lf 3391851))) (node (node (node (lf 1630343) (lf 100064886702120) (lf 1630343) (lf 1630343)) (node (lf 10920688686960707141640) (lf 9150539918246993887276) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 99740291233317385788735498) (lf 8191120057635816423436) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023543) (lf 909835981749305414) (lf 2023543) (lf 2023543))) (node (node (lf 5436219409) (lf 981884780365135883) (lf 5436219409) (lf 5436219409)) (node (lf 35737416605737) (lf 9150566945342316298294) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510330671253) (lf 828753600967917590) (lf 121510330671253) (lf 121510330671253)) (lf 3178773)) (node (node (lf 14564139169) (lf 981870486713860124) (lf 14564139169) (lf 14564139169)) (node (lf 12013887643) (lf 7231790284410349322248) (lf 12013887643) (lf 12013887643)) (node (lf 1585318752055590944) (lf 882793493264105504) (lf 1585318752055590944) (lf 1585318752055590944)) (lf 3522881)) (node (node (lf 4362346527) (lf 116553870114856) (lf 4362346527) (lf 4362346527)) (node (lf 1459212463387459588) (lf 7305793433487435923464) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15638257865) (lf 999890383050244134) (lf 15638257865) (lf 15638257865)) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 1117002666804314152) (lf 12013854883) (lf 12013854883)) (node (lf 56630687948871) (lf 5534689831825006821388) (lf 56630687948871) (lf 56630687948871)) (node (lf 130857655943338) (lf 882802289357127728) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 9887580933094851559428) (lf 94561490010123) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 26941055082509) (lf 1053947873035026484) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 7010483405318030360596) (lf 5436465227) (lf 5436465227)) (lf 136905775456441)) (node (node (lf 12013756563) (lf 109960491614280) (lf 12013756563) (lf 12013756563)) (node (lf 1466531) (lf 9150620994035402981440) (lf 1466531) (lf 1466531)) (node (lf 12765570287955624935450) (lf 828750302701420570) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3490077)) (node (node (lf 18143888236557) (lf 1116978477548339228) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575607) (lf 6493974564656153624584) (lf 12953575607) (lf 12953575607)) (node (lf 127558517031076) (lf 792723699739787300) (lf 127558517031076) (lf 127558517031076)) (lf 3342673))) (node (node (node (lf 1089541) (lf 85771235426332) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 954857684640104492) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 8781316788803793485836) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911055) (lf 118760544862278) (lf 16040911055) (lf 16040911055))) (node (node (lf 385055) (lf 105562176487476) (lf 385055) (lf 385055)) (node (lf 103915460010125) (lf 136347495612468) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465225) (lf 101165002522644) (lf 5436465225) (lf 5436465225)) (lf 3187075)) (node (node (lf 954848892909928580) (lf 1117009263874179083) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107859607) (lf 1053958868151484500) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853205) (lf 972886381498515482) (lf 14832853205) (lf 14832853205)) (lf 3326251)) (node (node (lf 8117414157133615939732) (lf 7822320292945868685340) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557171377) (lf 6494001586253917896712) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108608643239) (lf 1071946878650286116) (lf 128108608643239) (lf 128108608643239)) (lf 3375457))) (node (node (node (lf 13221601413) (lf 1035913685262712860) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981531652230) (lf 8486367059599694495788) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502109321) (lf 7305631306099873546252) (lf 119310502109321) (lf 119310502109321)) (node (lf 679987) (lf 8191246185913173721150) (lf 679987) (lf 679987))) (node (node (lf 1695903) (lf 128652189450292) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 8486403093894271664182) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 1071938082557263892) (lf 14698569923) (lf 14698569923)) (lf 3326217)) (node (node (lf 12416458903) (lf 1053968763756265483) (lf 12416458903) (lf 12416458903)) (node (lf 136902151184567) (lf 101166210785318) (lf 136902151184567) (lf 136902151184567)) (node (lf 6376054863) (lf 7305703374689027883040) (lf 6376054863) (lf 6376054863)) (lf 3408183)) (node (node (lf 10805829783) (lf 8634058096983858167836) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 8560081958509419560968) (lf 14161584323) (lf 14161584323)) (node (lf 8781695141208057757862) (lf 1071957877524906022) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3195245))) (node (node (node (lf 9740205138888510980100) (lf 109960223064104) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10920940892388331913224) (lf 9150566939844758159404) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14698504387) (lf 891789697402585100) (lf 14698504387) (lf 14698504387)) (node (lf 8121147447) (lf 1044943972181082182) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715081) (lf 1116992772475125814) (lf 10805715081) (lf 10805715081)) (node (lf 11215908654132681342992) (lf 900825484362317888) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 990909030104334484) (lf 792716003158392854) (lf 990909030104334484) (lf 990909030104334484)) (lf 3162391)) (node (node (lf 972878685320429716) (lf 774704901304713244) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 103366039781530) (lf 8191020976244990836744) (lf 103366039781530) (lf 103366039781530)) (node (lf 7181492323) (lf 8191246169420499304480) (lf 7181492323) (lf 7181492323)) (lf 3342661)) (node (node (lf 10625612834976808796176) (lf 128649974415400) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14295802051) (lf 8560172030501967134728) (lf 14295802051) (lf 14295802051)) (node (lf 1908937) (lf 8560289140584953397286) (lf 1908937) (lf 1908937)) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 1035927976698888232) (lf 1335331) (lf 1335331)) (node (lf 1745093) (lf 8560181037701221892104) (lf 1745093) (lf 1745093)) (node (lf 61030211084363) (lf 7453367404769078444074) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1138699) (lf 116553870016523) (lf 1138699) (lf 1138699)) (node (lf 11745468587) (lf 954863182198259764) (lf 11745468587) (lf 11745468587)) (node (lf 8634058124478159274122) (lf 1044912086343876620) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986798647) (lf 8781650087062056714310) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 105562445103168) (lf 1543675923) (lf 1543675923)) (node (lf 11879686289) (lf 954868679890862144) (lf 11879686289) (lf 11879686289)) (node (lf 12618104422856248672326) (lf 7305793441184017317910) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3326231)) (node (node (lf 10404098780955983101962) (lf 774704903586414620) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953559213) (lf 7305586267904576503816) (lf 12953559213) (lf 12953559213)) (node (lf 1859747) (lf 999917875270238240) (lf 1859747) (lf 1859747)) (lf 3293511))) (node (node (node (lf 1138823) (lf 9060024331) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 1117009263874179112) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 6272559594774731063308) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 118759067615280) (lf 1957999) (lf 1957999))) (node (node (lf 11610988677) (lf 954857688062918700) (lf 11610988677) (lf 11610988677)) (node (lf 11068532859376786292748) (lf 1035937872303685684) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6375989323) (lf 7305649324896429572116) (lf 6375989323) (lf 6375989323)) (lf 136905708208312)) (node (node (lf 46731190509587) (lf 1053952273028038728) (lf 46731190509587) (lf 46731190509587)) (node (lf 11363716796102272647188) (lf 8634031099575349706824) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 999920078253867210) (lf 828752501724708890) (lf 999920078253867210) (lf 999920078253867210)) (lf 3178789)) (node (node (lf 10478164982626875817996) (lf 8043600157037493141532) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 864796144030826654) (lf 720650712538939400) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61029942616103) (lf 101166076264484) (lf 61029942616103) (lf 61029942616103)) (lf 3539285))) (node (node (node (lf 1409392645) (lf 85765396856843) (lf 1409392645) (lf 1409392645)) (node (lf 56628540203047) (lf 1116987273641361452) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120437257) (lf 828747003226963980) (lf 44535120437257) (lf 44535120437257)) (node (lf 1949928) (lf 14497022032) (lf 1949928) (lf 1949928))) (node (node (lf 1187975) (lf 116557292929076) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 1117019159478976564) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 8191237155624174780436) (lf 6107603027) (lf 6107603027)) (lf 3285391)) (node (node (lf 10256632915856606773254) (lf 126450683002891) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642742935) (lf 8634112170965712289876) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810589) (lf 7305649331493499338784) (lf 1810589) (lf 1810589)) (lf 3211569)) (node (node (lf 2214846491) (lf 9150485866255372320796) (lf 2214846491) (lf 2214846491)) (node (lf 869299194305052832) (lf 972868788104249352) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 135805324288167) (lf 792724799251415078) (lf 135805324288167) (lf 135805324288167)) (lf 3539297))) (node (node (node (lf 73735) (lf 1116978478555529244) (lf 73735) (lf 73735)) (node (lf 26940786663433) (lf 8486403088396713525292) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044945627757707400) (lf 738667310071709708) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1859795) (lf 8191246189211708604484) (lf 1859795) (lf 1859795))) (node (node (lf 2214731789) (lf 864791188308672523) (lf 2214731789) (lf 2214731789)) (node (lf 12819226795) (lf 8486457137089800208438) (lf 12819226795) (lf 12819226795)) (node (lf 12544308438262509879316) (lf 828750302432985110) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3326221)) (node (node (lf 12416458901) (lf 1117021359777448042) (lf 12416458901) (lf 12416458901)) (node (lf 12819341467) (lf 828739306377019400) (lf 12819341467) (lf 12819341467)) (node (lf 14966964382) (lf 909828290536620064) (lf 14966964382) (lf 14966964382)) (lf 3309887)) (node (node (lf 14966579355) (lf 819749693805658152) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 118759604944904) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755017) (lf 8191237165519779430438) (lf 66527500755017) (lf 66527500755017)) (lf 3342703)))) (node (node (node (node (lf 155659) (lf 3441021) (lf 155659) (lf 155659)) (node (lf 3422871587) (lf 954868679756480552) (lf 3422871587) (lf 3422871587)) (node (lf 1630279) (lf 1044909887320621064) (lf 1630279) (lf 1630279)) (node (lf 13355938164705535475786) (lf 8560199070791429079082) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 614411) (lf 119852807553035) (lf 614411) (lf 614411)) (node (lf 15772016811) (lf 1053942375476805684) (lf 15772016811) (lf 15772016811)) (node (lf 14832672909) (lf 828747003763834900) (lf 14832672909) (lf 14832672909)) (node (lf 16577781943) (lf 127557845188688) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 1053947874981527616) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 9150539929242110165056) (lf 3691421747) (lf 3691421747)) (node (lf 16711885013) (lf 8191246163922941165590) (lf 16711885013) (lf 16711885013)) (lf 3277083)) (node (node (lf 14698127515) (lf 9150359765465805717532) (lf 14698127515) (lf 14698127515)) (node (lf 35738356211759) (lf 5903651732698609958920) (lf 35738356211759) (lf 35738356211759)) (node (lf 15772442787) (lf 747687703466000420) (lf 15772442787) (lf 15772442787)) (lf 3195211))) (node (node (node (lf 1204363) (lf 109960223064075) (lf 1204363) (lf 1204363)) (node (lf 24741763391493) (lf 1053962166686400552) (lf 24741763391493) (lf 24741763391493)) (node (lf 8486430125394151096454) (lf 7231790286609372577804) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960495) (lf 118760007991358) (lf 7449960495) (lf 7449960495))) (node (node (lf 253969) (lf 981879282806915083) (lf 253969) (lf 253969)) (node (lf 103915728511147) (lf 981901273039798324) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449862223) (lf 7305658332095684329492) (lf 7449862223) (lf 7449862223)) (lf 1810621)) (node (node (lf 10182836931262867980292) (lf 116554004594699) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 30239992635415) (lf 1053952271081717832) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 7453250302382673575962) (lf 1810525) (lf 1810525)) (lf 3260711)) (node (node (lf 88521223397517) (lf 7379562406379015110684) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926223028256) (lf 6125057697579801018376) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029808136231) (lf 7305766427282834440228) (lf 61029808136231) (lf 61029808136231)) (lf 3490135))) (node (node (node (lf 4630814725) (lf 864776894657298443) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952419553286) (lf 819749695953223724) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 119310502125765) (lf 7453178237092054122508) (lf 119310502125765) (lf 119310502125765)) (node (lf 1900720) (lf 122060287705182) (lf 1900720) (lf 1900720))) (node (node (lf 1302667) (lf 119855827861556) (lf 1302667) (lf 1302667)) (node (lf 7449485359) (lf 864791189785149494) (lf 7449485359) (lf 7449485359)) (node (lf 5839151171) (lf 8191246162823429537812) (lf 5839151171) (lf 5839151171)) (lf 3514795)) (node (node (lf 10671546515) (lf 1035947770123173978) (lf 10671546515) (lf 10671546515)) (node (lf 7010591510958326464662) (lf 1053962166686400598) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6376054863) (lf 7305658338692754096160) (lf 6376054863) (lf 6376054863)) (lf 3375413)) (node (node (lf 2080595991) (lf 8634031075386093895708) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 765686708812726280) (lf 5033730115) (lf 5033730115)) (node (lf 127008828350631) (lf 882806693175001126) (lf 127008828350631) (lf 127008828350631)) (lf 3228009))) (node (node (node (lf 1122439) (lf 3489988619) (lf 1122439) (lf 1122439)) (node (lf 57727649128485) (lf 8043735273822407524396) (lf 57727649128485) (lf 57727649128485)) (node (lf 12175256455500754599946) (lf 7453232280287582666764) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 991349) (lf 1044942872669454404) (lf 991349) (lf 991349))) (node (node (lf 5435957257) (lf 954863182198259723) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 1053942375477067830) (lf 16040583343) (lf 16040583343)) (node (lf 117112149942421) (lf 828752501456273430) (lf 117112149942421) (lf 117112149942421)) (lf 3260687)) (node (node (lf 14564139157) (lf 900805692213231644) (lf 14564139157) (lf 14564139157)) (node (lf 12819259563) (lf 972854494452875272) (lf 12819259563) (lf 12819259563)) (node (lf 6241787937) (lf 7305766425083811184672) (lf 6241787937) (lf 6241787937)) (lf 3440961)) (node (node (lf 8191210140627843104918) (lf 100059182432296) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46734143692867) (lf 972881982243979272) (lf 46734143692867) (lf 46734143692867)) (node (lf 1621353597059530792) (lf 8560181054193896308774) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3424627)))) (node (node (node (node (lf 548883) (lf 3359103) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 954873077803057192) (lf 12013838499) (lf 12013838499)) (node (lf 56630151028807) (lf 1071975467697684488) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407411765419) (lf 1044936280431722544) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1663115) (lf 128652189450280) (lf 1663115) (lf 1663115)) (node (lf 26941055131685) (lf 105558888153140) (lf 26941055131685) (lf 26941055131685)) (node (lf 120959836651660) (lf 972862191839690772) (lf 120959836651660) (lf 120959836651660)) (lf 1693419988264583272)) (node (node (lf 10403111059) (lf 1116998270033264704) (lf 10403111059) (lf 10403111059)) (node (lf 1499315) (lf 1116998268757917760) (lf 1499315) (lf 1499315)) (node (lf 52232909840411) (lf 999917874599149590) (lf 52232909840411) (lf 52232909840411)) (lf 3391773)) (node (node (lf 8043492070650799079562) (lf 981870486713958428) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228309039) (lf 972862191034384392) (lf 4228309039) (lf 4228309039)) (node (lf 15637979301) (lf 7305676355290286866468) (lf 15637979301) (lf 15637979301)) (lf 3178833))) (node (node (node (lf 1597587) (lf 85764591550471) (lf 1597587) (lf 1597587)) (node (lf 94569074278532) (lf 819749693805723692) (lf 94569074278532) (lf 94569074278532)) (node (lf 1646665) (lf 972858892767887372) (lf 1646665) (lf 1646665)) (node (lf 16040943847) (lf 1071964475802632260) (lf 16040943847) (lf 16040943847))) (node (node (lf 385035) (lf 100059182432263) (lf 385035) (lf 385035)) (node (lf 103915728511141) (lf 119852807929908) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972615) (lf 8191120062033862934548) (lf 14966972615) (lf 14966972615)) (lf 210014640652350)) (node (node (lf 14295474325) (lf 1035944471588290644) (lf 14295474325) (lf 14295474325)) (node (lf 105015777091751) (lf 9150639012831959007304) (lf 105015777091751) (lf 105015777091751)) (node (lf 761941) (lf 7305793443383040573466) (lf 761941) (lf 761941)) (lf 3195179)) (node (node (lf 103914654638221) (lf 8486367050803601473564) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691389105) (lf 972867688592605192) (lf 106115691389105) (lf 106115691389105)) (node (lf 108203214782563847118569510) (lf 8781541981979301953572) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3473755))) (node (node (node (lf 13221568645) (lf 85770967367708) (lf 13221568645) (lf 13221568645)) (node (lf 819750800901554310) (lf 7379562415175108132908) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502125705) (lf 6125039685380314759180) (lf 119310502125705) (lf 119310502125705)) (node (lf 974899) (lf 1071984267011932264) (lf 974899) (lf 974899))) (node (node (lf 1433735) (lf 128649974415367) (lf 1433735) (lf 1433735)) (node (lf 4228243495) (lf 7822320307239519846454) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 8191264177221939052564) (lf 14698586323) (lf 14698586323)) (lf 3227913)) (node (node (lf 819742003734659206) (lf 1117012563415990362) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 1117021358502264918) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778271) (lf 8560036935707285307424) (lf 778271) (lf 778271)) (lf 3506485)) (node (node (lf 6375596055) (lf 1053928081825906716) (lf 6375596055) (lf 6375596055)) (node (lf 6644359235) (lf 7305703361494888349704) (lf 6644359235) (lf 6644359235)) (node (lf 135805189808295) (lf 118759605190694) (lf 135805189808295) (lf 135805189808295)) (lf 3441003))) (node (node (node (lf 1122313) (lf 105557411561483) (lf 1122313) (lf 1122313)) (node (lf 10920940892388331929636) (lf 981879282807259180) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 13893198019) (lf 891813890684928012) (lf 13893198019) (lf 13893198019)) (node (lf 991351) (lf 8191264204709729747014) (lf 991351) (lf 991351))) (node (node (lf 9731940489) (lf 1035927978913873974) (lf 9731940489) (lf 9731940489)) (node (lf 35737416572945) (lf 9150620988537844842550) (lf 35737416572945) (lf 35737416572945)) (node (lf 990910679573217476) (lf 747680006884605974) (lf 990910679573217476) (lf 990910679573217476)) (lf 3195157)) (node (node (lf 14564139145) (lf 1035913683047612444) (lf 14564139145) (lf 14564139145)) (node (lf 104466222563498) (lf 7305577260705321746440) (lf 104466222563498) (lf 104466222563498)) (node (lf 193520355377184) (lf 972885282389524512) (lf 193520355377184) (lf 193520355377184)) (lf 3547567)) (node (node (lf 2214830097) (lf 5771788328) (lf 2214830097) (lf 2214830097)) (node (lf 13490495683) (lf 882780299124572168) (lf 13490495683) (lf 13490495683)) (node (lf 16712016103) (lf 1044926379995037734) (lf 16712016103) (lf 16712016103)) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 116554004594728) (lf 15235080355) (lf 15235080355)) (node (lf 98530627489893313900199942) (lf 5682263784414951669772) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 129207784521898) (lf 891809488611885104) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 9887652990688889487364) (lf 819749693805658123) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59926672416805) (lf 1116998268757737524) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436465223) (lf 7305631310497920057364) (lf 5436465223) (lf 5436465223)) (lf 136905775325369)) (node (node (lf 14161240211) (lf 981894678989979720) (lf 14161240211) (lf 14161240211)) (node (lf 1466515) (lf 9150639008433912496192) (lf 1466515) (lf 1466515)) (node (lf 12765561280206010400794) (lf 7010483408616565243930) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3522845)) (node (node (lf 15944730714125) (lf 7084369465202851627036) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575599) (lf 828750301493461000) (lf 12953575599) (lf 12953575599)) (node (lf 15168209060) (lf 972874287541518372) (lf 15168209060) (lf 15168209060)) (lf 3375445))) (node (node (node (lf 872488965) (lf 774704900767711239) (lf 872488965) (lf 872488965)) (node (lf 56628003282983) (lf 94563771777068) (lf 56628003282983) (lf 56628003282983)) (node (lf 57729796874311) (lf 5682272791614206427148) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911023) (lf 999907981276201030) (lf 16040911023) (lf 16040911023))) (node (node (lf 647199) (lf 105557411659787) (lf 647199) (lf 647199)) (node (lf 846773498580123812) (lf 1035947767908483124) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5436416017) (lf 999900282278887444) (lf 5436416017) (lf 5436416017)) (lf 3195139)) (node (node (lf 1237015) (lf 1117009265149542484) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 1117009263874195540) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810651) (lf 8191246166121964421146) (lf 1810651) (lf 1810651)) (lf 3391789)) (node (node (lf 8117414157133615939724) (lf 900805693153017884) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557171361) (lf 828753600028393480) (lf 106115557171361) (lf 106115557171361)) (node (lf 135805726957799) (lf 999917875538673700) (lf 135805726957799) (lf 135805726957799)) (lf 3408225))) (node (node (node (lf 11074183301) (lf 1035913683047514123) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 8633941012189639344172) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595131529) (lf 720652911562194956) (lf 128106595131529) (lf 128106595131529)) (node (lf 13651122103079349665842) (lf 118760007139390) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1695919) (lf 136348502523956) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 8633977046484216512566) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 999917874464931860) (lf 14698569875) (lf 14698569875)) (lf 3178765)) (node (node (lf 14563942551) (lf 1117019160485757030) (lf 14563942551) (lf 14563942551)) (node (lf 16711622839) (lf 122060287156318) (lf 16711622839) (lf 16711622839)) (node (lf 14967062734) (lf 792721500716531744) (lf 14967062734) (lf 14967062734)) (lf 3424567)) (node (node (lf 12819112095) (lf 9150566931048665137180) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 882806691161735176) (lf 15235326147) (lf 15235326147)) (node (lf 9076843046387410583718) (lf 972881984257245222) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3162479))) (node (node (node (lf 79791760605864921497911300) (lf 109955994943499) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 9150620983040286703660) (lf 1400875) (lf 1400875)) (node (lf 15772246211) (lf 972886380558991372) (lf 15772246211) (lf 15772246211)) (node (lf 974951) (lf 999917877820375110) (lf 974951) (lf 974951))) (node (node (lf 11879456905) (lf 900825487650652224) (lf 11879456905) (lf 11879456905)) (node (lf 11215908654132681310224) (lf 8043681241621995257920) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 990910679573102740) (lf 891813891356016662) (lf 990910679573102740) (lf 990910679573102740)) (lf 3211543)) (node (node (lf 972878684649324680) (lf 6715389547731715719196) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 104465551409306) (lf 5903633718300100444168) (lf 104465551409306) (lf 104465551409306)) (node (lf 6913024035) (lf 8560181050895361425440) (lf 6913024035) (lf 6913024035)) (lf 3162439)) (node (node (lf 10805813393) (lf 136347495333928) (lf 10805813393) (lf 10805813393)) (node (lf 14295834821) (lf 8781532959386884407304) (lf 14295834821) (lf 14295834821)) (node (lf 16712016073) (lf 8781650069469870669862) (lf 16712016073) (lf 16712016073)) (lf 3473785))))) (node (node (node (node (node (lf 286725) (lf 3375485) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 1053942375476805672) (lf 2617548835) (lf 2617548835)) (node (lf 14295801989) (lf 909801896888844296) (lf 14295801989) (lf 14295801989)) (node (lf 61030076801099) (lf 891806190077001770) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 106507) (lf 9060401192) (lf 106507) (lf 106507)) (node (lf 11611234467) (lf 100061329932340) (lf 11611234467) (lf 11611234467)) (node (lf 14832722117) (lf 999917873928060940) (lf 14832722117) (lf 14832722117)) (node (lf 7986667575) (lf 999910174259544138) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812111379) (lf 981890280943468608) (lf 1812111379) (lf 1812111379)) (node (lf 12953460881) (lf 8043735284817523802176) (lf 12953460881) (lf 12953460881)) (node (lf 12618104422856248672278) (lf 882787995705966614) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3162395)) (node (node (lf 85232590831888008332066826) (lf 8043555121041219354652) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559197) (lf 675614716265152520) (lf 12953559197) (lf 12953559197)) (node (lf 15772475619) (lf 1071975469308297248) (lf 15772475619) (lf 15772475619)) (lf 3342663))) (node (node (node (lf 1204359) (lf 9060122635) (lf 1204359) (lf 1204359)) (node (lf 24741763391523) (lf 119852807929896) (lf 24741763391523) (lf 24741763391523)) (node (lf 127007486189767) (lf 6493920523659648335884) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449960551) (lf 1044931877553176624) (lf 7449960551) (lf 7449960551))) (node (node (lf 11611119757) (lf 954857684640038923) (lf 11611119757) (lf 11611119757)) (node (lf 11068532857727317475340) (lf 1053952271081603124) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449731147) (lf 738671708118220820) (lf 7449731147) (lf 7449731147)) (lf 136904768684216)) (node (node (lf 46732801122323) (lf 1117002667811340360) (lf 46732801122323) (lf 46732801122323)) (node (lf 1387172460461588500) (lf 9150539933640156676168) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 999920078253867162) (lf 7305649328194964455450) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195173)) (node (node (lf 10478164980977407000588) (lf 8486322014807327686684) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581121) (lf 972865489569316872) (lf 1581121) (lf 1581121)) (node (lf 57731273252903) (lf 118759605174308) (lf 57731273252903) (lf 57731273252903)) (lf 3359063))) (node (node (node (lf 4630618117) (lf 819740903148535836) (lf 4630618117) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 7084369473998944649260) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259970569) (lf 7010456379322219577356) (lf 57729259970569) (lf 57729259970569)) (node (lf 15973810352) (lf 122058139484240) (lf 15973810352) (lf 15973810352))) (node (node (lf 1302673) (lf 116553870114827) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 1117021358502264884) (lf 3288719403) (lf 3288719403)) (node (lf 5704933443) (lf 7453376399873705295892) (lf 5704933443) (lf 5704933443)) (lf 3318163)) (node (node (lf 10256777031044682629126) (lf 128651921014870) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135802505322663) (lf 9150621005030519259220) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826911) (lf 738678305187987488) (lf 1826911) (lf 1826911)) (lf 3244337)) (node (node (lf 2214846487) (lf 954848888681562140) (lf 2214846487) (lf 2214846487)) (node (lf 869298094524989600) (lf 8191102041038283653128) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 128108608413863) (lf 972874287675736102) (lf 128108608413863) (lf 128108608413863)) (lf 3359079))) (node (node (node (lf 188423) (lf 1116978477548142603) (lf 188423) (lf 188423)) (node (lf 57727649128487) (lf 8633977040986658373676) (lf 57727649128487) (lf 57727649128487)) (node (lf 1044953874296258696) (lf 972867688861040652) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1859763) (lf 8560181070686570725444) (lf 1859763) (lf 1859763))) (node (node (lf 5435957261) (lf 900819990092513334) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 8634031089679745056822) (lf 16040452267) (lf 16040452267)) (node (lf 12544308438262509764628) (lf 7305631311597431685142) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3162383)) (node (node (lf 14563942549) (lf 774704900767809564) (lf 14563942549) (lf 14563942549)) (node (lf 12685041835) (lf 7231754255613330292744) (lf 12685041835) (lf 12685041835)) (node (lf 122610177917086) (lf 101165807829024) (lf 122610177917086) (lf 122610177917086)) (lf 3350935)) (node (node (lf 12819095703) (lf 954857684640038952) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 1044936277747367944) (lf 15235375299) (lf 15235375299)) (node (lf 66527500754985) (lf 891803991053746214) (lf 66527500754985) (lf 66527500754985)) (lf 3482023)))) (node (node (node (node (lf 286731) (lf 3473789) (lf 286731) (lf 286731)) (node (lf 6644097059) (lf 105558888153128) (lf 6644097059) (lf 6644097059)) (node (lf 47833655337027) (lf 1071931485487497224) (lf 47833655337027) (lf 47833655337027)) (node (lf 13355938164705535475754) (lf 891813893100847152) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1155211) (lf 126452897726504) (lf 1155211) (lf 1155211)) (node (lf 15771984035) (lf 1116992771199516724) (lf 15771984035) (lf 15771984035)) (node (lf 14765605060) (lf 7010456383720266088468) (lf 14765605060) (lf 14765605060)) (node (lf 136356019617974) (lf 130856380121168) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 10403094675) (lf 1053947873035026443) (lf 10403094675) (lf 10403094675)) (node (lf 3557187619) (lf 981890277923536960) (lf 3557187619) (lf 3557187619)) (node (lf 16711885001) (lf 909809593470238742) (lf 16711885001) (lf 16711885001)) (lf 3293467)) (node (node (lf 10671579283) (lf 819740897712701468) (lf 10671579283) (lf 10671579283)) (node (lf 4362592311) (lf 828747002958528520) (lf 4362592311) (lf 4362592311)) (node (lf 15638225093) (lf 972868789983297572) (lf 15638225093) (lf 15638225093)) (lf 3244363))) (node (node (node (lf 1335435) (lf 9060401163) (lf 1335435) (lf 1335435)) (node (lf 10773096719422698307588) (lf 1117012562409111592) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1035937878814244998) (lf 7305577262904345001996) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927759) (lf 999903583229689918) (lf 7449927759) (lf 7449927759))) (node (node (lf 385041) (lf 1035922479140667403) (lf 385041) (lf 385041)) (node (lf 97318390292621) (lf 1035944469373550644) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 747678907372978196) (lf 13893198023) (lf 13893198023)) (lf 1802428)) (node (node (lf 10182981046450943836164) (lf 981901273039798279) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638307581975) (lf 1117002666804428872) (lf 34638307581975) (lf 34638307581975)) (node (lf 761947) (lf 8191120065332397817882) (lf 761947) (lf 761947)) (lf 3309863)) (node (node (lf 121506840682651) (lf 7822284264148849655836) (lf 121506840682651) (lf 121506840682651)) (node (lf 1441187619047604256) (lf 6493992579054663139336) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 108203214782563847118798918) (lf 891802891542118436) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359067))) (node (node (node (lf 9463472261) (lf 900805696441352220) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 8043600165833586163756) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147973) (lf 693631313797922828) (lf 128106595147973) (lf 128106595147973)) (node (lf 958563) (lf 127557845844072) (lf 958563) (lf 958563))) (node (node (lf 1433739) (lf 119852807651339) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 8043645207327418089526) (lf 3154468903) (lf 3154468903)) (node (lf 5839151123) (lf 8560181044298291658772) (lf 5839151123) (lf 5839151123)) (lf 3383707)) (node (node (lf 12282159251) (lf 1035947767908483083) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 1117012562409111638) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 747685504442744864) (lf 778327) (lf 778327)) (lf 3391797)) (node (node (lf 4228112411) (lf 9150539909450900865052) (lf 4228112411) (lf 4228112411)) (node (lf 5570601027) (lf 8781415865796572561416) (lf 5570601027) (lf 5570601027)) (node (lf 135805726941383) (lf 891813892429758502) (lf 135805726941383) (lf 135805726941383)) (lf 3309929))) (node (node (node (lf 1237127) (lf 9328558120) (lf 1237127) (lf 1237127)) (node (lf 57727112224777) (lf 8486457131592242069548) (lf 57727112224777) (lf 57727112224777)) (node (lf 12175328513094792527882) (lf 747674509326467084) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 958549) (lf 999917877686157380) (lf 958549) (lf 958549))) (node (node (lf 3288604689) (lf 100064618528822) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 1116992771199778870) (lf 1450033) (lf 1450033)) (node (lf 121510599237829) (lf 7305649325995941199894) (lf 121510599237829) (lf 121510599237829)) (lf 3293455)) (node (node (lf 12416458889) (lf 954848888546983964) (lf 12416458889) (lf 12416458889)) (node (lf 12819259547) (lf 5903624711100845686792) (lf 12819259547) (lf 12819259547)) (node (lf 193520355475536) (lf 972881983854592032) (lf 193520355475536) (lf 193520355475536)) (lf 3473729)) (node (node (lf 1318945) (lf 105557411659816) (lf 1318945) (lf 1318945)) (node (lf 11953868501719538221060) (lf 8191210127429340741640) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1908967) (lf 909818389563260966) (lf 1908967) (lf 1908967)) (lf 3473779)))) (node (node (node (node (lf 548899) (lf 3383707) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 109956934729768) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 8560289124092278980616) (lf 56630687899719) (lf 56630687899719)) (node (lf 130857656139978) (lf 7305766433879904206896) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1155085) (lf 136348502523944) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 981890277923356724) (lf 26941055131661) (lf 26941055131661)) (node (lf 14765555852) (lf 6125039689778361270292) (lf 14765555852) (lf 14765555852)) (lf 206716307161204)) (node (node (lf 12013723795) (lf 954873081225707592) (lf 12013723795) (lf 12013723795)) (node (lf 12282388643) (lf 8486484164185122619456) (lf 12282388643) (lf 12282388643)) (node (lf 12765570287955625001034) (lf 1044953870872936470) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3440925)) (node (node (lf 1286173) (lf 1035913683047710748) (lf 1286173) (lf 1286173)) (node (lf 4228309023) (lf 6051252706886319079432) (lf 4228309023) (lf 4228309023)) (node (lf 15571108036) (lf 828759099465662500) (lf 15571108036) (lf 15571108036)) (lf 3211601))) (node (node (node (lf 1597603) (lf 85770966990876) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 864785690750517292) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 8191020978444014092300) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943823) (lf 909835988728627270) (lf 16040943823) (lf 16040943823))) (node (node (lf 647179) (lf 100064618266676) (lf 647179) (lf 647179)) (node (lf 97318390243469) (lf 126450683002932) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 792714903646765076) (lf 16040714439) (lf 16040714439)) (lf 210014640521278)) (node (node (lf 14295408773) (lf 1035944469373550603) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091735) (lf 981901273039814740) (lf 105015777091735) (lf 105015777091735)) (node (lf 761885) (lf 7453376403172240179226) (lf 761885) (lf 761885)) (lf 3244331)) (node (node (lf 6936696433977169445004) (lf 8633941003393546321948) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691389089) (lf 8191093033839028895752) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407277777123) (lf 118758262308900) (lf 131407277777123) (lf 131407277777123)) (lf 3539291))) (node (node (node (lf 10000375941) (lf 85767678558219) (lf 10000375941) (lf 10000375941)) (node (lf 1035923583015338118) (lf 7822284272944942678060) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595147913) (lf 828750301761896460) (lf 128106595147913) (lf 128106595147913)) (node (lf 811091) (lf 891817185193279550) (lf 811091) (lf 811091))) (node (node (lf 1695879) (lf 128651921014836) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 900819986804178998) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 118757188567060) (lf 14295916739) (lf 14295916739)) (lf 3260681)) (node (node (lf 14563860629) (lf 1117012562409111563) (lf 14563860629) (lf 14563860629)) (node (lf 9076653868811560468630) (lf 9150621008329054142554) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376087639) (lf 7305676353091263610912) (lf 6376087639) (lf 6376087639)) (lf 3522869)) (node (node (lf 6375858207) (lf 1116978477548617756) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 792708306576998408) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394310) (lf 999900283486847014) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457387))) (node (node (node (lf 40134926016521) (lf 105562444922920) (lf 40134926016521) (lf 40134926016521)) (node (lf 10920940888539839889416) (lf 1035922479141011500) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14698537163) (lf 101164465651724) (lf 14698537163) (lf 14698537163)) (node (lf 8121147495) (lf 118760544010310) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715085) (lf 1035927976698888203) (lf 10805715085) (lf 10805715085)) (node (lf 91880723694654925561987088) (lf 9150639002936354357302) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 990910679573217428) (lf 8191102048734865047574) (lf 990910679573217428) (lf 990910679573217428)) (lf 3227925)) (node (node (lf 828750302433935496) (lf 1053928081825529884) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 104466222563482) (lf 666607517010395144) (lf 104466222563482) (lf 104466222563482)) (node (lf 193520221159456) (lf 891800692518862880) (lf 193520221159456) (lf 193520221159456)) (lf 3195205)) (node (node (lf 4362346525) (lf 119852807651368) (lf 4362346525) (lf 4362346525)) (node (lf 14295802051) (lf 972885280778911752) (lf 14295802051) (lf 14295802051)) (node (lf 15638257865) (lf 999917875672891430) (lf 15638257865) (lf 15638257865)) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 981901273039798312) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 5903624713299868942348) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071985919098699946) (lf 972886382974910512) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 9731940485) (lf 864785690750451723) (lf 9731940485) (lf 9731940485)) (node (lf 59926672416781) (lf 954873077803057204) (lf 59926672416781) (lf 59926672416781)) (node (lf 6376005711) (lf 720657309608706068) (lf 6376005711) (lf 6376005711)) (lf 136904835801273)) (node (node (lf 7748434236364146507923) (lf 981894675969933323) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 954873077937373256) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610379350171) (lf 7305631313796454940698) (lf 122610379350171) (lf 122610379350171)) (lf 3178785)) (node (node (lf 18143888187405) (lf 7379517370382741323804) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575583) (lf 7231844327605877866504) (lf 12953575583) (lf 12953575583)) (node (lf 15570862244) (lf 8191147092427720228900) (lf 15570862244) (lf 15570862244)) (lf 3391829))) (node (node (node (lf 1409359877) (lf 774704906874748956) (lf 1409359877) (lf 1409359877)) (node (lf 56628540153895) (lf 981879282806980652) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120453641) (lf 675616915288408076) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411994831) (lf 1044943977549987910) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 647215) (lf 109955995041799) (lf 647215) (lf 647215)) (node (lf 846773498580123788) (lf 1053962166686400564) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1513254010252492816) (lf 7305766418486741418004) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3227907)) (node (node (lf 47830836371475) (lf 119855827861590) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802102669463) (lf 8486484175180238897236) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832853149) (lf 999917874867585050) (lf 14832853149) (lf 14832853149)) (lf 3457325)) (node (node (lf 8117414155484147122316) (lf 8043681221830785957916) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115288670369) (lf 7231871349203642138632) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407277777095) (lf 8560289139485441769508) (lf 131407277777095) (lf 131407277777095)) (lf 3440993))) (node (node (node (lf 13221666949) (lf 1053928081825431559) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663461) (lf 9150449846254446313516) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906121) (lf 972865489837752332) (lf 128107668906121) (lf 128107668906121)) (node (lf 2023651) (lf 1044953873557291070) (lf 2023651) (lf 2023651))) (node (node (lf 7600842271574581133446) (lf 136347495333899) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819243183) (lf 9150485880549023481910) (lf 12819243183) (lf 12819243183)) (node (lf 981901281160872082) (lf 8560289130689348747284) (lf 981901281160872082) (lf 981901281160872082)) (lf 3195149)) (node (node (lf 12416376969) (lf 1117019159478976523) (lf 12416376969) (lf 12416376969)) (node (lf 16711688377) (lf 5460866824533992112136) (lf 16711688377) (lf 16711688377)) (node (lf 122610177917086) (lf 855785095008075808) (lf 122610177917086) (lf 122610177917086)) (lf 3211583)) (node (node (lf 14966595743) (lf 9150620974244193681436) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 891813890416492552) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266164902) (lf 8191210143922015158310) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244399))) (node (node (node (lf 9740205152082650513412) (lf 109960491499560) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 10994466657705893576714) (lf 9150638997438796218412) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 15772377291) (lf 8191246158425383026700) (lf 15772377291) (lf 15772377291)) (node (lf 974935) (lf 1044953874094161990) (lf 974935) (lf 974935))) (node (node (lf 11879587985) (lf 954868683179196480) (lf 11879587985) (lf 11879587985)) (node (lf 11879702701) (lf 8486403099391829803072) (lf 11879702701) (lf 11879702701)) (node (lf 47834326425623) (lf 101165136740374) (lf 47834326425623) (lf 47834326425623)) (lf 3227927)) (node (node (lf 972878685320429704) (lf 7084324429206577840156) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1581245) (lf 6124994647185017716744) (lf 1581245) (lf 1581245)) (node (lf 1892579) (lf 909815091028377632) (lf 1892579) (lf 1892579)) (lf 3211591)) (node (node (lf 12953329821) (lf 900819985864507432) (lf 12953329821) (lf 12953329821)) (node (lf 1646789) (lf 891787498379329544) (lf 1646789) (lf 1646789)) (node (lf 16712016073) (lf 7305703380186586021930) (lf 16712016073) (lf 16712016073)) (lf 3506553))))))
set_option maxRecDepth 524288 in
private def p31236 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x400e1c083788ecb1ee43b250018d5a0f0253ac54f14e91e4e3b387928e0f200c3834fff820a05127fec14f023d3fee17386408ddb01b4029808281831bb40604ff982be0d5a7afc0e51ebd3f1e22b80828dff1ca404e46f98fc21be2375c0650182019437587f30dfe3f1c0a24ff785260be27fac08b0e893fce2a78b4a9fe33d3436846c780ca02343638fd29fdf1c243bf4fed811e02542494fc987a63f225a6c54f16993ce61678f388f1b20143c64feb81260b6c06f46e780ca030437388030da201f40038f3a9fd30c1406f4fe79eee124a7f2c0651fc93d8e0608f63028d1e0606086e70dd6200c3f986d10f023f9603d80090839121604a84849fc7025c2494fe180e20b7406f4fdd839e02247ee4fcd80ca3f327efc32f0e5d3f76084832f0e893f467e884849fb700f404e4fd985b619227ebc6d50e6d3f4e24d806507a63f4a7eac0651fa710fc20f4f1981823c643734fcf9f9e03027e8c02b01bd3f3e37586d500f93f36004807a8de31bc40604fcb80ca051a7e4c60908e53f1e19482548efb3c643be4fc58daa1e62360c0650d813f0e37380c09e773cec12447eb90161fac32e4fc180ca098402080789f7f0c0c1e247478daa1d1a7decf5501013eee074826505921cba7dcc0650086111c03d4f4587520bf2397c0651ed21ee439782470026001c7a24f6980ca1b643818f688ec71f843b14fb785260c227a5c01901823d2c35e47398f721ce27dac2e10c811de63f987788f0f1d9c3c347298e5203027d9c05905663ec610982348dd31ba40604faf85c219127d6cf7b03f53eae18182be9ea708447a94fa980ba3dfa7d3c06501c6026403d8fa58daa1b827d1c10902893e8629784cb0a921462799c0711e6509fe045827e84eb3e3c13a8f9f8e621ff27c7c66d1f1d3e7617983b09f371e6c3b386e49f331ce43dc86e29f2f03e415b83089eef023c07c82b71eed3e563fc876c9f270b7412a46958d2a3e4635587f710162022398c7e70e613cde0608f3700f51b3636687a29e670b747994edd9dba15c27c7c6750d293e3617686489f1720643d8c80b0f613e2631285d89f0f18943234f8586b20d423fcc7fb0ff11bbe37780c09f071eb43e1881e8f3f202c3cf4f818cfe153c35b4815902e205478e46c981ea1b227bfc21104693df617786488e67200c399472b8fe61caa7bdc7210dab1fcc36a4f7980d209947bc474580ce03047b1814a8e6b1cd43a282f89ef300fc03c46df900a1b7a3a1c74305f11b3e36786b69eef01640544f75900a1cd27b7c0691edd3d7e0e2819b0182026c394c6e710061b72364c08f009e02a2363c78701821b2437846bb8e521cbc35d86c70da21e147af4f738dd60302360c0c10dce1bac35d86c10da21e047afcf5f00f93dc63f987809edf082c1244f6d87a614042124f6b82121b127b4c079000a05123a2c8050e893d9e7b180c08d8b1b140604f658fe61bfa7b1c6ff0fe61baa362c6c50dd93d8606086ef05f61d2636387489ebf002420f4f5d80b208d27adc62714811bee40186fa9eb3019c02080e91eaf01e47aac0c11e6f3cdc3684f5385d201c419a82548e1b1f8438647019e9a1c7a362c6c50e0205127a0cf410e513d460e681449e9f200c3944709900a1c227a6c8030ef93d2e40286e89e93031c1844f478e021f843964f45828a01e47a1c6fb1e83200c36846f5900a1bd275ec0951d793cfe363872e9e7b20643e9c80b0fa53cee39780c10d8e1bba79cc20b048d1d0e06087431e6f200c3734f3580e20ba4799c21104a93cc633a86b51e5f3a943494f2d80e60f5c2174f2b804600dc11a46cf902a1b3c403c8070d553ca61fe8f278a8213d2792c21b043a19aa352c35f0d491b3636687fe9e470fac24b4f218cee17943494f1f824205e278ec6750d6d3c6e3fb874f90161d3a365c7f90d961db41d54f198d761e5425f4f178ee20eaa78ac683082e1412789c35d0d493c4610b80389e1f1a0435b4759902e1d62786c50f1de13c2e1c18eaa9e1317fc3224f078a7e1aba782c79f10161ef2781c1f707591d463a883ad0d961db2780c815102e1d3277fc3231d831aac76087508d2f19b434b4efd8a7a1aba740c4171d011fb63f6865c8f431fec3d047af8f5e205c3894efb8f3a3be640b87ae9def1ebc40b87f49deb17d43504ef381fe0c22778c5ff0d413bbe282879d0f4f205c3d34eed8ff61d42775c3070602037a774c22105ce0a42773c3870d5d3b9617182909dc71504202848e9dc314f423f848e9dbf15bc76ec7f90ff61efa76dc681071e0cc276cc66f0986138a76bc37706f6024c10982e505213b5604a84af07be1212769cc09087a3002768c38106f53b3e06380cb0abd3b3625a81e90abd10ae039842a9d971e0c764c7e10e013b1e2168ec58b72170c3354ec381a2035c01c4ec18ff6203210bc215042e19aa75fc073095e10aa75ec4b109093aee25c80de9d73044c26f4eb783be157a2b9c54b0ae53ad606280d304053ace06c82029d6301b407e80828ac301b422e80828abb158406d855c9d5f15141c486ae9d5b0e1c755c5450d5d3aa62e98e9a9d4f1ad4752c7f51d47205c40a4ea1823a065274fc6650cc217742eb82eb04a91a6633685eb0d313a76336867b0d2d136626b84d900713a6e10c82e304b93a6629785491d2f132c28b4e95847e09d2349c66d0d25) (ReplayFast.packedGroup 6 0x3b844ad50cba19643ac29a8936a1d704d487550ed880a1672875d0cb21d314dc42e50e785163b42872d0c909c9438e2c08616a1b70e2c1bb50cba1b6432c49b50e18a7a11fc29250df8a7e435a86ec71b1011436e0908089010e04d442e81a70e2e43663fc90c0a1af063429350d58b0a00e2869c6750d2e1fd475190d18d66189432250cf8a96146a866c089011a130426a851d129d432e09090cb09ca130c4a250cb8cea43263d187ff0d2d431e26290c58f66430e3d084e4a18319d434b50bf87e21ddc3cb50bd8fee1a5a09cc13909f5403e2c2900ea13b14dc84e4f239e46138a85dc4d50a493fa617f8fe8a1730e04357508f8a62423a85bced9128942d67ca83aca16704d427b50b18252069a857c53d129d42b61458618a15705b40dd50a98b021662853c28b06e942961818648a147084c14850a18ff21f527c8cf910d2d427e8488716a13b0224043909b83ee069284ccfa1212f42443d950958252234a849c1ef078542463fc8696a11f131428e508d80d21e147b88f3f21173dcc0078248a113023425387c2a10f023c07b80dea10b007c11a50838d5a123a840c53d0a5541fe1eb844d08551f6e2d887cb0fb541f60e681d1039e340a83dc3d3088241e620f8ff19fe201f283bc0670a02200c765814aa0eb011403380e520e61fcc37d86dca0e7067c04c507185960ea41cc506f808603ac138844700f941b62c38616a0d7010c21d841f20d33fc403d50678b4618ca832c0fd0ac301542b050638cd6085c807c58300713a1e0e9832f0289011e07380470139117e029845f010539d62c6900e9ce7144c2af45cf8b9e127c2548e728b9f3a1c24e8e748b9300d40888113086617242e7866a87c70f8c1f0866aa0c33d04124505f8772080a82ec2df01fe0ee4184505b840e3f047a08246a0b3113c2165057893e1f0a82ac3bb0d5d413601e84452099414e2c08596a08f0e941c19046a0a314bc3f4504f89423c62826cec700f51b8e39c86e30fc5412e0848184a0930ae43575047862a0dea822c39f01bd3aee0f58ebaa08718dc06f434186920d043354ebb85da3aea820c4b5086140fe2c0861ca07b1bdc370503b8dea04ba81cc4b5085540de370809aa06b1bcc38f812d03f640ce190874f0ed60eaa818c44f085540be2df8432a05b3d1c127502b9d920062814c2bb0d5d409e1eb842aa04b0ca41b050238f861bc4368878700fa002420e50218a02052a80fc1eb0abd40761eb8432a03700a411a50198e920bf280bc5a108653ffe2a086ae9fbb1b5403e4fdb896e0f5c2164fd58796107a7e5c4b701bd3f260da80a89f8f0bb41d24fc38a0a1eb432e4fbb825e13842884fa78dbe02721eec3dd07b619aa7bac1d10f853db603c8f431ea13d6619083311e8b1d643a64735858e0a54104873505013cee40487c10add3b1e36986df0135205e0da86ae86ab3dd4141434d869a198c1aa46eb80e21baa2acc1d70ab11bfe04386fe902701a479d481180e63b1a363c4a30d8d1aee03586ba901f071c7ac480d85963d12405c08d1f91201616a8fdc900712947b647fb810e3e9a3f9c1c71ffd1fc60398fc68fdb071c7e547e7838e3eea3f2c49d1fa91f8e0438fda80fb019403e407980ca01e203fc06500fd01ee032807a81030194040418581120612123c069048d0276043809c8503022c14041878112061a0c4c089031110860358420883f01ac20f4099810e0262237c08d08dd1076035841c884b01ac212442380d6108a125c0690495093e034824e849301a4124424d80d209320a5c0670295051e03381468293019c0a4414580ce0512236c08d08d911c604684708137021c04d43258ce20c92191c67106450c9e338832689cf19bc27344e58cde1392190c67106410a0e045828288e7023423944e38cde138a3f0c7fb0fd91f263fd87c88f571fec3d5475d8ff61d723eec80b0fe11cf6405873c8e2b202c38a46bf8fe61afa3e6c7f30f991bde3f986f68f87200c7e146b990061ae23c5c8030fb91dd6401878a8ee71dd43b947578eea1d5a3a0c7750e811c763ba871c8f831f0c3e047ad8f861eb23d1c7c30f451c6e3e1871a8faf1f9c3eb47cb8fce1f2a3c4c7e70f111f6640b87d88fa3205c3e847c7902e1f1a3b3c7670fc91e6e3b3879a8ef71d9c3bd47b98f721f8a3e7c7b90f9d1c8e3f087228d87201436146bd900a1af23bbc8050eed1c9e40287268d57204c355480990221aaa3f8c8090d551fbe40786aa8fd32034355465d8fe219723edc7ef0cb91f663f4865c8c471f6431146c38fb6188a00cc6c300311afe35f80188d7b1af400c46b98d7200627d6c0e900ca3eb280ac1cf05a20e6279cc0691e713d4608480671ea140460e290109f2701c47c94ee981263ba2772c0931dc93aa60388ea884ab01c412a425d80e2097212cc07104b1095e038825684b701c412d429181260a42216c0730859055603781548153023c054408380da020a750c0911d4106560488194885f01cc217443180e610c277ac6891de93afe1ef8ebe9d63014c7584e9b80e23a6a7d6cfad00f1404e1498234a023022408381990309403e2c58038a01b1d4c39fc7e70e7d3de60758f7883730e1415e41b783721ab40db500b859603bc1d482f6a013097c17c4fa3839e01a41978fa28ab3155c2ac8744886701cc21950079eca1d82802c1df0ac9)) (q (ReplayFast.packedGroup 6 0x9a45d94cf984ca09846cb4cb380e201b46598921126a250c47a853509861a1c2b787bd0f7e1e7c3d584e30a0a10e421d8bc8996701cc038806f236e2464417892b11de240c46485e90a6a1a141868d5519f237b4659856f03f207cc08284150f7e3d8c3ae91b9871a0cc28dbd1b7122e46d629a91b50add46de03980710bd2105c6f651b589861ef43df874f0f3e1eac2718f1507d6239c460830d064246ce112859ea34b239c47791a511d546c61308c0ca35f24d447a890b11a214d4186856f0f7a1efc3e2874f0f561dcc190825f0756250c2618687065e141a8d6c07300e246a28d5c07300e2221c43d88830a6a130c2b787bf0f563c5444791a98afe17728d3c07300da2f7c1328e0ea34b14d48d1c4c31e2a15bc3d387ba9fcb1b5c3c1843f1fc941c60e490708d771aec12451a18522467e18a919d87020dda8cdc20705ae09227eecfdd0f31466625b842ca32f171c8a1519581960324320505f81fe417a8c9cf2504a91e4623786330f721e428c8c5150311463e0458089179a0dc45c9518d80ce0754377518b87ce19aa8c4c2cf049d461e0e9814a8e7703d4041428185021cec3b38632a2bb45743195185a16a3e3a84ac37f2129460e0388257005e037a8acc37f0d5d194e329865522b146060ee9120924714d4491517f88fe12528b8c57f22e1100e297854b0a2d0fd61fa8403007145f61c783ac9c6b38d45f4843b1c8145ee11f8dd8a2f300f437f5061a0c201f28bbc66d0a6e3e428bac7a70a0d45ce04a808f0a82124a8b8c5f30b2d45be34486a2a2db00bc12a5123a24615c2883d107128945ae81587f28cbb19743d184e2a2d3151424951678fba43ba8b2c7dd0fee3e3a646cc99191a066c6145163864645863ab88010d2d31661c28c58a2bf0c34191515d8f721bba8adc4c509c94566272914f864641ee3ab87a49f5713542954d1d803a00bc11a4d19811e024c16045b78b6e19aa620c08f01223464645819f1881326e251907a98b3023c0498faa988f311c8a78c9b033a3162623cc471a39323e3ab8c8ea2af0f4c88c51558a9614628a9c1ff078545463f0881aa187430c3f44c8f90021a4a623cc8f033e311a8a7c199033630aa8a6c19d18bd452e171821904ad45267a18144a28f0b748a142a18ce21d3c3ee82a1064d087e10f82210cd5451604582c70ddd450e1088256a28301a410386b8a0b30f5c82c513f81fe0efc184513d8b5a108a89dc1091ec544e604684a50f8544de1388dd8a26b0b540eb8f72a26719f435a513181fe077406f512f81fe44b60ef80dea25712dc218512985b6185c1484815902a1fd2834d0690839449e7c58518a24b03dc6194ff1893a10fc7f884228e6b182439a4f99841602647cc827ea09707348254fc59f8a12fa891c7c11011448604982e501bd447e30c8ed4a23b0ba412a511b820a042460e51198d7a1b4a7b1c0671ec53f5e7eb827ea22f0a5c88ac20b04fd444e0308038a2231a34335510f81460afa886c4ab0b46107a885c0dd0196095c0108082a213078408a8154915f12bc4574f67838e3d9c0a451058a6a15bc3de87bf0f3e1fe427384e50872194c349460f8c1e0e2c13e8374a1d33bb43b6509587360c541ba50938a8a029c0e0495f9d461aca4a7c38b2125251626184e49247130c49149378f82207a491cf8109ca21763d0881a8c231a2c2fc86a289e7184449b84f321d2253c42e8089010e425487487170e3a1e843d587c5128a153c2618ed9124615ba308c61112be143427951018e2a1ef2874c94f21d143ee2cb83eb09c5253e27988d321f6253a491c61112be19fc28284370a1e248a87dc61112be0224046852f0a96433c3d987b10f421eac3de856f0a1a143c49b8923128a131476c867f086e141285bc4d51e5142be17283a49e0f135427a48d387063c1a457c3df085913ce88081210112023404384f30a5a42bc49b85430a7621744a790cf0f6e1c740d344f3a1f613cc884893709ea1984308895f0bf21a82279d10111a622bc85b893709e642e285bc8d3221a22ba469c405126e42bc88283eb080a24dc469866f220e42da469c6a911a544068808937221644361c090af0d5d442e8808937115e442629a866f0c22257c043808b11a61fbc39f82a7044a17e44adc6a10cbe166247bc5f92151234e308895f0c42256c2fc85810d42165c2cc868b07d608944a288f71db2234c3d2830d0eae0c82883c7a31011441629c885d22070e0c35750af81120234881908f215d440e85787b30f4214b4308895f098a138c1f585f90b2e197c35051018a8213dc4a7808d010e13f44a285570aba3a242448c86a1ff152c87ec52f0ae113de29d84d509ed43de0c69080a1e319b43ee50eb89aa13ea866c5fb0b2d432e05384968c2318441f5808d21821fdc3d880892196433449b908f129e14d433687dd21e222bc31090eaa1e3023486087f70f62022486590cd126e423c4a78715070243c487b885ca1e314d40448087212b42540d34611811a43043fb87b10112432c8668937211e253c29a87f51d461f4c3cf808b09c6130432b853d21e2256c308862121f742e445750f78a7a029c0c681bea1e314f433a858108fe14948788616a19b022404690f7219a433c4a790f98a7643d287bc52d0a5e253c26a90f5880a13ea879c54f0ae143c631285470d6543be3fb90c0a1d7) (ReplayFast.packedGroup 6 0x10d411480d3024200fc082856d0da21b4c36c86fb0dbe1bd43a48e871c561be463a8c7f02ee417c0cb8fba98ff01bc0398cfd00da04840388dcf018a018c00d8e0f234e0b2417c82930152122471b808d0f8607340bb81ad1a651be6036807317be00fc069809b0fc6065c0cf819d1ac634cc1b8905f1c020a5c707456d80da01cc5ef8e3f00e2373c7e085951b4506d68da807300de06d487c8d0c836b10d411484bd236a46942b681b50a2205cc22484bb01ae034c03986f916ea33346678c9d09de157c2898c7f195a00540848c910a46331c236878f0daa3292656c073193a329428981c700e201cc65680d300c61b4436b86fb0e0e1c8c7438145030e07ec65f832919220e9c7e3852319a2331c16b9088994b01c40398cad1f8216546524d3d810e00f404d86e10dba1b547b287c300f208ec0a24c7f80e6065c63f8c2f03363244291849298ff031400d90b901511be621a8229097a46d48d2856d036a14442708173088a034c0398027007e041487c8d7b1cca071c27484ef207a31fc37c8197033234f4244852503291be603880731bd600fc06a812f0dee1be439086d703f63f047bc83a71b663e5c710503d833e40f287cd1a5086a08a425e91b50ada06d428880d701a6157c69dc4d521f1347e1c080a89a17342c68f819d18b5342e0cf8199189506d6222844901ae034c039807100de01b48d78e7f1cc6342c6f48ccb02f2157c01f81050a7a16546d88fc10da21b4c37d86df1d0e39641db8eb50d5e065c0da809b18f915b60b291a5088a11248da84bb097a08a4039816d1cfe398c6bc856d1a7601cc038816d1bd201bc6858e630242476c3d487f71f1e23748ee83230eaa1e8c76c84051271477632d86550a09476e0e381210e9e1e7c76c91db064e0c8c7e0830d062245228edc4051189476641287c2a1eb150487a51d78cea1aca704c47f0c2d34ee03780731a16071c0388de90b2a36c41308fc10da21bec3f68149001a0424197880f1a76396416783711c1146968da806d00e646928eac2290a2146d621b843f0452035c069806d236a2fdc5ee8bf923aa157c26a853b02da13ea8eac06d086e10fc5fb84350a21472e1e9846ca36b10d411484050a2246d289dc1cd2275472606980271e1606528dace85235d46ce3fb874f064146b68d68b63033a2e328d6c19f03322d8281ec09b207a04ba83cc06d010e02345b2848917c13ee616b82c917d2190c5e84e83a39a2f7a114c5f904513716039806d17be10f45f34bf18f3e1ef443dc5350ae120b600b800720f11d76039806d175610f45d042298eba08a47428e82845346d46e280d701aa034c1148bf1074a20b48eb91c911f920b62878dc4845346d46e2875d0d3a143c286835d11fa245c4738919118221ec3378535061a130c11491b306421d543d187c109c615c43a680f111820c3419087530e621a1c43d882d00e601c403187590f4e1414283849d02863ee449085dd0af21f627dcc23f06620e341d487c31d2a09cc3688fb88453245c2618687061a14d4416806307d6138c8d6879d0f4a1e7c8ea87590f4e1d5c3de823f0a0a141c19083230ae20cc424e841902860504024822901e20e347a551b586be37143ae85f90d461a247428e8323aa46d48e551d78a1e239a8dac071236a375a8eac50f1241474e021807b07e21ddc36951d189863c521e3c38506060f1a5bac07316ea473e21f844519812dd6039806d16e72dd421b8b72a39b10fc2228e30a36b169c729435b8d160d6c3514e8380e601b48da8e830892300a8dac43f087a305a8d7c07300da304421f8e7c9b8b3a146e251ab9f821b4412287c29b8b1d74039807100da30446fb8e7d087e371413485f91d213716039806d1b8a21ea8d2ce85180541ae1e5906a9b8b17fc2334d8d80e201b45e18d8d04d637123aece850eb93a3e12f826117b13976069807300de344473b832f0b5a39747e38e8ea2df0e2c1ab475d8eba3a2a86bc06d182140ce1ae888711de23241328261065e3d1e19690329d270e3c6ef4e8581ae391e06985649bfb093c7a3814a996732cc6fd8deb0b4637f2659ccb31d0616947424cb38b4e16b4749475d8eba034c06b85650d3e391a3aec0d501a601cc038850f0a1a435c1af869d06ba05b40b991ab074a45bc8d28cb30bbe1894340875c996746bc659475d80da1acc40f87c10ade14d447f88c5071e1d728d2c07300e223ac47788f50a6a19fc2ef856f0c4a257e4af87baa2df1684659823f11d646d447750d78a1a143c5f8916f21ae469447a50d7a2de2fc406980d70aca143428780d52396435c1d28e2f239e47443428417239947461c788fca39f0e3c48550d781a6035c2b291cb0a1a1a8c339868921ae47348e78417126a14d42b7837f0f7a0f0c3cf81ff128a216c09488d0a39f143428789170a6a15bc1bf87bd07861e7c0ff8945109e04a446051cd81a6035c2b28071128624ac29a856f0f763a8c35985ad0b4637ea86bc0d301ae15941c590d6a39701cc71e50d78ce6198435b881f0f8215bc29685350a5e14dc49890d710a147261c785651c5d2fc634586a28ebb0c343408f0f1032206c3a7875d06420cc4130826317e1471e1c78f0f238b0eac8e1c77310412f6e12f8bdaa3830e2405382c2a1270e2484951bf831a06ea8dec2ab061146ee1bf83c4a36f0c541ab4ded9b1a))) (q (q (ReplayFast.packedGroup 6 0x1bc8ef8de71a1238747bc8265059239dc412812e8a9b01cc03891a71b9d0a6614c8eab05de336c5d08415024201cc038806f00da018c0bc854d23be379c6848d392096071c08280e9007e1c2c38386d50dee3d947e0812d1d0e1fcc18690348a9b2e8420a843523be208c03980711bce153416a82cf1cae0dc4703454d80de01cc68480711bce03a401f801b005204bc7e08daf046a0a4c15b82ab18f63e64703412f838e0414074803f00c61b4436986fb0f861bd43f6812f09c215348ea4cdb9742105407480c500e601c4037801b032e067c0cc8cdb1bce342463d8d39038e02a41498ce11eee0abc6d78e071f82081c1678fd699c301bc0398d0900e2379c70e8ce11ef209947ef86d11cae1ccc1b891151c0d336e20a80d3032e009c5d0844519b6065414c8efc9a5714f42494ce180e60b2416a82cf1c2e0dc46ff4cdb833203a4039807100de018c6858d2b1a66338469a81c7091a122469b8c93011a126c6988f7905923d5214ccba1082a048468f829919b6025c0cf81b723be01c40398de7106e40941328e31056a387266dcd1f00e6366414c86ad1742105466d91df204b01cc0388de71a7236bc0cc8261070620da14cc07303660a646ccd1df18f5347e20a812100de01b40bb4299882a067c03991df07060e041b5883f0532381a0d9c0c5003606cc68f4299852e0a646cc501ba04a41d26ccc6ad00e638c45ff8d989c63006c80d4bff81aa031482a8308974301b40398bdf1c622e845ff91df8ad606d272ec19f1cb946be062801b056602a2824c08b04161af281ec0451cbb039404d4e3180e601b40b98c0099b7006c01490290469336602280e52079334e2cb8ccb8cca13ea660c6211f212dd62028b6e8adb153c11444158ada1054039806d16ea39745ef4b75882a15b45ba4c0d80e601b45cfcb9f174a10dc5d04bf380e601b46068bf317fe110c6024c0d994e2fec21b8c0c96eb46bc5ba4cbf886e2f0a5b3cb6b086e2d9a65ccbd3086e2f5a65bc06f00da2e0c657c437170d329e21e8cbe96eb01b45ba8b769913151427d456d991211142b68ccb00e638e40b68cc88fcf0cbc3f34c9f85360272644c073082a15b47188ccb02da33025b7c57f0b2d15b621f841500e6220c6658415087610fc0b68cc2882b32e4665816d16de477c2b6806f082a1404644441596de15b48ef84a91972332c038806f23c6110466c8c89195e075420a8c33091a12246698c93196e0234031905e99270354062905520920c2220ac03d01c6105465b8c9320aa01c465780d5018a018c18486430526336c16b86fe992701c4657806f1912034c03180270a8a14f40b98195193e337c649441581c600f40388caf00c6099420a8595194d478e0368b7696df332c65c91df00da10fc2b6856b02e62dba8efccb9199615b403991df199215ac0b98c9ca3c313bc35751df997246be0b68ccaa357034c0138d678706065266fc0e919bd32ee3ab8326997301b4665856d00e201bc0318cb9095246bc65d8be319fe374c22081d50a0239242ca81671b4a359c020826101d201e43688f4d0df605243f6800d002a46ac21251af8ada32e40368ccb087e46ba65ccccb0ada01cc65c8e3902ce15ac6b151af96e2059c2b58b9c9c8b19e434b4cdf8212337a665c56d00e639146658165235e477c73b51af82ca456c038806f235e10ec21f8e691be234442ca85011b6e098444351df8ad635e28eec6931e360c8a82fc0eb04ca0b243e18f630da2001403c4cd78da201e2665c07320be332c21f8cd6a0bf01b45bc4e4580e6417c71d843f1c89456e882915a9cc7398c2238e7ea3b710ec2208e70a35f01b45d3856b1811456e039806d1da6304a882c43f08823a3287cc20b10253dbe1678f6ea0b7098482d5089902a3e3a82fc06d17c91056164820705361bfc04e84150dc21cac1244fad8bc2250a7afc53122b53a166b3843f1ac535ce6b8843f1ae539765ee843717c5391e21f8e689c6f3004710ce63088a39da700c7f71bd31d3c8af4db380e601c46f44d3d9cee112473f4cdf833634f2107c20f041a1f6263ac7d90fe91b3636686928adb01b42b68c751d0a2dea663c7831ee23b247b9800d028d32fe21c8bf498eb15b463a4cad8afe16625edcbdb1791329643281f7122131d60da806d181201b40da816d17c5177e0448f5e8adb15b42ef816d18e9177e2ef85e3036a329465f91051f1e1fdc3ff88010e9e1f043b985750ade14b42978537195a08942ca8327119a3c1c4624cad80e232b46634cd1826a210a663c0e900e201bc6888df11b6e071c020820700f23eb436883a71e9e331c1d58ccf85aa3f7a663c0711be201bc68882c90fce09241948e5c997f329421d85df036a08a40388e690b2a225c656cdb704c237c2652c1b51949177e2b68c75036a177c0b68ca580e639da2efcc750ada05b422080d71c8e3a422b6c56d0bbe11047428cde98ff1d3c19345df81ae034c03985651999176e2ef865f0bb515b60da8073199206d421d8cc3080a10ec6618071195e08a42ca8ca704c215b263ac1b5197631d40b381b51c8931d6037806d02fe10d4114851109e201cc0da88839c721be621d8e328adb225c8828882836b10d4114807300da46d40da8bdf239a38ec2b68cb909e214422b6c1b500e646d40368bdf1c764734224806f19fa01c46e784bb097a) (ReplayFast.packedGroup 6 0x366a37ac063077610fc01f81050da21bec3f6840f0912324c7118d9b011a4502097c063077610fc220812f1c4e0adc5ff43bb838e03a40828f7904ca0b2436886d50df63d3c3f684170826422a097c1c701d210ec21f810500c616546498e1b1ef2099416486d10daa20947b986fb08261fb204cc43b087e11041dd809918f216546424099888210fc21d8071013237d42ca8de28133067c043822501d200fc21a8063003600a409780790dea1bf436f901301311bd60e380e9007e04143f987ed047608e420784131e950eee0748441087e00fc082807100c61bd41dd8df50e4e36e237ac0e9087e035c069807118de31947e086d10df61bdc2b28c8287771a7c0748435087e00fc082819f11060eec03c86d30dea3eea1ddc3bb1b19220e34f80e9086a10fc01f810500c61c9c0978f791b360eee35783bb17fe0a4c80d412f833e021c0e380e9007e041403186d10da61b5c09786fb0dea1c8c16482d50fe604b47a381fa8e4f021c3934829887610fc220803f020a01cc03880631ae6353c6c1882918ba021c07185951a8e1c9e10387271f82103c88c4829905216546a3482980e2353c01f8063040e12246498d7f1aba02341e991191ef11c9e1038261010e038c7e086d10df63d3c8a08147082202ec12444ef882a0a6415c81ad088210fc21d803f02e60414039807100c613bc6b98d4f1b0612342ca8c5d1a8e121c04380e31f82081c8ab8d7e89df0a64220843f035a105408284350e4e13bc24688290dee4752414c0e9007e01c437e8ec90dbe1b5c72e807918de3214130859518c91c9e14c8441087e10ec0d682b9086a39b434f86e38a8214421dec19f033231420d6c1ad0532110415c80710e4e0ef4280894906be240c81985f91bf10ef614c8727035a105421f82b9024201bc036822902f207bc2ba87c50ee60ef441486e30d5d20a60388df1077e38941328896877b07bc06980c5077a2444101838911663e7444b48178dee3a1c8444727882a06b414c8441087e00fc082812100de01b47c781790ffe07bc3e085750aee1bdc29a853720761bf22a6c38f11dd0ede3fc8f8e835b1054090806f00da05e415c829922b61c9c20a810500da302424e83b701ae034c06280630406065c0d6854d102e03047b1870d0a02435c8258eb7031a2e5240bc06d181207548d2472780e201b45e282c905ae2f643218c148a9b01b407380f316da2f643718c92835b021c0448b6d035a2e521dbc07100da2f1403183bf076e2f645f682c901e60cbc0e986c506b220a215cc299082a01b415c8be3086e37145ee854d009216545d8454d902e01b415c841500de2e040828be30532127421b8bdd0e4e0754280854d0dfa37140388bbd00c616545d882070d7a0f4c5f0848916ca039c7dc8f62902f0ae4036829917c610dc83c8bdc8e4f0ae40368299236a2f8a2a6c2b900da0a645f1841500de2e0408286f7236909060228087020a071c72e80e50dc21b747b286bf0f8609040a242b98a9a03ac14c843f1c22153407480e3053210fc06280730036220c63b8e85091a1abc15c8fc88a9b0a64220843f00e601c42a688831ba639247e087268a9b0a64220843f1c921b4c2a68d1f102e105414c843f0dbe00fc243848918ee026c0cb91591d69205e20a8299087e01bc67f810500e2374c368803f1c8602341e991410e4f16546d246f783aa14040a3454d853210ec21f8e32853301cc5d086f70532473471c4299974201cc37b82991c7e112471c429997421bdc039841500de33f471c80ed00e2373c03188171c7a075424f82991c1e15341648f7923b21b4214cc6f717421054037807319fa041421a82990e4e38e407688171c7a075424f8c7b01a603141dc8203070647842fc851098f701bc0398cfd00e2373c031834d1c560b5419788290d89205e37b80731c72151c0da4727882a01bc37b806d024205f237bc29900e61bdc6738e1f19ce31ec14c8415174200fc03980c5003631f464f8db304ca3de436987270b2a36c4103848d045e0a4c40b80a8993f01cc69e4c7d80e634f4075803f00e636cc7bc86d10da61bec36f859518fa01cc04d809d033a327c14b8cdb1a4e0dc46ca4ce782e60a62670c29b0131336e039806f19de36b40828e8698f70a645d0807302e6388262dcc5b088a111c73d4c5b9cc2112473346f7877e035406980c50dc61abc89f838904051b8e06980c50a8a080a14ccba1082a01cc14c8d630dee356c37180731926123463d46e380e600fc62d80e30dc640dc0398c5b01c601c46a6803f0daa01e47e082691a8a35f42ca8c7b9ae211146bb46e380e6316c071806f19ce04140388d4d01aa03146858c7b1ada074c16a832f1d0e3f7c38182610eca35141cc83a706120a4c15586e31aad31ee06a80c500e60ed41b88d571f6e1b8e03880731a9a082c16780e30dc609fa37bc41500e601bc14c8ce7020a01c46a68ba11ef20b2436887330df63a1c6b686f718f6316c6858371222e355a63dc41517420a6403986f7032e01c46a68f790db21d24164826501d6031400d8ff701511bde039806f19ce041409080711a9a3de436886fb1d0e35b436987270dbe00fc6bb807100e6353413280eb018a006c22284491ae635f42ca8d45040e026c1178c5b05260a5424680a91aae0dc40ddc38303750a6666d82991742105421a807300e2)) (q (ReplayFast.packedGroup 6 0xffc2324d318cda19bc5594d2783b2037a690c0671ecd347e2d388289a270d641a64d1180322302687c54f1571245e00c891699ff07dc0d14cfd810605e267dc51102f533d61738646993304a40fb8c9899e304a40fb8ca099df043c09d4ce98c92193417385ef0c81339e0ec820299c714f485c4ce1850a064406f4cdb8c4e3a0265fc4e50cb60c8a65cc2e70c911e462538790996f03b47f24ca78bce45ea64fc0f305f9324e0349134990b03b47f84c8383aa41da63ec4ab20cd172625b85c88d8f03b43634bcd8cce2f325d3c0ff174d2de633c8b7898f7476c7314c7983a2464263ac53d22fd31be255913c98cb0b7c8984c5d8a5e433a62dc0e7209930fe168827e901b03bc406480b8946202a401c06b10051fee01e87fa8ae714bc2b9482b8a7620aa5d9c21b1765205e24d8816982b079437f46f583ca1bd2607c0451cb930361c78f0e980f07ac7e347f38a6a25123f8c0670fe51f8e07e87f08e77038c3f142b98b760ae2027c04f0e752ffe2d686ba97fb0634293866906f52fd625c82e701bd2fce25a907e905706344154beb842209525f0c315069d2f6616e825a8f031e04001801120d12f361bb837d07023ba25e4c0f71f912ece1998258974f0efc1014ba384220962416d0a10d2d092e416824a9743199c2ee4b9b81d61aea5cacf4300f52e4e14a900a8d7720b435d4b918f3212fa5c6c4b9203d2e261059188970f017409d4b79898614221dec3bd229a34825b6cba716da2e2483a8b7896fb10fc62d4b6b8d1a15fc2eb48b391663b4a5b3c37b05563b5a5b1cc131167441469e48838252248a418c20705aa091a415c4d50a4d20a633a8f2f0d65205e1e6846c8ebb0e941bf837a8e4f16fc8cc471f84323b92026c04d08860fc237fc4b10d97148c2b144158b1611f430b441383ce0e92208c28b05790ae632f86651e4a0a6616e82568383016c05441b398ea1a4a00cc06f053200640d981c1087e34420e0c06f00da2e220d9c06f00da006415c8299036607040b98b7c838310fc037817319d106ce0d9801905321054208803f087e110420986af0a7a4724038806f038233d46898c3f19c6121c2ca80871cba041c68786cb19e1104e357848d0381104600c806f00da10420d9c2b902e601bc0368019053210540d98b7d0823477c5c341b382e61ab40378071007e10fc22081c11a2633d42ca8cf104c233a40748fc10da21b4c36f81b319f6324c5ff8c3f052641ca0d9cf4f00de01c467a8207059209242088413187e06cc6718089020e4502209c19f19c1090613282c91ead07060378cb7087610fc68341b58a8213ea0d6c4371815039629884c509c502663598ea50d2d00660d68415020a0ae414c807100da05cc04c8019038209040da8087012e011407380e5082614f42ca91c9235a477c04d8b9917462e5c365c6dd07a64502209c1c11fc606d2072c43d00e201b4031875d01ca2f220dac299082a0ae40d6809900320704120817300e201b40da91df17310ac63658f8e836b0a6420a82b9035a026400c81c1048212740b9810500da0ac45d18b63011a12340da84bd03aa14047b182c919262e6a158c41505320ae40d68099003207048ef824182e601c4036806305622f0c5d280e5808a021c08281c701ca090472e42b182e601b45d28b6b091a0ac46498bd6856310d40368c07094602340388bc3020a0b2415885010452101428841c18032121c37f81c084831b8436f8f650826051c05f840f04811bfe15c905501aa03143578381061113be15683088383006424481ad01320ae40b9806d0382021c5b591df16c5070600c8489090e06b404c82b902e60a6420a812101a601b401384ef174a2e6c5b1849d0eba03cc37f81d5039a2ea45c68523235607040ca46ff808a01b40388b990592018c37f829b0b2a2e5a277c0190912026403684ef23be2daa37ac523032913be0e38099082a041414c807100da018c0cf80e5207a1b7c8ef841317860b245eb42b1838e03bc7b1412f846a167200cc099053201b42778019010e02245b381b3172610dc5c8401989de0a6404c812f00da006465c82c9035a0ae40b98c0d01de071c20a810500c6104c37a8bf505620f2c0259048856301b40318bf5179a0f2c02586bd040e2ecc1588e3089df0a6404c812f00da006465c82c9035a0ae40b98c0d01de071c20a810500c61bd45fa83cb00961c7c39384ef082607ec82486bd032e067c5e6820716ce46bc5d9472780da022c044882b179a2e4c1b883c48e3f04bc16480ef00da0ea45f5918f00da2fd402583cb038e04bc082806308261b7c82486bd179a081c5d98e5d1f662d9a209c6fd08261ba237ac099035a0ae40b991df18191a7e29e819489df1c8438f8f650f86104e209814687770ed41d24019853201b404c8bf30c860eec2f780188777303c21b8bfc80330a6404c8415057206b40978bf30d3e05cc606806d194e0bbc03185ad1062223c4ae801923be2fd200cc1050796012c7c787fd0e6209ec10380191d92205a097c07100da32fc5df40998532110421f843b082a00fc0d682b902e601c4277882901d202640978df51bc60eec03c8c930b2a36321ddc43f087601c46f1810501ae034c36886fb0eea1bdc3f68df3081e104c244855f1bde144c236412f81d210ec21f8063077604bc39386f51926386a393cfc11926) (ReplayFast.packedGroup 6 0x40de1ae86109aaf193431282e10c1a190432b8e811eee355a7c8cfd7187a14f48ac903d187a025429e8d95032e40d481b869103ee3e445538511207617bc7408ebf0c9a3ac44594f918c423e4281bc6910a7207dc2889036a06b0ffc2fd84970b2e1b243338d3300e640d281ec5390cde11ac51b8a9b0c421fbc8b287d71ece2a6470f8a910bd627ba81dcaa715863c843ff87c11a1e21ea7c8c6750cde14e47c8503794723afc51e854f0ae239f474587bf087a0eda81ac3ff0bf6125c2cb859f0cca197c02c9062a0673e744bc500b9ece18344cb8625201540a63458fe4989f313c74e41fd8a6a3602050c0a103f92f8638f8be0a04b07dc3a8501f9db22ae280dc1ef0761404e76c8a94a01717d43224ff786b22f827f8c5f51fcb0d743514fe38cea33027ebc1290a7236027e4c6250c193f1e186832097fb14fc1c18bfc9f770f948c54cbb99761aaa7dcc6210fde3ede3eb8f669f3317e43224f958bde3a042ed864b16d63cca7c6c2251d013de626081830a4d04be01b8023025d0f9e06e80cb07cd3d9e2bd86270c193d561bf831507360dda1f3c3091af904be1f383d9025d3d1e0948d809d4b0c347524d818ca63602797c62715311d461c78750875f1c743b981f707023b441ba81830716426c1d7809705de0afa791c5f70bb53bee2888dd49d4b08941904e818afe17bc2cc4d9589ba064c2934d7f812e0b0a674c6711f212fc62a78bf10fe5312e2a79122987b0e0429e862d17fa00ae1c0862d19c633a485c848b090e0afc16082331d0200ac06d8d511afe079c242803507ce04ec2cb85f90bf63652015c62d0702338c67490b9090e122c15f82c104663a0411882ff060a00ac04a8c4b187a080c23a8645007217ec2c8831d1d623b447508cef022a19ac1d28e85867205da740c37506f2199c18a831d1d4a33bc2cb81950bf217ec0f08d9586c23ac40bb4c3d812a12cc1768c3c9aff07640ee83789aa30c541d1837499d30e041818c53857a0afc245902898a30dd40f1819498933fa462482310579313e18691b298973fa47c68c3c98933fa401c80a5057d30f67f4910f01bd18b6757862c96c319d46a8462d987a338c76a862d16c242e261ecce31d023a141b88d7f1d4a42e42438ce901b612cc0ca86490c8a0aac2f785f90bf61674041914b0cbe36525b0c0ab002202dc04480870916121c6258c4f18a6312421b84bf0f323dc436a841d0a02314461e80ab00060224043816100f62d82742c0c71d093bde3fb87b11d313ba60fb8d849dcb2db434b4133826600e2769cf1b1f1d3aae06d83a49d4b07641018e85832a032c01a84849d03007c011819501b6121273dc3d91ced04e62a08407027139de28684f49cdb150485c4e678032249a47ec01911f934e60fb838f1a71249600c89249cc719b433888dc9cc3142c7944ce183260a1c2a08ce10072028c72ec407092d395e7118f8e9c4b0484191402b80563892721c38b0d6d18b6757862c9c671314235854b08061ecc3d887a10f7a15c427281ef1c6304848494e2b8d2e1fdc711874f0cb60c82713c681071e1ad20fec1fd0379389606b84849be337c45584e238a8a1fdc3cf8f229be315146f883eb219506ce2bd86770365088611082130b31388633a90971c0d387e1ff91709c2f0fac2cb4e1383ea3c62708c7f91c1f178c7c74e0186a237fe0f081150329361e1c78a8c9b031a5c65fc7f70e9e1e7c65f4d79a0f613926bace991df61fca6a8d09f19fd1d463a8915e9a9b06548ce4c5f8be215fc62f4cfd83ee06a266dd0c71c0d32f62f88b6e98bf1a242eb4b63825232f25a6ce111ab215ac7094b378a96153c59b462d99c63b5413e846b1afe33a406580db093212cc85c848b090e192432282030556178c2fc8b630b3a17ec2f78667057214445a68cfd0c5a07dc62f8f8f0fee1ec43e98d6d13b23a644e94c5f93be271466d89d68c5b361c6a88d751af2317c6c08d850c5a01a407384370aaa3c6267eccfd1f1e1fdc3d887d31ada2c5c74c8b1099fb2c0c58d8cdb16292d362888203169a0e2c8ce8195003e043c08a8cfc96db31fc3fb4b638bc6080c6ff8e010b3a17ec2f786670cbe0ae428882931a9a0e2c1c78b63233a065400f810f022a020c1ab8b6d150610ec7104e07898a100a700ca971526360c54e4dff95622afc5638d83898a100c33a8d829b8b04a46e24df989c6141421b856e96c739bc6ba856b1cd122ce4598b629be32afc26284031df6138a6cac31d233a33bc08a8d949a9b35345548abb19b62b126a6c6750d263cc43fb86270f622adc74c8abc9a7b26e469e89b4969b2d346a64d3d8c4e3cc25a6cd3d2112152c5a64def8a9642226e2c1f722be43a41d84db39d4630326d6c0f31e3133a6671848507b20f9c67482ab0b3936961d88f950d2528a62618a289b373bdc7904d999df21eea6cac3571b1b0d840bb4d839dee1a4a6bfc3031afa0c0c6744d7d896619226a7c4c31a9d205640a86969ae317e42cc4d6d8af6189c30946039d461f6440486030d65358e109859c9abb3e0449b887a9ab704a43f94a298252353a34ccb1313aa2cb45148b550d323e547814d578cde20243d18f229a9f19e48724d4d939a2c2c5a48b3b1e0619e4848876c9a8f380474e4d458f4a1d5c8af4d3d93c2220c5aa4d39a16a3a7269bc4091a6b08cc2ce4d338bf6)))) (q (q (q (ReplayFast.packedGroup 6 0x2842358df90a5e1aa433a8b3f105a3d9a6fcc603014211ac0158df914de29b42a58d5110321ec474c8a6a9c6718947be4e2b9dbe3e3a708c31506f937c6177901a9b0702843018aad1daa11ac2a5802b025e28ec242862109663e5455787d19ece3cf46a8462d9dee1a4a301ce110c061f44050846b0c5a04bc24284b31e1619144ed89e10bc6360a6b1c5851ac530f62358e208cab1d5c32a462d8a6a028423586030fa238ac6f880a7070218b416082251c662d6433a8c3c9be314d46f84e2b93b638844f046038c0638460508d9b8056383a301c7d10cde0284235802b025e12142598b3b22b2191429685451b36180c4c64d9b9c4219bc30189869aa3189c33e86b280573abc0154cdb861a1fac85e46558caa0c8261ec5351c551f460508ed508d61f4461e812f090a12cc7ca8f990c8a17ec29c8d510252360466d8b589aa32afc5638ac3154e366c7034c3d832e00aa3e8cc3d025214e40cb866f01423b54235802b1fae04bc24284b31f2a3e646a88621100e1f447b38cdb16ad354666d8a7a99830c541bd8d51032930f60508c3d0a72065c0158e110cde3b5423588070fa204bc24284b31f323302708c621148a383e09785f9090a361e259864499833e547b38ac4987b028429c8197005630f433787e90ff204bc24284b31c1e191261ec46b0c4204bc24284b3187a191470887b2987b381c51f4b3b825e0f9c2424b118a0230da452d14f09cd21462a786b28f8f032c184864a8c9f105c2f2864f0d2d1d063e387f48c9f1ff43e585ae8c1b0c3434287d8837b19dc54540a18a7a365423d8c3d037a18340508983139a264c31087410c9e273a3a0c85108ee11ec04a8d870bf2402c29e8f990c9a32f47bb8641092e15fc34484090072084483f85dc8c9f214404a846b0cea1a5c3fb874f0fa63d9c4e5857f0bde3a042cb822508123f1c1908039134219641088cc08c1b06f429e9159012a30f46ca8b1108f611ac59d85f90c9e2a4c5858a5711fe14dc338862120161aac3f782250eae1f5c7cc862506421964306464f8c9e11ec04a874103ee17e448b900b044a193417783b10ed61d3c7e3903715cd1d06235864f114a025423d85f9122e402c11285370c4219c435587ef0eae1d043eb832105de19647e48646914b025423d81f70bf2229480582250c9a0bbc1d8876b0e9e3f1c81b8a4a8c9f11ac51d8ab10c4214dc0fb85f91f32193431282ef07621dac3e987dd0c9e183259dc53d22b206f461e8b3b161a2c2c7c68a56967706f461e8f910ce23ebc59d8b490c4214dc0fb86ab0ee63e745124b3b987a3ebc33a8f790a6e07dc34b87ff0f8215c42a78b3a9ef3025461e853d1b2a2c44338847b0c423f8c48b900b044a19c432682ef0e8214dc35547418ee61d043ab83b11ef20aa2805c59f0b32102486a4fe38cea178c34987f71f6b14dc3ee4faf94e619d429b81f70d2e1ffc3e085710a9e29aa7c8c1bd187a28ec5588ab31f1b188433a91769f13178c3264f79833e0c9a6fcc6711fc533a63fb87d31ecd32f67d7864c8c0718843f78fb70bc617bc8b289de837b30f405080950a7a3654588860322b219bc0de89b712fe26b429a862110122ff44d841bd837a180c65e853519d1361e2fc8ef51f32355e7da864c99d314f461e80a1012a3654588846b206e19bc6748d871bf227546ab89a89bf319bc31086ab10121fbc3ab87d71ece2ff44d189d31f1a3f1a5fec7c10f5a1e8c33f8bfc9b0f26144be8d578cfe153c60688191036207c3cf87ab0f822ff2674c981133e270c4de86210d020e3c2a786ce997b06f461e80a1012a14f46ca8b110c0614d465e4cc18d1a3e243064cbd997a19bc23589e1131a188440487ef0f461f5c7b389df0afe17bc2cb83eb1db2275a65ec6750d2e1ffc3e087f50f4e1fdc3cf8ce9197a18844e18bfd13a932f633a86970ffe1f043fa87a70fee1e7c4c0898517fb130c2a78df8837b180c61e80a112f62664310866f08d614d40de88090fde1e8c3eb8f67132e32f41f584e30cae402a050c383014106f661e866f037a0e0c4bd89991fc6266a0decc3d0142266c3378cc0814314f423b818d17fa149c33286691dae0ddc2ce82e509120a440de80a100524602660c67512f633044cc4b118a7a0ffc2fd90350b2e167c1c1818d0cce3b5a52ec3150d1a0d4a51bc5e322ca3e3c310880113f61dcc7ce46038a7a45647c88a370252355c29c846b0c06297429e915908d604a429c90371b0e0c345888b131a8b35143f94b118cde188435588090fde1d5c3d187d7064a1fcc7b382251d022c426c3c66f15a22b34310910694bb19bc58e86210d5620243f787570f461f5c2728f670cb62c6c7c683248c0704a461e853d0a72456452e8a5f0cde296481b84c30cfe153c3f98a470f3a1e8c18686029aaf28dc7c88129187a14f40fb87511b0e3de429e812903ee1d446ab8bf1206e2bb27bcc1f71aae2fc45aa4d8783ee04a46c381f702522fc481b8a4c9b0f2fc453c4d578a7219bc31086ab10121c743d181a31ef2139251bcc3d0a7a3e4429c91590cde11ac6ab8a3715362a7431088090fde1e8c3eb8f67153232f41f590129aaf30f47c8903b03ee355c56390371b0e357455c4d578a72065c337853d08ee11ac31087ef22461f5c2a78abb0bf2355c7cc503b948a07dc81b8a35071e28f46aec54f1ab9) (ReplayFast.packedGroup 6 0xbb43204e1d896a10b270dc5012275300607c917e88f711ec2474bd797ae386c21d8e1c887310e460051918d1a463e8ba866a97a32f445d88cf91b15462e115918985e60a8a8c0c1190cd545fe8ca8648a2f710f42248bdea2ef160430e8fb10b3145d618b9174a2df053c0bc41b38cda06ca5e8d16f17a145d618c8038a2e30bac12b4ea78cea3a9a04cc6750131417e034905e97cb37546d3826117c945568aa81809e5f3cbc54d516f84d6097c5de516797ce459670a82651bb1456e26585571e29455e2f289f0a2ab0d840a88178a29f029c8b44bd19b8633e45e8478180d61e028a6c54b163144f608881130cd544d628786a09a0f341c6e1826917a13c067808e26a16b1a3c3355045882e38f2683c26704e22ef21cec39d20893416262853121692e0e6838b83087e3412899c67d16a5444633f9110a2630b7c1d251278d1a176288cc38f075542d685a88069f0719fc7c186b2a22f19fc2ab84cb224e1aca88ac3fd091d44463d38ea30996155c28386b7027a45ba887c5571b35441e1fb84fa9f073e0c2834d9b8fee1fd43d88ea31b361462882c0f11e31205633a8814a1df060c84c50d99f02436440d50e5a2ea1fd23f0c30d0d021f8286ecf81169d436e07984be99b719ec66d50d58d1217d435149258996249428c50d18cfe132c2ab91270d6d3f4604a8fd08bff17fc7c84ff18d123fc24afc95f0ae129d62a58a74a19f3034780cf011f8d3de62a58f789f9708fc2d84925924a141a7ddc4b31f7612127d5c0731f9506362a1818d1f55432e1f18432a18f0bac8c950bd8b2e018411a4ea79d4e1a5a84cc67921313a561798e94a15f206485750b59df21462857c67f0a9e43427c8c50f1f2142ae1fa8596a1430dec8578376a12f19f4595509182e642aa845c2110bb941e60658564a0ef1f7440c86b28d9b19e43668ed8a0e70fac8665067861a3bfa831c2131f513b7e76f8696a09b15fc888504b898a455281ed03d0bca179c50a504987f2167281ecb230bd6288281dc67b0cee2b9281ac2f3075540ce0278176a03711dc2475013812200947dc4ff79f5e0dd26ccc52f0ade366428d4fe38962159255ac54f0a962ad27e4c66d22c93ee61bb837901263eba7dbc09101260de27d7c31b063a00e277fc6711dfd3ea616d82909f2b14347c8c35f0d4d3dae0338f6a8c1f15ec313860f22653e362a181350a1613f267fc4c10cb633fa7bcc54f161d3d9e8e286b49cf70e6c7fb4e7784560c82735c5dd0bb2389625b842a9b6704848b14d958a9e20a267fce2509f531fe10b8234981708ac7e34be18fba2db63b583b0948742541cd8be0946f0a6c19349258f561eca427c057015120ae7358e790876302a34ccb6d1f1d06466d987f4805700ac0c88b61109d06460c88e77005515a633890dc87cf14dc67f419187ce00ac26a853b1056149c23b847b1b2a02545b084d50a7639844928405032237e427d84f5092e048402b80a90072032407c831b0b0a05b40ab86410c96167433582251f521a3c1a6838b0ad21a647c08c7f103115a65638a9b1332290c33681f70a6e28da1f3c56900563d9c2a083e7090a0f9473d43e7a2b242e41f34f67805639dc2b44f3d8bc6355a790c38f1f01355e6ab86449e271a2c2868f129cef14ec26a84051ced3bde2a58d509c1f2bcc1c78b189b4b015c07c80a899d314bc29b89dc99830c54660810f06f533861bd837705ca0a42624c52f0a6e26522b4c02b0ad22d862a0915894b704d427d46958cda1a522b4c56914b52cee0fb8da494b700ac427c54121722cea416c66706e91f4676e86968ad300ac29d91590ad1180e090915e8ad3180c01584d50a76149c0c18d9510560254235847b08ee101427d8df9024215a446e8a9d13362b140c88a45109e188467f8fb70e3115a601584d50a76149c730847708f6180c6ca80950ad2399c0c845698ad219c42028df9105611ac41687d1131a3ee44ef482d880a19c46fc8a5f1f722c6a3e8c53b080a135427d86710242149c0c18cff03ee1c743e286ab0ae218842a78a788ad3135429d882b0a4e11dc23d8d95012a15a40c8853710c915a641585690a6e26e22b4c4d50a76101427d8121105611ac6fc853713be26343548b610fa21dac2b490328c0700ac26a853b0a4e3654415809508d6180c23d847714b620b429d840509aa13ec09086a9105614dc8778b619bf21d3c3e983271ece26241158974905b13540c885371059296e26a84051bf220ac73086a908d614dc4c8899719d23c82301c603167d06460c8838119c23122301c02b080a37e426a853b09f6048441585271cc2060c3108b610c0625fc52a8a5b1e421fdc38a81a7012e125a5b0c6210056135429d882b0a4e39842028df909f604840c1860316c226244c0857b0cee189c32789849bf315fc2f78596968b3afc2ed4b3f8cda459a3e3c0dd0f8d213e29b899a905b0064730884e8c0739b401540a183ee45f2015c0a10c0620b40158b3f1c1e2d2259fc0a1005604bc24284b301ba20b43018a71167e2d145588df922b235f4322848705de178c6b18a23212a08ac13a823f15cd37e6050802b1675366e78e818321b520b60508d9b1059360e18a868b0cd5358e6b18290905b02843018d8308d62cfc4168b43168e152c01587d10c4229ca59fced50afe17bc7ca859709660fe4242482d8c06)) (q (ReplayFast.packedGroup 6 0x245c06985650ce61a5c3ff87c111c63c3c00c856d0cc619840c888e7108e23f4475853509860e0c86f8d9b11e10646471867303221a5a2bac8010ee61ffc3e081f90aea23fe07983b0899f0414267850691fb01bc036850b0a863ad44238179061a36ca471c9170ada19cc330806f00da22ec47188fd061a247447f850b0a863ad478f9162923b1a4434b87f70f3e01bc03687f30fa2048448e49178ada245c33986970ffe1f04348866100de01b446488ef061a458c0908de5125621ec48ec1ef1b19245e33986970ffe1f0400c856d0cbe198406b80d30d1a250c4818565123202643138f0f244218944a388550a16437c4958617187a24fa2a6c54d1205230623586168adb245c06b80d30aca48a4460856d0d220e9c339806d00c6009c00d891d1cc2144483e868f0b421a5c3fa87ff1d461f0440a8099245a1164498882f0e4624aa498c3a70ce6198c38089310a5e132c1bf8d9aa0fb48dc9154e6180de01b4013801b216639841ac92149cc323ac91988ee923b035c06985650cc248ec73080d701a61594348867300e201bc03680190d2e026440a891d0fee1fd43ff82d9071614bc26590990f621e9c3e0922b20fa3a6428385050ade1a3c47385a1065e1b1c5e3523ba442142c00c8918a44301cc0388df71cfa347c4a1868d11de42ce91c88148a87150c8594917a442245a91cc07100de37dc1978d14a46f0e2c40a4917a45223042b68917246b0e6c91549178d2201cc038868f246e245c91a8098a46f1a44347807300e248cc00c8099123248d63128f22a4671a4434785a1074e19cc34b8701898614d43fb87f50ffe1e7c75187a70f822ff43f98ed91e3a475c282856f0ae204a41e581c9095603c40fd8701083d48ae038806f1a25468629e8526983301cc0368c030b5a30626f9c12922bd208e86f88228217042c08284e49bcb0064730891891a304a4090892b0a1613da460c56d1192035c06985650a9e230403880731bd601bc68688151c7a0cbc1ac88b6918323242a780d701a615942b6869100e201bc03688d11bee2f1c67b88c11bf620a4255807100de33dc0368bc711923444908845906b237cc6f2868f01da168483548c1919213fc34885e308822304464854f0a16468446248d18ce6347c468868d116e439426184ff24562312918c625013148ae0378d150a16344268fc5ad1a3d439640a832f21ca3912662c06f065e34022b6ccc511ba15b4464521d80de01b4090812902ee07fc4325091825204ac7bdc0e903f63dec03d4f37996e2f1a662d21d2456252449c84c30a6a20cc1d3867301ae034c038806d00c6009c00d8565243233144aa89270a2210d48d0845921221adc35982d90e461ef43df879f0f621eac3f9904b0806141c282812b039a128c9178bc71be603b479b50918a6a01bc0368819103e1e7c3d887c10fe6412c2b881210252060c0f7886502ee0e1c2a29090924f130c29a807300e201bc0368df71a2a39f49178819103e1e7c5fe84e3124e0fac2314cc5a43a48ac90c80d701a6159449c89490cc201cc038806f198a37dc68a8e7d246248be33986b70d660cbc2d688f90d1a2572662d21d2456486406b80d30aca252449c84c310660e9c339866100da018c013801b0a22468422c92310d6e1acc391922f0f791c8e16c85350ade15c425080f1039203043e187230da207ec0cb812902762dec65b8cc4a4632064917c79f0fe604a486f8864a34314d4039806d245a20643cf91a109c548b6339807300e201bc35b86b3071618942ed8d130d1d48ae1149229a44a489e29e9158a44b153c2a5893ea447006490f521da43a08a42a7854b127e488629d9158a43f153c48c521d8032249c3308e60a437100486652198a9e252290bc54f11dd1f4629a87d09157254485688aaa42b05fc0be81ff0275484e29c84e6a42301cc0388dcf0a02375a907cbbd0b5a2f7a906c3030c99482e1818646a4131e7c76c50a78702429a665cccb0b39481e856828b105946861f58464843f0b9c10f91a0a22b174c8b84c9f859a327a252c547094941a62a0911488230e042084f078a763c1a66fc06719bd1b1603386c4998f019c6634cb7888a010c03d47ed996e10fc76487ed002a00148344a37946e0a8614f82a116d928de3ee87e90ed63bb451b83b0a40b15bc49b86b6a4070b848974f0f83ee14dc2b84c7b8a963c3a21ccc7b17ee10e46095201867219aa8ffc14f06a547f631e864aa08f1984331811ea0270e0c0488093019a033c82390129603160c1fd859695ff2bfc3138b00a3f71c2436951338cea44ca8fcc5d10cd547de34685dca31f1a3426c918ea3eb16141188598a3e7044c0df4a198b4e28628f8c03903163ee279dc54f1e7547be0ee90a0a3db0cfc33551b58c7246d432451eb87f6135c27d51e9880a37e28f3c6350c311f1e25987c6a3cb101424b51e38122024c1bd51e1a32a192a1ecc09507b1477e2b18c1523b707ac1bb51d98b2a125a8eac5350aed472606180cf061147162b28528a35f03748d751b585b60b8430c51778b0216648bb91b380c2165a7a4c0d91e9146be0658308a17b199c10a90bca10b00cc84243d987b200e22e7c3030585129625285ce94b7150c26a8a5aa35b152c2a78b4ea34b46941b051ab85e628ba698c6711a6144ce33f9132a34f0d3c8d2c16306ad464e1748256a277) (ReplayFast.packedGroup 6 0xc3426185351106248c09582388477130c33f807300e201bc03685071f062e2c67b8d0d0f5212ac2d680e90f3e41ac76c423982863dec6018bc7028619fc197823b04723e04902881901e212743f583d51e9507f65d48ca31aa635ec675803f024e07f22b6c16501ae034c2b2806f00da05dc0f784f71cc6486446e85270a8722ac49c45278cfe20cc038806f00c614d426185710f7a1efc3dd879f0f563a8c76c87f30a0e14147c0804b243a133c1c5891103fa0d3444544f782ca08a4107c50f244505960b280d701a61594039807100de149c336867521821fd475184f70a9e3e0473e8df71a2a337491c82d509fe347c08281d3028a083c81644f78a4e059406b80d30aca23242a1922509ee24ac29a8019123243043fb879f00e601b46c088d108c60fac27184c1106d150e00c807300e201bc73e8df71a2a337404c88151a3e12ac211810503a61e0c76481468a4f059406b80d30aca0644293894900323bc448c452780e601c4037806d00c6153c33f822921ae39f46fb8d1519ba2d74419803f09fe04140bc81ef03fa24e427b89550a5e15c43de87bb0f623a8c1078e991f423e041e9902b1f4507f627f867f0a9e14d42b887bd0f761e7c751820f1db23e041e5902b1d0d059609080d701a61594038806f004e006c01485430276065c0fe854f21ae08a46fb8d151c9a059400c8d8501d2149c91c82d50fce416c7148dbd046a0a4c15b87fb190d149e2a78815124624e20fec0270036150c09d812101ae034c2b28191119224ac2d5856d0aaa154c0fe92190d4a0354069807300e201b4293835d02ca006447783a50a9a221c6b78e591bba2fb411d80e90f01149e29f80d501a601c4037806d02fe06ac293866906a60e942a68e2c8adb14d42b645ab8a6a48942b6c2291b0225222a1c1910a864894114856d119225242d588ef0c0e19ca34dccc51bad19ce0908f1d1bd22062303c5ab11de19d409080d300e601c4013838b0a9a0dfc09a8195110e457c1bb874d0eae199c751880123ae1a4c31285e71f5916ae038806f0b560e2c8db45ab80322464039806d2112178c233456d8a8648941148e6301ae034c2b2856d0b56255406b80d30aca3934265867f0452048409a867311f20c348af874d1d463be43ec86b31d3215e4303862508d6185c4b146738452035c069856502ca0d646528d848b5715b486b867f0242034c039807100de009c73e8df71a2a13fc87285ab032e065469f8f510e063cfc40a8ee504c220c22d5c67f00e237dc0378d1500e639f427f90e501a6009c09a81951a7e07340848f510dfa1c240c2456d8cfe08a403888dd119a132c6fb90e5116e33440698027032e06547aa869a8a87035c069856500e601c403784d50b5608a42b6867f0ce6237473e8df71a2a13fc87288b70a86210c91a869b9d6a3ba445d467389aa064433982291e52399a339c67f09aa14ec2938183024201cc038806f1cfa37dc68a84ff21ca1a6c3399163102a0c4416a81d31d0e401c1cc469b80e213540378543108e0c5491b83568adb08a426a8191129220dc33a84d5119214ec2938183024201c40379159120607dc1f387510ada1c4c477830b1d46390c1ab4673a13e0f9a2d5c4d500323ca490f456d864620dc3aa871b07cd064641f856d0322208c34d8229106619cc031885b0b56218449c85110a6a130c21a85050f5a1eac40f87bf0d6e1acc2b8856f07220e4c25081f91e3122ae2858e668b5715b40c8869b107e216c1148e670a1620fc34d8229032215b441180d701a615942d5888b0d1a257420d832900e201bc67b885b11ba20cc036893911560e2c1c88393069a05cc0b68d53196207e409386c4915735744918ddf03de0484742488b81aa034c03888f9074a3a4a2d5c0d7107e034c2b2869b045206442b6882311ba20cc731867301aa01bc0368861127214d42d588f9074a0e3c8e390cf17de340c6ae920504ca0b24432c49d101d16ae2618535106619cc03183290d1a257420c85ad0b561acc7c18819103e1e7c3f587c10fe6042c1878571025645aa430c56d03221a6c114883f1cce142c42dc0d701a6159411488230cc201cc038806f124e39f46fb8d15127248bc40f87c11e1e150c432483f83221a6c11489488d3715b40c8882301aa034c03980710a9e25243458689074a485c4a1838f0032487c2878e2d1cb2377434d85a71cbd208e488883f045106462b68823032220fe2a789029047208c91281909047064441181f70a8e153c42d48238322151c4118537107e216e3308836907f153c0c84837a1be2152411c6730d2e20043b983b10ffe1f042bb80f300c60eb416581d7093e19842a387f70e2a208c00c8f189047427441141918ada19cc32f80d701a61a5c3fb87f50f623a8c48b81910d1a159441b890b1aa2026448686250c2e11ac74c847f120d20de339869711c615d43ff87c11e1e1a3419487f51d46197c06a80c5003600a440a809907260e4431288eb111622ac42d88371aa2218485688f1107d22ae33090de91170354062801b005225344458d5112a222ac85688f185e608ac18482351b3d23ae34b87ff0f821fd43d387f70f6214bc26590991d3215bc283808909363daa471c6730d2e1ffc3e08f0f0cc61984421881507160e0c86f837721de23320c8c6730d2e1fd475188e30322303445b419181ae))) (q (q (ReplayFast.packedGroup 6 0x2e8417782370126024462c8b5d1132245413987310ede0eac1c58e1097433a045d08d1c9767178c7c48bb301a2033c066802501862f6c4ae883f17492f6e8e4802f12aa3e4c5d24bb9846a199c2cc4bb3926a034479e469b811e024c47d896111322384342823f061a25741c0838b05820cc4112869a97531d3c7e348619a1621825d0c08f01262e825d2c0cf019a024c0488b9b0eb92e861c082be9737198c5d04b8b86be1a8a5bfc095012618725aec68912c7178c7f24955812602444aa495d81260244801495586fe0de2401c8031fde31e24a8c6ad07fe17ec24b859f1eee19324a6c8af092525262a084051995251e29b89ae928714d44e7493f870224e41438ff6927300e40c98fb8926b024c04a903e9263102c69a492b8b0a08c487649278622048c19147478a463ada17ec74705f90836103820d0641248624e84be923b19ec6478fc692330a2c84a40a381460b0a48bc0ed196d24460158524921b23bc322490b8d0a3f2a483c72317b2191a481c5391dfd23f61f28521090923e689e803891eb0a1c76848f18a82101427a48ef8972480a475c1e523b5239e4738bdb1771239e473826504c23682473cd9304d63722471c1cd038a074467548dd81d603bc0798ba491a323446da84a11b5d234624e84ab1b750bde40e826b05ed233629d86ae9193152c8eb48bb9db2130c77748558b0e479a423c8bb108e2152462c63520d922ee0cf8854916f12ac5ff48ab81c601f244bc1c901e21bc2445c8871b52385412f8dd8910f221c13682631b85221e6cb82671b1513f62a084fc9107470c8be486190c230ba42dc85b1845219661a8c9503363282430cc9d0336324242dcc8b0336325a42acc5703323112423c19d1a35210e0298c7e907f45b406f481d8082207241bc271010120ce020807a9063096c12b833d1e4920be0848146904f19e42f586931e3639da411c1c71ef50bde3a382f6903b09ac03c47fb807a01ea3bdc08b0112310a372c77b0dc91f9e10c82e304a91f6625783df08651ea6846841f0f03004400b88128eaf12b4250856e8ea311fc840472385d6096a380c54921f91bd63388cda8d4b126c25f469b9e8a3f1a339c2510469181e29b91228b57454435b45758a82125a2b6c7cb103915361c28fbe87b301841ec454380ea341c8b2453f80de3ee408a80388a4f16b42d28e3e89ef0b245cd43d587a6168c3c843b380ca3f3a11dcf2504b108e62e39058830f00fc083819901d2061c8fd807a841f2ecc21990cb006e0cf412c41fd87be3b5488f81918b0e10ca0b2c4a307a61072095c1150de9042e1d986ae81af075481040638b02186200dc0eb00f9006606b80d30aca0594085801b003239143fa8ea31f02153c04c82d91a22209c3ff87c10f4e1fdc3cf867900e201b4031850b118a14d426187f31db21f442b785070a0a133c0e380f1093a3dcc36286d521ca3cda00cc19102ca042c00d812b041e39143fa8ea300321a44038854f1f0202641c5862503fa0e9c1ea8360841f083c0b2810b003604ac06b80d30aca05b40b9854f24620064038806f00da153c04c823b19ee354c5e38239196108ee039806f0b5a30646bd8d0d199a08e607487f1007e2e52107c19102ca042c00d8e450fea3a8c00c86790cda035c069856500e601bc186854f1f023c8404c862503fa083c19785ad1a19083e039807100de37ac67b85a909fe1f620fec54f0cf201cc038870103fa24842bf85e083fb01cc038850b1e4624d2095ce450fea3a8c06b80d30aca04ac06b80d30aca39143fa8ea3003201cc038806f0a9e3e0404c8e3d1bae0e2c3128d1f069a23d479188e6825701c42a7869b1f01006e08581650322232400d8121025601c486087f70e9e39ec8af88ee8283161c856401b8322059408588c9003604ae48190c110021dcc00c8919105e035c069856500e601c4037806d00c6142c49585351e8e3604093812b028207f42aa8553041e0eb475383ab03f20b347b18f731ee21b5403d8b7f18de2e12107c07100de0e2c8db854c83fb43043fa8ea300e201bc606881511de0e2c1ab8669106d050629a90c10ffe1f044178063244a21ec04c88150aea15bc0e482d9209d006e0b2810b1192006448c882f01ae034c2b2806d00c6009c00d83a703fa142c0a0892b127e430404c88150fee1ffc3cf87c101ca0fac39141fd8032246406b80d30aca48940a0c6750a1624ac29a81fd0282130433286970fee1e7c87d41fd8cea178c34987f70f3e050426084e511a2215429f81ff070e46fa0a0cd8111a220da085c10b09ee2522085c16501ae034c2b2819100e201bc085816d028208a473188dd03fa23e418a835283fb05b409085430a6a149c491823b065e48420a0c165041e4862085c16501ae034c2b281910ada006408582290a1e487a085c01902e60354069807300e201bc03680631cc6486441988dd1cce19fc28589390a6a07f411d8141038e24440fc823902160ca41c790cf238e0e94902825f0592396c4328bee82172444733850b1272130c29a867f106623e444b85ab1f02481440c881b10421e7c3d5877307560bc40858505093a1b122d5c07107160f5618a91a484732444038806d11162f1c6588329007e01ec0939148828314d411d8833003201cc038806d00c60e9c1ac88f9112e050c0a0832f178e424465841418282) (ReplayFast.packedGroup 6 0x9ac020807d0da23d3c6488c230592081c5d9824718760ca425c84b3186e30c489c81d503a216f460d4c9198ae309c079826b008201f436c87490da23d3464885a1192a30ec25c84b3186e30c40b285011836325e0ae8c34992b309c13580f3059a452c17c8295184932467e98c3109661e2c61d4c8f81f644945af8c5704d601046394c8d876a30a2645c155183531fe2b58c3698fb10ac065808296233aec5884c7381da01f262bc43f18ab05bc5af4c47852a40223efcbed1846084407987df1ee21ee4255806b0f1616848a59143184a0ba48a28c2b03a6306c12c87cd867630a23c5c43f09561f947e984230f9a30c42a8878b186d303621a843d18190a06169828098870b6c6218308988b1ac46154c43851600ac620c4b111f930f63f38c19866a30a2606cebf185d2ffe7a88c1c97f7022c87c416f82de30a25f7cc3317db2ecc5f0cbbb16bd2f6e0ba8c34977730d45dcc17518512ece07982d704ca2ec621f88b6975f148c76a4bad894230ca5d2c5a504ce2e5c5d0c08b011230945ccc37118392e5e164806910261bbc3a1820504161ee41498c250c660d8c1b8860106da33825c5c003001e41823ccc08d09361b9a1aac1df096a15920e7c08116bd04ae7ef8c1a817702ec61581cf03a6307460d8f0b025502ee25880ad017644ec3008615097e30941aa87968f1712743c582cd093a18cc300879903860f2475e853d0a4630740e781c5039a30ac60f8c1b05d2042c1a283a496bb256461447cd80220b34079849d00d63c623a5d14b18490bee16680f3093a01ac21e874b0f9a327c138826704da2d7c6148c23184205bc7a98c1f1856072417d910d00223c6217dc74b0f9a327c1368c2104e22d7c614816f183e099c6118f531856072407982cd05f60a4c24e806b0f0a3dc43dc8f7318fa022c300871f18491f363e6827104ce09b45af8c29184630840b78f53183e0ea46154799883e3dc43cc47cd887a12743e687998f32436a3e6c5a3087a1f342f6478b8f161e5486d474b887a12743a5879b21b5259661481631869258e24e8c3292b3056c60f81c50b7b442460e415f82be30a22dbc5bd0b6d25562278726927b40d48748e76925324a47238bf6925310dc21d8c08908f211c64648658702219248acb0d137204a454e49038a8a123a47dc0ed1fba1a92473c4b7222a174c01b843291c30414362469b81161a6a458cfcd0fc9226625f87970f1a11ba443c05f0275220e24d8fc490ff3f1403d4877896e10ca0a6c14d023d21ce7cd84be90df452c8a382c0895b12b4407486b802a1072434c8691b5237641308be690d321a41348263176121a66c5826f1779219676881e306e9218668391668a8705d42a1485d9a8209a45cb483f84de098c5cc483b898a431428b460b8a6a14dc4b7454391ce20ec2a1860b11ce20ec2a18bae9077239c136826f04c62eea305c26717590de62658504845319fc84b408f8c8a18dc65e864d011e24d411481e501be03e460a83788ac7217407242298aba14f4322855d08fe18dc65e864d04521aba277c43f086e2fea1bccd2b0ac50c8e07e805580aa020a114c52b0aca198433280c70d4618741af84ee811f488c11440258bc600bc00e80c3019e00943488935011e182c1bc829306120c8c448825710c208d41b0888686470de4149801d005e0c8a1bcc60b06f2033c066885b074a25721bcc01d005e08d41bc460b98b2178c00e802f177209ca047c0250bce1794047887e8b5704a448143bd877a21921bcc02510d6179c74088b0864708d4740419191063032012d1730049023e04a808f07fe1242012c02506460344018819116fd0c8e19183790a7a03440668095012247121bcc96501a203344ac8563127a13142a5883b107e21bc434893d0cde0254016801d0126024448a837906f6238409d88fb07160c2c09486810b56182c66a486f90d2023c016801d012602446978c73033a04ec65a483f812a023c8b4483b812a023c3568492864700940688031064610ca34dc2d10d890c8e01280d1012a023c77a907f092109ce1bf91e2836f198c33385d6804b06dc13980250d16258a012c69b019e03342f18899125221dc4398955107600941d2838f011e024c048837d188e198c0b986a0804b04844398877004a033406880c3019e20fc2f1886f061a0c8c3a68ea30eb2389c76d86250b4a176c4484955806200748094929804a033406880c3019e20fc34d801d005e0e944ae8309046a150a44cc0cd019e1a6c04980910bc60e94351866306f91a6e06680cf0bc60d6c049809112aa1d743318b8a8a8709a4138826f1b1109ce0db889904de09c413480cf01860074049802f012209cc2a18e1110b60c2411a8d89066a365a2a1c1b7113209a4137827301a2033c06680250186178c41f83610a860c2434d8ba512b909ce47080911eaa255447d838b061a1a047ac423783ee2f820dbc0cf005e178c5d9823704e6095c81b8961113217a44948b5d036e222c047801d012600bc11a82bf071225425aecbb3046e40dc4b088990bd234cc4944915862a478a430c0d101260244708913b0c8d216e049809110b509ce5d980cf0186024c04882730612216e18a8ed0836f023c048816f02d206dc43488610b4e310442d8199033a3152139cbb301223d5211bc01d005e3a0411a8e81044a2ecc2f1857f23ee)) (q (ReplayFast.packedGroup 6 0x9543f3825b04223094610808b05a60874256845116bd087619487e7184a0b4c04580d904aa0844610825b18522f6c5af80af101e30e425585c7185d083e0578c3916be03a461581c301b20194107832917d61f9c12d8c21184a171c2e08c2f187612ac66d86d5106610fc619420f815e30e45af80e91856036c0f68c2104d6309c61486431876087461785c7041d08760e182d9095608742808c3703ca307488d82f781121b1210eccc71a42022c0088c25084a16848a541ed815e30e45af80e901b2465c8a18c2f0b42170461d84ab20d6165461640af96be03a406c80af18760bdc47e826f18422fac8a3821d06521684617844103da30dc0f28c1d1ea21c1476487870dae01ec00487e5186523f617b80af18762d7c0748c2b0386036c06c80651b260ca47998c2100821c8c12a87e700f216842e885d3040a309436886d51e4a30bc1688cdb0e66326c2548c31186e23f430082829b272d7c07481c301b6364c61080411eda01e460e86d10da6079437d8777186e05240a28501002a30bc61a907f185a01346194d93815e30ec5af80e9043a30bc22081ed010230dc36881e50df62ffa17bc0af18762d7c0748c2b0386036461382cb075209c417b832920323da217bcb5f04e230ac1d482cb01d22fac610804105ee0a4c14a8c2504323aa474d8291185e168430a8c9b186102be5af80e9185602bc60e81e51b131ac461b4d2f901e1b063f3808b1849087606c85d3228507b6074850109521fb461940af815e070c5af808903da30bc2d184ab08821b04697826f042230820f6c1ef027a060c0f68089015e036c3128b5f1b2600dc10e821104323084219826f0baa203c79284a71b1230c26c9c0af16be2eb4697c1090112070c06c86ea815f03645af80af05a60b641668c251856309c10c81e703c6306c60e8a19184201041378f6d19af0ca412a4a1987463cca3ccc8130f86001c66b475d85ae09a425a84af186e30cc618844901da15543cc469b80660d1434d459b81da0eca256c1dd03d6307c2568c3688a308442c4802101061d7461785c708a2166a3aec021010610d410c8c2518760b4c045825104220ba401985a109561d742118a190d36306a50cc16f183e071c66380f118651d76019869b183634bc28081eb186d04fe10c8c25011608446108c1b14320ba42808c3703d608142d08d2f0eba30c409f8c328ebb094410c821b05d207ac76785230eb9362630c88fc9a5f308460d8c350a0230dc102802f0052037c2588c33186204fc588cbb916bd04fe1e9806b00823f4c363877f027e1af208bc219184a0844610802f005234bc2e98117162230ba697c219184a08446108037005e00a443b8c2f0a0230dc25c8ebb1a5e40140804a19843230941088c21006e00bc01482d31876286475d8c370a0230bc61ec5d310ed28661698c3b058e309c08b8d2e8d37079c0aa4467987a3092125c32900ea01ac24e80ed0d361b4436a8f4d1e9e364c2338c1b0496308c19a914b18563624612424b888209a42d3824a88cf01d434d86d11e9a364c22085e3081a0cec0b18c2308ce09a450c469b887e03b441b80811066309c1348c2118460844799833b0d36306a6c9c49d16be03b42d0843f0fca002443f4d8d828a30d40e38173183d1a6e07682dd087a0094038849d06520cd419e833304ae30ac2d081d320d630b434d8c2110661b447a686fb0fca00540a2469b83a63314030823502060aac34d8c249b13074c66d4d818eee0fc26bdc2dd228e096c6658c209adf01c41a1866b07ba046426c84de9abb0b246a9c643184d34fe21a8447085a0f5c6164cf799ee309a642c5a10ecf30cc1718c2501160b7461382eb1876019c16280dd01b203cc25086f10dd21d9c38486330c121ac46188c370ace144c2918c1d223606223e7c1d300ce0cbc3e78f730e8a1cac009824e8f9f00340078dfc8bdb0ba45f68c2282bf306c1a28c2a822f022c2e98c2f00d6170461c80e10196031c06480c3022e2d7c07d8ceb1866307c613849d058e0a54136815f0e85045e2e98c2f0b8230e40708041088209bc03e86d10db2045c3a48c27058e0a5417c41179866045c24e84a1185e174c61d411781fe307c61980e10196031c02085a1011617b46178c850f9e0b441698c2b1876172c2e881171aa6306a08bc34502aa045c8c047cf80ca203c3e18c1b038a072460e8c2b068a44222f6cc330082171c61c844918e6168436886d91e9e1f3c69f8c230b8e30e413784490bd934fe10482cf04c20922697cc331a6a038407e8b5f186603fc60f8d2f184603246ae8c2f1a7e095a6aec0ff183e03f45af8c3301c2032c06387ed1aa714046a0c565186d34fe01b80cb086534d624d849d18621f646174d2f8116071c167826120b6203c6678329093e12846148c2b186e30ec68fc3b5180d3476163829504fd346e2808c8a9a2307540e58c1b183e05642de8b5e9a1b3d3460c8ea91d3630bc2d085c10846110461c4d0b83d61592683cc291ea63082681c0fd08ae193267bc643187133ae03680fd01bd33860e482cb0f85336e04582d11ee533568928cd1893a127c6178355186d33361238f410101332e1308c290676308a662c3dd222532f6614833b1835057e0e3815f183532963218c3a994739cc40b4ca18972327e61b8c9d82de32462b58c1e8b7b315c0358c2701e6) (q (ReplayFast.packedGroup 6 0xdf205ac2c5004e00b4019807718460b241678c27184a02d405c8fe9052102e661182d5185602d405c8d0b186d02e661182cf184a0b5c61d86151862180416a8c2b06e2307405f81030a2a31e4388879308e102d661182d7187612cc61884b7185e0f4c25c8c37004e0b3c61282c9184e0b5461580bf017202d40818035003e00b47d7837106c6307428a8c790e161c443c984730c022d9c61082070d7e01045f0411783ae256419b8c2a806f00dc21987d910ee10bc25a8c31187602343ca8c230e96086461282d30422308461b80d31872327c5af826f0082045c0ea81d718361a6c6154795896a30dc3a58c390eba32745af475d8b4a1d723a5c45318691d0e3048c24805300cc03b8c8b0942034c2d0806700521d0c61182190b8e309461c808b05a61bbc3e187b90f2a18cc3048c31181a12fa3a1c02901a60814017807705ae1d0c045808d184a30c416d8213095e30846758b5f04c209247a786d11f811d0e16b80670942034c10280771ee61cac127832f185230ac16f83ba805300bc01481d5038e074c61b8c1f185612d4632442185a2309200ac1d300ce034c21084670da21b547a686fb028a003400a82f71876239c617849d0fca336c2d0874a88cf034c65b8c2d07ba01ec21a843f089230bc61c85c7085d10860e9806701a6000c00480050082051461087051eca451c3c385a10fca30bc2e98c3b05ef128416c8f72852b30ac0e98c1b0392056c60f401b84ca006a10ec319023247b200ec4b700ee0b84675801d004a1f8c61c41df83be083e0ea81cb1836325c60f41df887e034c255806b05a6022c06087c30de23b24368878703be083c2d68c23228e2f646108329008201f46bd8c1b0a0221ac06b420f81160b4c255806b01a61bc43c387c30da210fc45841df80d6034c37887870f861b4421f85a11161076e04582950e8501fe81c83df07ae124203bcbe100ee30cc0ef8c2f01b6111410e8c3480ef30cc06981df185e01dc611807f0942127c24d8c3b186e30c40f481eb03ca0f7c60d8c2b183a0cbc0ed8b5f041e3d441348ec918721b5c4aa81e1996e30b20edcc3300fe126c61881df185e30d422a8ebe80ff30cc0ed8c1f00fe30ac0f58c7e80ff30cc069807f03c22d7c0ed8c1f05ee119c60d42f780ee308c0348c3301a60bdc0e182d51ee61cac197824f00261b1217bc1df185e036c0468c3107be091421541e19866034c03b8c2305ee0224001800d183a07840f18c1b18562e5474342f783b6307c61980d300ee308c17b8c3904d2083c63f42f780ee308c17b8c3b1aba0bdc61d8c3301a601fc03b8c2303861b9c1328d5285ef30cc06981df185e01dc61180690386036c16b8f730daa32dc61681e787ae40c20edcc3301a601dc61181c303b607640ee82f71835034e07680f101a501fe2d081df185e01fc5af81e7048b115461a41e783be30bc06d843080ff16840ef8c2f186601dc6118069038601fc0f388af1862023478c407f80ee308c16a8245047a30ac210807e83cf168461a81df185e01dc61181c308a6113461c8c2d04d2010c1d9808d03cd12b66488c3683bf30cc0ef8c1b03b6307c233c1e918fd077e619849d00ee308c0e181df183e03c42338501186e07ac0f282f79856307488d82d5065e0bda233cc3303be307c24e80f10fda2f820efcc33093a01dc611816f03b2077c0ee8b5f183a30dc61580ed0a022012210cf430101087683f8c2c841f01dc61181c303d207ac60d8ccf1855079e3ec8c30822f112408b415381de03ac069cc55183d01fe0f381e317fe306a03bcbe101a601fc0ed8c1f01d201940f48c3703ce30ac03b81c300f21b540a987e7184a336c0f6c49f1865054e3e6807e81a701fc06c80d3019a01040218c21185a084412b82550d1a0d0c0a98cc480ff2eec03f4149983230aa057c5c704ad01fe60d80af00fd045e24f83b280ff307c0ee8c2b03be30dc03b811700fe051e3588c3a822f307c0ee81d9043608641be40af96be01dc0748149187601fc10882191842309402080790da21b6437d8749022e30ac0578b9319ed045e0e181e3022e446c0a3414996be03a403b81c3175a08740a48003000a01043628c21059a07b450c8c26829301dc10e80e90386052403c800d229105260328077038603a410e8f6d1eae307416c81e3185501de5dd81c301b22d7c03b91432296096c61084ad184a0ca46658c3b01160b4c60d8c29066a083c6198c1f1a6a03b40ec911b0d8901de2108c390b8230ec03b8c1b03ce07a46c48c2a80ef108461c85c11876171c61784ab16be119c03b8c3703d6077c0a44467884230e406c82550422308461484670bea0d82233cb5f185209ac61383bf076a05261078c1e80ef30bc2808c3b0b42070c19481490e0a1e1c228842500ee004400a86c505b20b4c2338c2a88432d7c0e180d9084209bc1388c37184230a46138beb22860cec19a833306520cf460d8c2b015e307c0ec913f183a446c1558f5110aa1bf43848c7903121ac461885131f7630ea03fc0d904ae170488a8c2f00fe30d2210c1e903d6077c60d80af183d01fe61c80d904aa054460d807f0a0230dc0f581df183e2ee4057407f81b209540a88c1b18720ca412b85a1038605243828ec90f0e1b5c5dc8b5f088201fc0048420895b3084137826b19ed11462808422843b189419480c701b2) (ReplayFast.packedGroup 6 0x7408d81530532309a08dc183003a046c01988030161046e00d8c2f12ca009c016803300ee126425584a9187630dc175825d01be0c6408f84dd1d9d01fe60c8254803b0d2c00e8c390b76170403f801b185e30ec06bc4ab0163259460d8089039a02b608180b50d8901fe00d8c2f187612ac4b28c1b039a022403380b5020600d40198077065209fc613815304aa1f9c37480dd0e1206242898619090a30c463c82d2803b006c617896312ca006c0c185e3003a0bac1a585cb183607340448c2f00ce02d40818035003e009c016803300ee030476481fd01ae30dc25c856709ba464412a401da08e06dc2eb8665023d006e0588b5f0236168400d8965183602d401a8027005a0074611832f185601fc05681d5038e073461b8c1f183a12d41b88c65184a309c105826504923d3c368870480ff259460d801b003a308c614832f185602c45af807f0236168419480b500ee078417283458776309a172c0b116be01fc08d85a1016a00d40a9826505ca12dc215843517161b9a172c0b502a601fc08d85a101622d7c1328bfb184a259460d801b065e30ac61d8b9701122e620f0c2df05ca309c612815304ca2fea00ec01b065200cc7c987e704aa309c61282e902a6007461540b18236168400d832912ca306c019816f183e071c0f080b1185507860f08965183605bc60f81c700fe046c013802d00ee109c22b8d03186630e406f80d305da0b7c1748c3b184e2e9461141e1806a007c63e407f83c201fc61541e1817a046c2d0801b0652259460d803301630cbc611876704a901fe0588b5f0932009c016807700fe037c176876480ff340c03f8c33093e30da058c0b10932046c00d8329005a00cc03b83450192078461c827104d2309c7f08c22868b09546118269187207862df8764816307840588499006a1c120f0c0750932046c00d832912ca306c3688f4f1866128424f8cd1187630dc0f085bf184630e41978269068a30ac6148d1f02010d1608d85a10036259460d802700ee0cbc7b78c2b2242309208dc035023610ca122c0d3097d087e1b88c24823730cc06989651836019c24c84b5186e075405a84af186202343e186d1006a10bc61a844d08aa30b465b8b5e8037006c25a8c3712ca306c24c81d51866034c08180b5095e30c404686c4803700d42158435043e3b2436b824516be006c611811b184e30cc0a98cb7106e30b411cc2391871078625083451875046e019811b05ba145200dc24516be087c76486d70e063cfc21a80b50036078461380b10235078621a80b506aa09a461c844f03c230ca1aac35500f9006e132801b06ab001c123421f92ca306c1aa81d5043e30da1aac9651836040c0a241498ba6192a08dc9651836019c05a803502360b7416f82db184630ac61281d301160d541a58f728237259460d80b5020600d4013802d00ee037c67580e101fe30cc5af8c1f038e05143628ec90112000c36b8c1d00f6046c08e84350892204461c401d8116259460d80b5020600cc0e98149184e007461182dd04fe1b1428acbad1876174c12b427f85ba07f60198cd6803b07f44b28c1b065e082c0a48c2703a6022c03380b5006a00b41aa87371ee60a0c300862b18760b8400e864116be16fc61c84210e5d05264b28c1b03a6022c03380b5006a09fc618814918460cbc0fe83551ee6126c6194149829207f625a84b7028e30da0a4c1fd183a046c08e81490f2909fe0fe8c1d023a046c01a84af04fe1c44611427f895e07f460e89651836074c0458067016a040c01a820b065e0d5439b87611ee60a0c13f83990c020bcc5d78f39186e1cb42ad8ec9230d0d563959017171107f608189651836074c3e68189016a022c289851503fa308c1978559186e00d421985a117121cb41aa876320e2307a28ac4b5095e30dc28a8c3083fb02d44b28c1b03a6019c13e81fd228a1ee401a87e318761e542d085cd223e30c4304863290070ca412c41fd806a12640fe87e38ba610ca0fec4991876129c0fe8c308f9b259460d81d30116019c05a870d01821c3c6118499006a10cc2e98765975a30ea387c70f0eca1ce4385872b04160cbc61f824705e640523cac03508651c460a484328e0b020421a842a8c7f30c42d087d88bab315c45b8b5e88e312c4618442180ee099c1348c2719d62d7a1a5c0d31865087e03b8564829317342ea866a816b0b1401980b504aa0d2c61d8149185e087c05a80bf020601dc1948319084216842e0863f08e630e408c84dd1836159c61b80d70e0a1e1c228843d1865108605a82c50066095a1a5c0b5058a00cc12a82d9069630aa1a2c0351879052605a8345029202d401a82d9187a30ea1a5cc1901690d1605a82c50066095210fc0b5058a00cc12a80b5043e30ec16c814882970d140a5421f816a0b14081803308e212dc25c84b3186630bc61b8c310e220974194877f043e306c28080d7068b3b2c0b2421f806602d4162871104ba045408c834b068a30ac10f84208eff10fc5f0471188e212dc61784b318620f4c25c8c37186602d405f8103006a007c013802d0b42170461c843d083e1dfc3848faf18f211cc08e8c1c8d37320c60d4471805a0b1401380b5006a007c0198faf08e2095c239c5cb23f111c601a80b5058a040c03b811909ba047460d8485183a30c432085a10ba630bc40182d38ace30da05cd19d0e3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d3c368808117762d7c2238c2d186a2fcc5d68c93186d00a60b7815f187600942f180771fc200a461781b718662eec5af8441004a005c069807d18423ccc108868d198a30b409580430f0e1b6c63940298932005c2148c3304da00ec7618251005109b65dd8b5f186611240698fc518e505be5dd8b5f02de07f60568c22839f3c9412b407d97762d7c22080410932005c03b8c9b00fa30c436884b11e9a30dc2118451197a346a0b7c15f18762eec5af807705ae076c7f58c2506963dbc7a786d1039e30bc255816e839f2eec5af8d3f1776073a0edc2d717762d7c24c834b02de1d74617416f88821aea0afc02517762d7c03b82e11866037c0698449096e12cc6178c311fa61e1c36d816f03b6326c0208c21228e057c61141db97762d7c134826f1846451c610416f804a30cc5dd8b5f096630c425b8c2f1fa61e1c36d84b9186e1124069815f1846174403d8bbb16be005c0028043008230b46108f330422331419483430d35057e5dd8b5f04d202020a3c0770ad635020a1c4570b8e442c218412b893a10dc7ea411b985e308c0958c2102362fb461d412b859201ac06984990196005c03b8bed187612cc25c8c31186e02341e9877f041e1ea437787c31ee6169c79f86d11ee230e420e8d1b065230d41aa845f16bd046e16482ef096630c425c8c370efe0234069849919422d7c02085bd0766072c60f40d785de30ec25c8c3700d6034c24c82110432308461282c71a22076a05dcc2702a612dc2578c3b1862095c1088219184230941368734816b07540eb815e806f00dc05740b1986a2fcc0589041185a1f642298043186230e40568c2704e223ea058c435089230e42e39040815b2f64619807f98520056194833b066a0cf41998c1b002a30aa016c26502a61b5404040279836074c095401d8b02167200dc3331851005e00d8c2f12c630cc00b80b1183d005e06b834b003630bc0b78c5716be005c3c386db0101005e00d8c2f00fe308c62b802d004e02b461d811b186e23bc61380d702de2d7c27b85a112ca306c05a8067003a0d2c0fe902302ca107461880170175035e0568c3b00fe308c08d8c37004e00b40588c1f02de23bc5af8265184d02c60568c3b03fa0d2c00e8965183602d408181c71ec502b608d8c37015a0d2c00e801b185e259460d80b5020600b403b80d7184e30cc0588c1f038e1fb45af8ceb096230c40468f62816302c4056811b186e009c06b8c27186600744b28c1b00fe308c1a580b5003630bc2d687cf185600b40b7912f0772315c5af84b1235e31bc1308c310f0a30843dc82ab0e8618ca058cc33003630bc03f8c230b5a0d2c00e8965183602d405881c7183e05bc2ea40d7803630bc03f8bef184502b600e807f1846006c6178965183602d41a580ad187616b43e78c2b05be309c2f68c32815b007403f8c2312ca306c05a810305da0b9c6158c2503a60cbc7fa401d8696006c6178965183601fc611811b186e007460e8103015a071c0a18c1f02de0b4c5af827f187630c42d683d318661f943c18ec91b1a30a2056c07f1846006c61782e3185602b416f82ed184e2fbc61d40ad828e259460d807f184602b4614832905c630ac00d8c2f186a019c05a80771ee61b5417283bb068a099406b43bb80fe308c00e8c1d016a2fec10f42e5847e105c0408b1085c7259460d807f18460cbc056c0ad12ca306c05a81030d8a051e08d8c37003a3074013802d00ee023461884b10a463b3c06f40ad823630dc00e8c1d00ee0374056808d0d9630c2056c965015a306a03fc11b186e01fc1718c2505d630ec04580b505ba309c0a989651836019c1748c2b03a61bc43c9814701ba01dc2af4147803a307400d8c2f0a26148c4058c3080ff2f844b28c1b069602d40818033028e1bac0e98c2b006601fa169c4b9200909fe2588746828f046c61b801d183a01dc04686ff1861046e019811b1846051c1748cd7028e259460d81d5003630bc280801d183a02d4081834b0e8a022c10f4147869630ac00d8c2f0206259460d827f03aa140405a874503fa051a13fc11b18460ca44b28c1b03aa00cc12c8c8504a9046e00d8c2f04fe30ec2d689651836140400e8c1d016a046c04580ab184a1f3c1b88c2a82370d2c08d427f92ca306c0ea801b185e140405a810306963d8c0fec01d183a00d4045808d184a30c425986150326121208dc965183602d40ea801b185e14040818f62816342343c08424803b006c6178965183602d4044801d184e054c0588c370952386a058c01b185e258c016801d184e02c4013807702a6046c06f8965183607340448067016a040c37487090312144c76740d782ea2d7a00ec0d718760074611896518360734044801b185e02d4081834b186612746148e1b0d8a30dc194832f1a3e30aa08dc0d71876259460d81cd0112006c6178067016a126425984b90de230c461b8c330f0e0f4c280877f083902c60a980d71876007461189651836073400d8c2f016a040c03b80dd05da0b9c6158c25065e1c3c05881890952144c16940d7803a308c00d8c2f03fa046c00e8c2312ca306c16f8c2b065e0d2c06b411b8696006c617801d1846046c0fecbef184d046e4b28c1b003a308c06b8c29065e30ac08d81e180ee0eea06bc01b01ae30ba08dc01b185e12ac4b28c1b039a022405a810306520d2c362401d8066) (ReplayFast.packedGroup 6 0x30940498027005230bc03980150036308c1648bbb16be09940a9806500ee0f5c0168f73011a30c425780df05ce30ec01885a1171610d475f4031805230bc0468c31095e006c611905909e6169461c402d805230bc016842b005a00a461784af1862023421785a1006102d66198027005230bc00a801b18460b245dd8b5f04ca054c032808b04162fec8a28f730b421ce436a806f185a0f5c01688af233230c461d8609050500b65dd8b5f002a006c6118435005901be021844518e500c601380150036308c1648bbb16be09940a980650f31009e61981ed186e005400d8c230592054c5dd8b5f04ca25940138c2b005230bc03984a1093630ec61880951d7500a6619840d002a006c61182c917762d7c132815300ee2ecc08d843f093a30ec0148c2501260b9c06f806f183602d44128030816b074c05a8c2a8053006c6118bbb16be005413282c9093a054c21f86bb0b422ecc61d840d0236082c0148c2b227600b43008737050502d600b8077039a07540e38c1d186e307c1b286af035e00de28f8194806301947de40298036308c105808b093a2eec5af843f002a0b24132815300ca3ef45dd8b5f087e005400d8c23059209940a98ccd03a605ba00dc01500360bac7be401b986601c400a82ef17762d7c03b801b18720094138844901be00a405d8c2f05f630ec06b84b90966097461b8c31065202d465e85010296059400287870db60352014cc39002a0bbc0148149185d00a62d08bbb16be112400a815305f630ec2598c311fa61e1c36d8836803700545dd8b5f00ee006c617849d005216842e085c50b7630ec1668031006e09ac6108c290fbe3d4c5f5833b0c6630ac1998c1b0c021ac433581d3186e1b1c61884b10a423f4201bcbbb16be03540218041185a1654610403197762d7c3688f4d0f1500a600d8c2f002a0bbc5dd8b5f00ee450c610804104d6035436c8749192a095c06b91828037171c01b401597762d7c61380291872005400d8c230b8e02b200dcc33184e00540398077022e006c250849b187630c4170809501bd006e6138029187232946138031003630941678c3301a62eec5af806503be022c7b9872b17120ca408b801500e6005c03b81db1862025406f82df02be30aa0edcc270062006c61282cf1866034c5dd8b5f00ca076c0efc117003630941058c29184e00540398031005230e403b80bd052a0b7c1da80df0c860c2404a8c3b052630c43048280822f006c61282cf17762d7c6148c3301a6309c00a803100ca126425a84af096e30dc6188c3b03b6045c0ea8c1a83b71824045915c80372eec5af81db185209846108c33184e005403980771fd6006c25a83bf0959076e61980d3184e0054039803100ee30a40ef8feb03b6126425a84af096e308461b8c311876081c046919b05ae3cfc0fe881283bf30a461980d3184e00540398031005230e45dd8b5f00ca01dc612808b059e3dbc3958f3f03c2077c06f8499096a1bbc61b81fd822e463460d41df984a025444881df18610786612808b01a62eec5af806505c20b7c61d8c2b052a0bda0efc5b90b7e187c61d86091129076e6198c27002a01cc0148c3917762d7c03b8feb0b2a12bc6168c31008601f200acc2f00622eec5af8c3301a610fc24e8015049630c20b7c32916ba306a0afc32f1915005600a8077012a3f846118c2f17762d7c0148c390c8630ec61982d703fa098461091d917762d7c24e80d30062121c8358c2c80370b6c8de4015985e00c40148c3917762d7c24c815f0d5a00540f08643187630cc0b78c23057221bc0ed85c504da30c42588c3703be3094621801b0cd509b65dd8b5f087e034c125c77d1fa505be149849917762d7c16b81fd04c230841558c2503be082c0b741fd97762d7c0698bb083c30c0c00a41db8fce3ccc1604015805200c461c864318762eec5af8c33087e034c8d7849900ca078461181db184230a41df83b5183e30ac00a81c90fce309441986d519b507865dd8b5f05ae30a41df83b5183e30ac0e486c7186212c46c441db8bde451a0afcc2f03b6057c8d741db852600a4018849918722eec5af8643187630cc35782ad056a3094610820903be05be1408c370c1211c20afd0551851035621f8c7280fb111447d4031986600a461c80310c8630ec03e8c230b5a30bc2d0815f115e30c4253808d00e60b5c5dd8b5f00ca01dc06980d505b63fac18484b5055630dc6108261008230d47ab81cb03aa307c0ae8c1a81ab034c0148c390c8630ec03e8c230b5a30bc2d0815f115e30c45dd8b5f184a03547968c2c81ab129c06a415f80521d2c61c40d5879a1824237878f0daa32da018c07d184616840148c390c860c0461d85ad185e1d2c03b8031096a30dc6468c44806301cc06f8031085901f62d080d480532eec5af80290b4201f40fe40d5977602b45af407d8052009403b85a50b4e30ec61782e11f5500a65dd8b5f005201c46118269111e00a403e868d00e601c42f18b9b00de0d4c6178bbb16be092c619407d985200a403e80d503c101f65dd8b5f00e2308c134806f069630ac16a8026805300945dd8b5f002e01dc014826904de308c6108c291fc23ccc108833d09320ccc1a58cc5185a01f48358c2e80fb12bc248402982be30ec01285e317762d7c03b816f0052308c2ed81db1fd6037c612834b05be022c7b78c2b0e56)) (q (ReplayFast.packedGroup 6 0xacc01641db8b821c8a0b7c3ff0b3d057e1f1842a82ab125c29e84850921054e1ac9152829717e42c085990b2e01847d841498bf642a20a3c065048105167fd913b06e905061c288cc827f043c0ca411b821e07640ca411787c610ba080c54b12bd03e630e84890581035e2fc88f700c2414a06ac0d501ae217407c856b1bd903e66c88269176d035e41f826f04c62f1c2b58bc281ab03546a48dbf0ad636e206ac0d501ae09846aa856b1bf5035e5d5856b182d03568d88df481a718d40a040c58c72410a05fc407036902f602e805302f902ee6b38374816b0254258912c81630dfc1e140ada2e21862038c303078100a6038802880ff0a8c806832080fb100427c8665219901e6265910e80ef3b04605406f8706437c87b88eb1fc50106145861c806311fc30e402d815203247708290804f14dc4a1401b8cde341200ac6670cbe0d3a009c49f03ae1f0a007cf770a8a3b9c7cb400d81e2415a003c4911daa14f424b400580061f9c15782dd01f20c54002868d1f0a0c22002c2190531000e0018c1f002a30cc06581468007000c00a80ff184e0b2c61582c7184a0b3461d82c9184602fc4b28c1b17762d7c0028c2f000e1b44686850105a630da003c01501fe309c0028c2f00060b2c61582c91846323c683400580060b2c61582c7184a0b3461d82c9184630647544003802a000c66a8bbb000a040400a4005800e000c4b18c2f017a259460d801501c2032c06480c317762d7c5d68c331876127c24d8005186e30c461183df1852347c615800d199d001e0018963185e02f44b28c1b002a038406580c901862eec5af8329000e308c61984a1093630ec61883df0e5e0036210902f1871001e619800592c630bc5dd8b5f093e128461b8c3b0ba602c2001c00d0006308c0028c1912ca306c00a80e101922eec5af825504b63cd4610826b04de309c61c80ff0b8e30cc60f8c2f027e1fb2002c00500621b4439989651836073460e800d0006308c5d0800f184e0dc46128d0704123472002c00d0006308c5d08965183600540708bbb16be01947ab800500821b1461083290035000e009801501c2009c613802d074e0bf4009801501c22eec5af80790062000c003402d804e309c009800d12ca306c00a8bbb16be2e8400381cd03aa071c60e8c37183e449401886d10db63d3c3cd802d185e2ecc61d8c0706523ce410f402d802a259460d81c7183e4494122801512ca306c0e38c1f224a075461b8bbb16be11140168c2c806300544b28c1b038e307c89281d5186e03845dd8b5f196e02046168c57185e00b65f98c34800f009c613801312ca306c00a80e101962eec5af80650f863dcc7ab905f0da21cac0038081049210d420b85a1086230ba013c013001a2e84007c9651836005407f8c1f038e30cc07080cb17762d7c03287c31eae1b44021800f0101004e00689651836005407080cb0192030c5dd8b5f00ca09942108c27187203fc6198c1f038e2e843e18f730da23dc465b8013185a002400286c5047e1f940f38c2e8027005407080cb17762d7c65b807b001f30b421f8c3520fe30ba006c9651836005407080cb17762d7c0328c2b03a630cc0068c23065e333c134905b1872004c610400d92ca306c5dd8b5f002a003c61380ff183e00346158f33184234bc5dd8b5f1e6630840208015015a259460d8c3303a60384032826f1f261f9c61c821b184a171466d86d508cd003e0068bbb16be003c1358265004e30841088c22801f00540708bbb16be259460d8c2b03a6003c6678c22801f00345dd8b5f001e0104610801b8422005400bc0c904a9003e4b28c1b1856074c5dd8b5f00ca00540708f57001a30ac4b28c1b002a03240458003001e309400b8c210426009c00d86d11e9e00b45f58c22805b0cbc1234027802a03245dd8b5f04ca0954611401b802a03845dd807916bd005e0068965183630ac5dd8b5f04d6005c611832f10e1005e360800d9856006c611802d006230b461980170116309410c808d1862005406283d91842003419489651836074c0708bbb16be009c61381451e862072018c02d001a000c19489651836074c00a80e117762d7c6198445229201ea016c9651836074c00a80e101922eec5af80650f863dcc3688f711866009c0168c27185a01bc837826b187230848cb9143185e1684095402d92ca306c0e98bbb16be019400a80e10f861b4406580c50186005c0138c27020230a4199833d00523084020826b191e0ecc6178449047100a61088cc4804f2eec03f8b5e80370ca44b28c1b1856074c00a80e101962eec5af8065199e416c1348c21187230cc009c01b0f863dcc36286d10e5600140098cb700f6093c616843f0b424164617401b802a30cc4b28c1b01c22eec5af800d028a16547648c2d0dae32da00ac029185e009c00a84b5041e30da00ac029185e2eec5af80150036308c13280270062306c0e98c2b00ee01cc8908c250592054c01686d10db23d3c3a48f6f05f2311c2d0829318423cac2194031986600a461780150036308c1648bbb16be099400b807702aa0ca401686d11e9e091c12680070b421f6480e8c3100fa30b2016cc33005230bc5dd8b5f002a006c611826502a601bc0408c2d086a409a013cc33004e00a461780150036308c1648bbb16be09940a9802d185a010c22283b31716023431f402d816a) (ReplayFast.packedGroup 6 0x29c17483db07ca1252174c01907060ba401c837123e511e61fb8f26837f006405391c105fe0c142a29093037e01448a78479096200aa2e5c251224d171e21d8de28b8b0f2c1f745bd898608222ddc225189d042e29e810a8b5b38ec6ea85ad1ca116866de8c1104c237da2b3c43b1aed156e29d90ea8ab3368c2d68daa8a43382433290e084d709ac5e2451f851e0dea28ac3730cd506de33386630cd2177486381b689f7178c90643b596fa0ed46024343880a150466942998bf214344ad41438b0a08442cc406d809e1242028c0911a4d005e0298299010603240659143002e050c8138b6e802f0a6402980830192450c10880171fe201b402982110532005c04180c30192450c27d85cb0b822dbc28a868d068608d421483f922ea00e40289191023a33ec7a9919c8a2b0fec8c74343868612fc6b744fb80a60a6404180c92286084400b8b6b00a60a6404180c90bde450a27cc087011a313227bc0891ed50bf625082fc89df0e041ba44ed9b021bf2267c4d909f50a662fd83ff16de084414c44bf8cd6137426d8038897704f40e388e303aa348a14cc29922e2192a216c5fd085912b62768eb889572e1c443859c88f70e0414582be817702ec1be447181262fd2233c0891ee9117e1bf8374835700ac0d54017802e020a028c06d00a223e222bcfaf21410fd68ba9200806b17ec01a91f507e9114614580628383124c0e0848e82bf057c2f0444f86323ff203ec50b00f910ce83d8f5e885b0ffc829442981f61bb209dc13b154a17ac4fc44278cee179c34944259382179c4b644218af6242a09dc5e722ad00d62108596804700d4011813a884719d48ee4421a01e08cc2cf43bb82520eea20ec7c11e1d10060fb860687c714d44a342d59612189c58542d185aa0b446e0425d9d360974175806281a341ec1924073863601ca05fc4cb0aae1412039c50b085601cc06883d901a219a405f8fae87b304c409b8038848f19f41234187838a061a1dfc67f10a10eee298883a876b10f427743658a7242c21adc53721350d5613291368697128c8e543458a82441a19ec0e30ff506e618181b8867700f445541ab8a7642ea08dc1ab02350c26043877a85fb03bc5c842fb8cde197217cc4b123bd0ba61c191f085cb071c66f42e38ce21f8216fc53d08f50b6e1c285ce85a714f480d42c18a62412a15cc54f16510ad6336867115810a5602e8f1083630734417403783ca043c0d88036849b148c75e424385ce1854851418d925238da099ce831c71045e32f8667022d04ae174825a80df343c55c818d04860934563812b00de178c46b88db0a6e04cc4cc418d849a2b1c14a81f280df2ae42a7824d158e01bc14a824315363e3c3ff87c10ae221ec787802b0a5e2ac44cc818d157d0a561218a9b03ee3c2c4cc42718a2e11ac481426d8982199483984e2849b3c2c12641398bfa0ffc2cb865f226904ce2028b010b2e19942c28c89027204ca126c99904862a6c55c824d0d162a34127c54f1e4224dc787424d9572090c54d854f04e23c3c3e0829484872ae415a8aa7049e2b1c2fc824d151a1a04121862504da214440f8bfd1f2a2ac215ac24f0bfe2b1a127c2b50bf62ae42a790d2849b0ab456382b9157e093c55385fb241a0932127c54b049d0ae61568ac71e1614f43578951056b2a9c55c854f049f090c312824f10510ab62fc835a8487192432285e304860ab4561867d0bf22b1c34987f70f3e09b415a83eb080a407c55842b586060c041218d6321290ab66fc8e810bde15fc346806124163dfc2ec42438486098e2f7864484872a344fd8ac3047e090c56385f9120e3c2455385e906be3762121c9fb151a1a042f386930fee1fd43ff8ea30f822a348ac82630a96090a131c79f22b23c2c4cc826d11aa236440a85710ade475c8698397072a07d425085fb0dd214f45b08aa70f1a2afc5588e2104c60392121c53d157d07ce76e8e44825b1a2462f91a9195a0bac5f5412b95622ae426186790a6a235446c8a9b0d2e1f443fb87f50ffe07dc0fc81f30f3e1d643d387c1128a3b642838505099e15bc02583cb025a12743798f4d0df61ae43e1812b0fe2090c18991b880df151c33a8ab900de17ec5538f0b13320a543e082831e1e2ac45b08a9a852b178c3ff8f8f0bf22b1a037cab900de09c48698ac6850714d45fe42719e1a1a8c81486a1154e0d7c546850d15362ac4137cf210a6a2ff440f406f9572157433086630cbe09bc558853504e22b1c3448ac300de2a9c20b82819c2e22ea037d029151a3e4454d819100dd09c629a88d511b2436472280990fa21ffc16c81c90f822ff42b78757220909be33186610aba09bc037c06f1331054e1c3815284df434c5638f9520522a6c546819183ee0642136c53704da0e1c4cc426d8a6a14bc55888cd157d088e128822284d31964198426387da11ba127c5eb13f509362fd824102de0ffc332865f0b0a210c232823500b2001a038c38500e1082e1058e9b06e9092e0949212834704a429c81a28493023c6ab42478af6189c2d8424583960724844424187fe433211cc90d0c99087e8428b86843712846d642198a6e2602107c35106a60ba40e7420b85d20972104c66f2185081e29b898283fb208435b41ed9cea18720f3c49d0fd907863338319062e42aa0efc4bb0aa638aa016c5810062007463a821300b2))) (q (q (ReplayFast.packedGroup 6 0x178c5ba42b7856e192a0c7d17b17c6110471c414d831e053200ace81044a0054003839f218217ac3fb874f06a1005619f8e81044a37e41f58f0b000e0fec2f586eb0cea430400a87f70cb61d3c1908a911506102e69c899087f7001c29a8675218200543fb865b0e9e0c844b489ef1a7227b21decacb134202f4570439f93e6313c5004353989e28e21a8cad51f8e2a7a1a7c52d22b10cfe27d8e811bf2018478585e322b20dfc8428fb1217a3b5c22f839f0d3d0b760b3816d07850b4e1fc8596841f452c10742578afe46a41eb8e6a84a714d429b899282ab09041ff858302a907861fd81e084a310142cb42219d460efa10fced508c1085e06c90a2841f095c16e82bc83c315fc205872c82fb14440be41818b0209020b4cb330c422992056d14b0159005686484e2800f001c00a415b8d1a18f412985d882ab12443e38154822f02a47bb91e0800f090432f86650bc60ffc829816f1c3e00940f0811708d2118400b87111086001c15b864b096e44ea08bc2410b06178c0b78e1f004a056c08b81751a6621dc322415b848216142c18e1f07fe053c0b080391a6601643ec849082a325b405e8a16822f199c08b40838cce020a08bc65f022d047e0aa8d870921042e2cf83f90bd9020e85e8598802b178c04181510d223c2c1288743002a1024085808302d2164c86087f70f3e0d641fc83eb0a2200942f1811f02b6053c19f8039042e088411884c109be00c410786eb09c60604592420f8bd6179450889f912ea33c4510411f8d223c2c1288743002a1024085808302d20d6401283f90c1214442f181790d36450c08f866106ae0e2c0ee8ea7174e3e1a08fc10b06b21a4478582510e86005420481690a2205e434d802507f218242f1821f23ea00e408f820f03b2339c5d380f708f5087e89f864c8107042c1ac8025002a0fe420486090d221d0c28882511e16178c2cc85ed215219940a78169023e083c0bc808301fa4782107c5e303b2339c5d391e082d31a4486087f70f3e3cb41f585110bc604840b488b30dd6139c50a85e71645060659f862114c1042e012801507f2102430482511e5a1a443a185111e16178c10785930216087c0a78039095608c40a181510d2214442f181810d363bcc43088b3142e28544b686fd13e1087e0128609041e05ec3a185e3043e33bc8fa82d302a205fa169c5e30d36095c1a681dd0406439c18291e0841f00942f185990bda199432f814f041d042e2f1810b02a33ac4326410b8d223c2c00a8409004a0fe427d87430a22087c0bd81510bc608d40a1908504a2182479681810216198439988b30c8a08e472686370e8e0ae2085c217069e042c26f417b82fa10a40bd411786a61cd41a8401584a2178c2cb81170b06197c33386650b3e089482986910e86144433a8f0b004a0054319814f041e0d6416983bd010603d40658154877b083c1ac84390e890b4e86087ff0f8204840b484391dca2a445508991017b153c787401584a2178c2cb81170cbe199c33290530b3e1a443a185110cea3c2c02e805900a608cc21c8015017a1d140ad8151077a15741698564877b1bac34885110e8e0ae46ff8c111cde321c76f83bd18b51d1e29e89108e8b4304400877302f207bc34d883106ae0e2c1d68aff1d4d02f6029805d0bc602f40c081510d36080c77991e0802b178c2cf805300ba165c2c2835903021d1400a83b90c991d168b891470c8d1d0e01285e306872c0420283430b2e1cde2c283d88e6b050c8c942518d1a1a446fc84050a223a042f1857f07f239ac00b8061004a094401c913d0e6a3c2c8b787370e73032c06d82028e6f37e4740806107f2009434685e30afe39ac12886090d2210142888017097e10ac5b5862511660ae404c47359bf23a04030857f0d1a178c1fc8e6b04a2483411a4733804a178c2e8864c8e5f031c83c433782f20cdc0c0472d89b218e2395d20910311c8e1f58ed88e233fe41a7470f87420e8c06f47058cea14bc2a58ede8e0707ac06f45cd8a5e173237fc315073638047aa40b1873602c237ec53914510c6618c91fe81a3130c09480d109c91bce2a7809883e707dc2a781f28de30e0490346ef9c4e38cc88c46eb8a6a14dc4dd46e7858243fc0cc8f5e8573152c15c46d78fce2d12363c12923b907a618a81e903ca02e41ab46c19bfe0d5a35dc3070c911ae61c28ffe8d37032475944cf9f8e457c1128121099d1a2e3048352899f424c6f891c082bf1994334815e803300642674471803211c2028c01900a112fe00c84be852b006414a43d980320f6201ac01900690fd600c83f488af006422b4239803208e20f6c01903d9078600c81e0816b006405a40c58032031232ec019198918fe00c893e8c7300648c846338032403a315c0191fed187e00c88ee873b00641ce4609803245d22ffc0191f5d17f600c8fb88bdb006480545e180323faa2eec01918c9175e00c8fe88bab006484345d380323aea2e8c0191dd5037e00c80de8073006401c44d9803213622e7c0191d3d17362a481f280b7016c5e443678b9a19841b345cd803211fc2c0861d051e1d4404f8ee106d610241fc8938813f00643a8819321c211fc1b881ed0c363aec04f8d2a8a8b0a2c416804086cf006446989350b023bf41b3802c892b179c74a4367806210241478367097d0f963358383803239d2174c2870a8a) (ReplayFast.packedGroup 6 0x2cf45a38417164d078e60080a882df05bc247413f86f6078c09f4567973e35cc22285668aeb0ff42ba43a586ea0e940f1c37503c60dea327c8af1fb6185a315d12b0c8918a606e8eaa82ab19a40aa45cf88fa18722e6cfdb1165171e31086948b4b22bc8cc90e28b47473c661843b1991166e222843f1c31111e5b98b76877b0ef42238443088a304a223cc09088e3a322a8c635118a1b5c42a45099d7e44ac87144e78fce076c0314425884a2ef20c9cb83032632bc5c243b38b360ecc0718c7688af115c2d285a71c81115e6e785a31bb510966e7843f1ba5106e75f85bf21c506b65fc81ad18050fa630c861b012a0e0a1dece711cd211245fb426b84d63a3c5da82651b3909ae6e3826b1b1d0d6e5da8db7087e36c2167c2cf05ae2f3a18fc2b9045f38bc680832f1bad06fe0df822e84db0aac831422f97862efc21b8bc0837f06fc222843f1bc106fe2e38de6800700fc01e800283672f4c21b8bd48327111421d8d08831f19943308424829b063c0c941338266053437c8be283272f9c724843f1c7d055633383e8829b473421b8bdc827b39046ed85a71ca904ee3a08692803325248b984050a8247ac24b8059003224ac05480cb090a3b8a024c5cf160900d6024803515a23c2c4d481f7002a01bc7eb8ae7080a03cc57682250b9a1a642738af0806b00d4024813b1e1610e209dc0150092101478580f3044a14dc297898f134a0496273869881e745cc4a490ed026204dc31940358276012400a8fc9006a1884024813b149628d452686fd1e1625f201acf8f10021dcc3ff87c10fea1e9c3fb879f02aa3c2c01a88b511722a14543898f128a3b640fb8f0f024a0fac8ea91850762127c2a88df9059603cc54586c50c523c6201acf0b006a2b847eb89a2806b3c2c7c787ff0f821fd43d387f70f621e7c34883bd0dfa353c2618ed902420fac6fc8361134e06cc185831f006a14444cf8da7082e05ec09e8b78806b0e0476c83eb10961c441368241006a08cc3778583029a26940c9845682ab2a045658acd1fae130c34f899c827700540248f8f0ffe1f043fa87a70ffa1f2c3fb874f1f92188420285411cda28d45268a47113a3c2c6fc8cff0cf205544be8a51167604ec0fb89271e1e15ec20d864f082e0b342bb85510a1212f436240a7931604a453840498092029c037867b002a1a4c18691dd02421fdc3a78fc7044a3c2c0df8c0b045e0d6c02480a700de19ec00a86930fee1d3c7e38225061a477409081bf099f302c4bb435b9be6288a117c049045e01ba0dfc98b1fae252453840a78cf6012400a84cf0d2620043b987f70e2a01bc48e8225014e3c0c59d838b05de0e041618097014a0d6c0c1919d0bfa199c82440a78092029c037822f139a14d400a867b0d261fdc3cf891d044a06fa267c04900de029c117830d0cf600544db86c7161506fe0df89d4814f012433d8015014e1a4c3fb88010e9e1dcc267806e837f130c37a8ed8826b2524202892b04660062053c0491626012433d80150d26029c09a8b0b098618aa09ac135037e16ec03746f58dea0fac2bc859c8e5b18847e447258af6189c48546efa1323a640c1846b1da20acc24841558bf6090438885851eba0552306c9c71396105c4dd44cd809e419416140498cf6012400a869310021dcc3fa8ea30ddd0cb609a838123c61d2c1ec420b8a6e26420b7c7d908c5048e1c0874a809305bc7858015099a0f8c33d86930fea1e9c3fe87cb0fee1e7c0248a9515222a4c3a28ed8809319ec34987f50f4e1ff43e587f70e9e19b48af8fc70fba089402486211d020cb46f9812315f22c144808b090af6105c105860c865b26b44d889af065a26d2266c0150cf61a4c3fe87cb045e2a5454884051bf22a6439989ee845f0054106c67b0d261cb43fb420b8b66133411f9141041a1c94117416f9e1619ec00a86910bf61a4c3fb8e1f048225440b786670b0a08945d48a9904160d8465389ee8e970c6c143837b10ca04fa3a2c3eb065a37e454c469f814e1a7a3a1c2310b390b7e1fc82de8e6b3af401547338af608fc20b85b28e5b1d3c391cfc70712457a388c5fb02dd1bae310821a865b130c33d832c8c53105c5bc432d8af606cc20b85b3065a2de22d7c6211f69106e2bd8629083616ba1c4c225024225220a6c31d029907a61d181e8837f0e240df40bf8cfe02fa0f3c0e903cd172e2c485ca8a8b0e042a244ad87b612b2169c58305a513e604484f8868b135c1a242718a5e09c234fc5351cad18fe3388a368c5714d471143af80ca3d5a0a3c537075d03ae0758146820314bc080421b8a6a1a520e5c2cd043504b62f8812c81df03bc670400d839600322a1c54311151836338860c8a7f3edc29f45ed92ba18fa2f2cfb70c55175e3cf872282bf19840af45cf8a7226c227dcf5f21fe404416044e78242156a26fc5350a6e272a259c30d073d117e2eb82ab10c911060158528837b19ec0de433f8a963fca00acf0b067e00542f1864d1aae19142598440822f016408b444182de0ffc7bb8490887314d429b89a0884b422c2e743fb8a163c1a19fce1f0029087e1fe9069216e087a09dcadd0c42292200ac7431e1604ec00a833e873f14e409488a482773c2c00a813b002a40f400a80070bd61794502867b0d2e1fdc3a78df312e90d46531822b142d0cfe09d903d0dd63d1c2124015802a)) (q (ReplayFast.packedGroup 6 0xa741d842f99e16277c05881f7163507fe51880b116363c2c4ef8a7d03fe07dc7ce41ff94fa2b141158f0b12c21dac3b4874f1cee302c193830b15ea04841a180f316a6101400c8591015a00b40da8b570cc244420accb8d05f2186a058c159214a0c5c56281ff13be02c457a86810716189435a88190e9e2d8418341ff83fe056471880b115ea2b14199862502b20c5c340838b06060c3435a88190e9e0c9411291c0866742940ac431782b215340f78ac5070a07fc3578b610a7a2d1c3c0879916ad0c1e6f98b4685d717ec906415996c22b145a38f0b13be29f40588af5061a2d4c0ac80d08583158c63d42a383060b020acc22b146102c61ac80b1018a42548a5873304da0e6c1a68a3102ba05645f2428d8b9a0ef213ecb21154604a44df4273935604a457442639c962fa421f8e4084ab144c2ae42018efa29120ecc20100a106be1cd8359062d03161ac837f0d5e160484a828d051e0c5413989191eaa0e6c80083c3060e07640d780c5073a44a405a8481062d08a62868a14835723a41df81a386862b520c7c6ab0caa1a5207cc58101f200720a5c57f0be21a247358beb01ba0bac2158c5e80c32a8450b818f14c6052c57d8061045219c4595837f22b214b40d18b2f055a17e456b862b120e0c3411f8c0b0e9a3a8c77c875906620e547ff8b1f0a7a0ae42ae8b291c0e1e3c3598deb07aa37ea0d1c14b15f6063c531822b1e1626f40308b2b084e1fdc3a7832716c204a458f418f82962bec0c7874515ad063e0d18b2f02962bec50b80611656109c3fe87cb0bce0c0c48e8725044a063a0d1c14b15f617e4906414b80c22cac0d186250c4e2cb4031845104fa298c0a58b2f1e1626f450b822b084e0bcc3fb88010e7a1d3c3b982a3064e067c7ce414b88a2052c03141a383463c0456b8061045206ac5978f0b000e20a44de86930fee1d3c193812102522c7c00c8367057106ae0d18f01206e2b5a0d1c061045208940d186b51ece20841778773075a0d448e081f71379068e1c5838f15ae09541d482ef044a01840d185f91ae21844315895b0c8e199450b83330a85068e18a8b2f1e16001c4148f8f137a1fdc38a81a307020d420d1c54706ee060c15c81a306ce06ac58f4255871e2b5c0308229206e2cbc7858007167626f20c7c4111659024e1c5868280c317bc55080610d1a15fc48d818f14c616648fa85970466095c1698b750c12042c58f84bf0c7244f408e919f1da20cd404989bd057215745b1418f80c20a4c339406195ae098c31a863d0bde37e4740822500c247d4550825504ae1a245978015123901861318635165a298c3108e811bf201842f7863b0afe246c78589bd07f22dd42ff842b163e14e40c7866b0d121f3c59747e38a02345a2b0c0fb0ac11f86392806e8fbf08cc11880388007000c03d437d8bfe0df22e0d0bd06f911ce2fd84730b3a419432444739d621922124c5f904910cce175883108e6170419981b68fa32d5c579823f145d1f3e00a8fc88a0b466432244ed8bde154220cd0e70cce01021dfc4c30cfa14d42a783bf0e563e0c40c881b103e1e7c3d587c10fe614142b8804b0fe2106427647419d7e3cb4247447987021604228828b1a6e11e42f285ff05da1d023e6c67119751f1e3fb87f50f623a8c2a245bf8b7e44aa37bc437124112a637d8f4d0a0212a443586f68f73143c819425f9b7a38a412f8df68f532f640ed8648895b47bc8ce446389d612b42314641800e3cc2143c6150c81088e14382228e87452c8c98374835b06b441544d78a96135a085d1f5007208cc08541ad835a10fc2228e648b0b16143a144d98cca24c426c4799a1fe3c147af479588fe45da1f0d0410fb210bc1f085248e6f17ec90d807d16021cda3c7c6270c4241da339c68d1bf217bc740825700c219ca138c3eb04e11e2e21b85b48f0f1894108c5811c1102b610880ac8d17014c0b0868a8c130fe420486088f0b0a2c8538147071620847c0478393c204a45a44781968e04a44ef46ff8d9205ba18bc3170d1a1bfa3bfc12914491df6539812913191dee2a7867f1896253c36745a39afa1242223c5a3088d1cae39583be8d070c5485342fb89861a0c17d422184421e723b3c4c30a9e3c523b2c541091d1d468708e0900621d4439781e508e1081e29a82068ebb013c24b474b81b2036c32043e589b20f9220ac4150c320a3c01c474185160e922e7c54b1e1d14862a385208a8b23243a08402813f11fc02085450cca027a2c4c5370b11162e2978537130d162629789a489ef2b8c7eb89a489af153c4e84367926a0d9a111c589044511e62c585ce85d3135c23c42a18d520a82068c53901a1024e04982e8839b073427b474586b20e6c03840b186b202c2378c6250de117463128657121514a64a790fe89031204015439d86fe17441ce83c08123024404a85288633197c18c86328e8318944604317a12a3d548a58dff0699088e18b82228e670dfc1cd83c08dfb08fc63046538252194c65f86928df311ac87146f5853e319a07cc381051603e2377c981149237cc51c46c18d82467236bd06522fe0152363c5e3215200522f9c5f70c95106e2f9841a8d8b048400c46858d0a2bbc3418af48d0b1a143438b52803334ec00c414384b2139c0a1469f8bc6414c00a459b8a6e27820d9cbd70b3606ca054c2ef1afd008601080a886f7) (ReplayFast.packedGroup 6 0x1560068cab008b067c01bcdd5006e374c04b80451b9e01540b88bf300cf352c02ec56b1bad015622a8ebf092101166e9800d1956011424e80551b9a10dc0334055806e00f422d8054806f00346558045177a017401b4073889a3afa02ecdd3177a316c6e68435084a11246ec8f2d0b8616e42fa83d70a2213a4039866a809b12d43654037867a038c763400d9baa374c04e8435007a059c0b581571a962ef467980371b9e11342298dcd1bb2245c01286d10db21b543ba87490ad6375c0268d29001a370c430880d1b960bf42e98dda809b12d460a81e519463742006c9170da61ddc36886fb004a010c6e781c700ca03c401e8b5b011204240d88f510d0e020400687c31bae128424d8ddb1ba2174c2e483df1b960cac06186bd040a00e402e804d1b15030e1e783d11f85020648b86d10df63d44021803d058a02046e5856b1bae12d43814081807a0e341688823032e066c63482af109d00de04e83ff006d00266ec840d177a3dc436a833d00f60204634800910c221a43f2845705c2003a01bc15719e6059c6a58dd302d62ef40f385011bae127420680f1013a2d6c6e684650086245c1e5906b0bc61b4436986d50df6030c6948037182a123a061c1e709fe140c0e3806501e202240848f510d7a0c4c2be87eb0fb61d6c17b8330813b375404e81671a9502766ea816b177a030c6e68dd3013a37346e989170db61e6c07489211b9e3afc0af40c39baa030c0b38d4b02ae33cc0b58bbd0192373c6e981e70a02375c28885f91f32023c25c90d51aad03260618f0b110e3cb42bf913d0d123bea061cdd50a16374c2788dcd013a13840b58bbd0086245c36987770b8a0fbc6e783cd1d7e374204ec44502d62ef204dc5dd0c95019e07388730135017e0ae8cf2808f128424f8ddb0c3e375a01ec72f1bae00f41218d4a807b1cbc6eb80cb018e03242ea80ff18d2370c0238cab00be1c2c01e81651a5207440ce8107030900f602f86e1018e032406585d518d203ec5de803d01c2027202fc0c70192032c2ea8c6901f605845de4047818e032406585d518d203ec5de803d01fe03d43978dd701de198c33480671ba6030c088811b1a52074402f80fd042a0a541e4820710c208d42ca82931b9a011c37283f0840f03bc06380c901961754634808701f62ef401e80ff1b86374c3978dd7093e019c1d982cb058e372c1b68dc081fb031c06480cb0baa31a407d8bbd007a03fc6e1806701c22f446c5833b05363e9c369405f81fe370c06380c90196175463480fb177a019c6e9805d00be2f446c58dcd06760a6c7d2804681eb1cbc07786692342374c3978dd701ea081c63440f581de0dbc6e583731b821cbc6eb81d71ba6127c07080f51b8603f45de806502c2336a07ac0ef06e637041b78dcb05a21cbc6eb81d71ba60a5c07a8dd30e5e375c24f80e100ca45e2121c56b1ba5081e07b82a282cb03bc33386630cd20a5c28a8dc081df1cbc077415f8d4a3742077cdd30196031c0648dd7093e15ac6a58dd501f6175407f8bbd18d2370c0b28dcf01de114c2df843102be3b12077c0671ba603847e280ee82cb375c0b28dd1018e03240658dd30ad6352c2ea8c69010e03ec5de806501fe370c033820705260a6c14b8d8b1b82090c6ed85550395081e06380c90196374c2b58d4b0baa31a407d8bbd093e019c07088730e7505966e9856b1a9603fc6e180c70192032c2ea8c6901f62ef424f806707a6081c39d86e10dba3dc43ba81650a9211b2103cdd300ce0384064829305360a5c6c58dc12146180444c416180ce1b5419e40ef86aa0cea033cdd51ba6032c07780671bb2110c0b0406781de10d42df80ef0196376c0338161a0fe3732033c0671bae374c22280f585522ef2033cdd3094203bc21a80e117e63afc6e68dd1088a02345de817101fa03d40b08d4b1b8631a46798207059a019c0e3872881df374c07084251b9e03f407a80fb00d6127421e8dc318d2352c6ec8087040e1b7c0778ddb059a0c1a077c0fd1b8601ac6e9849d01f6352c07a8c69010e081c36e80ef1b961dd436f82f91bae094c6e8834b0a262e32129c0fd1b8603ec6a580f518d2021c0778dcb01c2094c6e082c7060f1ba40e3816119e50be66e982a981f60a8e2b58d4a84a718541b68c410b6e4652103cc0f02d632aa013cf0b004d07fe0039088804f0d3c01341e3844a1b1a013c02708720f8c1c78253061a078c305893d03fd078e29686ae804f14b4357825303fe078c26f860b040e1fdc013420783c6137c305820704560bcc354873d0e9e0aa473b832706220a8c4008027884e40dc01342a38ee63e7429a8cd8840f0dfc1f141e383c607fe1c0820683c70a4c058ce1f0ce502a615181ff1e162b143c080b11636277c0fb81e3168e14e41c08a310152089411983270eaa1d3c38d876b19fa0f9c1d883ad012e060c177838b057e467c8ce85fd22960d843338023193232ac120842904ca2dc2054c1ff1e162b143c080b11636277c0fb81e3168e14e41c080a90f4a1f147af84e510f62d5c26085470e8d02a60fb87730e3a0ec40548cfc8547078c0ff8b471e16277c0588b1b12c20a2c04f8b570a96064457a8315028e439c3db82a283ff39b40f1cf0b13be14dc0ff405780ae078a0ffcac514fa02c458d8f0b13be07fc3c082f9035318fc0d487170e3615a47768771064e)))) (q (q (q (ReplayFast.packedGroup 6 0x11e2084c595091a0b6a026c5f5009a3a02083c2d3021504160038f8e81eb150409a40ef8be23bd46fc812d089a0f5c0a58cac81db16ec87640e380061cd2070c5812435037e001855c81b3117c32340cfa3661662064c6210f9d02562ca81550fbd024618a86c080bf2b945108aaf181629ba02dcae1143a2aac6058a6a80af09cc547403f831a05cc099403d8c4e19f47b340298b061672012c67d0f1d00260548a2b082e286a001cce30a7a002478590850d5e0d9c4a88003012200ac220852521060da433085950052095c07640038a7a002478586af0006420c2ca8fe70c99000e2a3853d0012338c785915906ce3cac04a8477049a00fc2f785f900061cbc2b2821700ad000e01a8ba3004a0d84054803d047e000a01fc03f1a16170202bc70f1c2100fe10980e280130d9c29e8f0b1d02338c004803f005603b201fce810a4603ba01ec03515a62bdc5478a53135619c417981f70b5e2db2012c035146627ac4fe8a130c4200fa004c53d22b200f401a87111e163a0422080c906c202a402b80750012199432f858300be08ec70e8021004a037c2c78a331436189c71a40099d0214f48ac80350882032405483610e221664876859d07d60fe42048e1d00b6036406f80091d36096c09580cf06f9037e130855881b30fac5048a3312f227f4512857b061a14e417d8a2a80b7076c321802119f228244bc89fd0966289202bce81007a14f48ac80350882032405483610d5e1c4467180571fda0b7c11c8e1d0f5203642ce84090ac2016c02a8c0706fa34ac23b8ffa81b3456402f858f0eba0152064c53d22b235c402f8f9880af14f42209159007a00d43888f0b1d020d84054805707c2036429e9159007a0d843888e810192166436b859c81b32e745c78b6517be066c03940c98e223a0429e894d22b200d405486650cbe017c11d8021004a163c24b40579d0214f48ac803501523c2c67186c900ae2e3a02fcc071799015e6718f0b0d922e7429e87111d020f845ef80730332015c5b8403d8a7a3c2c7408ce301da037c20482df0a7a3fb406c831506521abc8ac87111d02338c23b802b115e093424485471882355c12485e30b1e1b5c335805f07160d8c01e833906921c3c324802101c2417407a80c911a234946a18c6305ca33b2064c26120b6032416b826281eb2f7c5c08b8f17c60b3c24e81cc80bf0df47fd86490e5e017a06fc2df0a7a3fb43578e812106167424b84770056093432f81e918021c3c06f8bcd1fb2384206cce8119c6036407a40fd9aa215b412340fb83ee295a07acf0b1d02338c077c53d01d903668a5812f005609346208e1107420362076c49318020702073c5390ca5038e1488fa919e903661a381ce8193422450d40c38cfe153c261866f189616f479d880920ee1b3c0e480f10f5a128416c88e10a0d02d60fc88ff23a9027626287c6813719e4202869f0c5a02062358ee280f73ec40314077847e0082039c9d7082e2712033cca9196209845bd405fa35e3d242f0405d8cee04ec2d84055a41e2fa2020c48700810136169814a808f17bc90640458ce201da01fc9790ce2100201bc4b708c10096293813c804300dc5de8009086a0034655803f1ba603b403d86db0f36000c0af40099ba6000c6e880091b9a00dc5de89170da21b4c3ba8025102e152c6eb40099baa00841eb842b1c4a3cb40048d4b02ba008425a8dd7006e2ef46e980ed1bb612640068cab007e000c6e8808d19e607540228dc3059a0ebc430859517a101166ed8021096a375c0048d4b008a1ac46e54045877229743144021804200de00480371a9500f625c913a80432ef4212800d195600fc0018dd11b9e128c6e980ed10fd00261218dd51bae0084004803d00aa10940278c68807b375c0018dd10042373c25183d3007a1e5c6e980f10d4900f63c680031ba2095423640258f1a095440b4009808a10d40018dd10042373c1e984a300d60034655803d08b611646e98bbd1bb203c401f807b004a0024368870b1e9a107c22b85d31b96072466d8dc108e207948088d28808b00846e684351b9e000c6e88dd301e2003465586f700960f4c85f402183de000c6e88bf31b9a374c0788021086a11545de8883122d008625a842b001a2fcc0018491068a1444247853d1d9a1ee2001c00d1956011c6a58003008a31a2001cdd3008e352c02e80031b9e011c6a58dd5001a32ac75f8021086a11546948bbd04aa061a010c1e50099000e0238d4b1ba6000c6e680731a5202240e280810136019c02f8095007a0b1406f81eb1b960b6416882cb1bb6370c30a82af00420a4204dc00d008e01cc24581ba810310dc24e806b220901ce02f806703ca1b2a033cdd3008e019a02fcdd3008e352c258805c808f000c6e68dd5012a00f46e98037177a019407689170da21c1c02f80731b9e12bc1ef804701be02d402881c303ba375c6948dcb093e119c16c82d11bb618540c485130909011e04a8dd51ba600dc0398dcf095e1f6475f845302ba33cc0018dcd177a245c36a80d91ba62ef40768065007a02046e581d323fa011c2f08cdb1b810206176809a80e7000c6e68037177a245c36d879b01da000c37b8dcc80bf0034655810500bd00de0b88dd4800737540068cab091231a40398dcf1ba600dc073819f033a352c6948171177a109400186d102ba33cc254827f1bad) (ReplayFast.packedGroup 6 0x2ac136864a815f02340458d6c8157001400a808d01163b540578e0c802302ac008800500ff109c2798df907fe01fa055c003000a02244469099111101fe0028675020a001434984270bc600542a884f2802301fc0ac8f0b00060dfc7ff87f700221ec43a787150166059c752800522b21ff43e587f70fa602340458e8101f21b1c16d84f3091a42942ce86250af2184c0764011a2b20dfc3d8874f0e2a3c2c008858100063ffc05981671f8e08942ce90a9091a121c8da8617207e13e431b83710c8607648dd4011a2b20014785812f00221c7c00a837f0f621c54044808d010e000c7ff80b30156320463685ef09e6059c11f81ab1071059e044808710920d9447640ab891a358c1808cb8802302ac008808d010e022c63886c9179612347058e05088a474a097c12f01c50566785812d800606ba059c089011a02ca076c90b112502de44d88a706ca3c2c42040b3918e423c467407f80fe3c2c426407f800a22f403f8003121202cc4808541016e243c08287f7080a16043a78cff0f8d02de076889f117a02dc00189090a66001403f80070c4204b2076c8bd000624240598e6d120102de11288bd000a3f5c079890080ff22f4002803511ca16047eb80ed1201001603f800502b207042fc8150800b001403f88bd02ce239405b889f03621c5a03fc0b70376226c03f80b70376427438b87a10382071444e8f13114e356c45441c5816e06ec03f909d0e2e3bb40e08fc71be6089414c88a6837701fc84e81bb02ce21c438b8eed038a08947e3886c838b1c5c77681bb02ce21c403f81c110da37cc14c8884837701fc044808701160bcc0e281bb054a1aa40d2871b0ee23e720e2c1f700fd06ee39f876f1f39059e81b81c080ff0704785807f206e212203fcf0b108a001442680b7108220e4186808701160bcc115807e8167022404680870165056678580050112021c42688bd06ca240205bcce303823c2c002808b02ce213442c83810a9606ec4248315038a218c14590a702b202da0e2c0051e162134671885903762124044808d18ba1ed43eb81c1011635b47f884f282cf338c0e08089011a022c0e2909d0e321c4c3eb8ef918ba059c4a98d6d009a13ca0b3cce3011202340e2909d0e263be462e88cf0e361dc40fb83811ffe24cc094902502ce23ca0e2c38119c60014044808d010e22f44848c5d0f6e1c741b28fff1201070600289131e16219c044909d0e263be400189571f42252a0ddc38f0112023462e8f8b18f506c67768c0b10e902de1ae8e028167423c3d78364800b000c002894b000600140d8808d0112255c5b0893b211e1ec43de87b70e3a1ecc3d587a1098a14bc1d380ab002202dc0598087222e19fc6ba8ed91b321c0405f8925086e237c1b281fb0e423dc47b2841f0fe216a417141b1800600144ab8549129500160d888cf026a1434499850f123e25041af8087011615742a78283103e3e041c5837f055a3c2c1e083c305ba23cc42c815d045e04a40028cb4836304d4286850f06be022404381b10f6e1c740dd81c1125a0d94785885683830d7c09a850d03620dfc3d887bd004e022429490d0837706c43d987ab1196230c463854923a2435427941b1811202348478e99125906ae1b2888482af3e3c2a787f50f4e365484482d9017e055c8ad81a3881e1e420cfd09d108906764e28adf03222c0a0c7c0390bfe23d20c4ca1303ee25e20c3c21f0aea17dc37f40fb81f6260a0b8c0070d2505ae33d8eed0ff23f1c0f1869282cf024c1d6414d8d121a74315814c82cb19e434987ff0f8243cc6ca854f048a18c431791050add05862c08250805f00bc026c139206e0132017c5f9205214342fc802f02ca19c433f854f004e42bc3cf816102ce130c76c83eb0b2e15e432f85830fd61a8c89a8505061a05d409d8a052346110c1da416794020e3c50641618bf219fc2a786b7103e1914326862505de059c141816082cf3d9c506416593da27bc28689f304de0586287813a805f04e415685f9027601342a7867f005e27e420b835f0a1a1a8c01389f30cbe0a02017c6710cfe153c156804d0bf20d7c28686a3241a009c330865f215e165c2cc80cf0e9e1e7c3d883eb1f6208d48428ed9005e017c4f3878f144607b43a8846b1d32287a0afc43322bd055e33c862c82ab031452140f5a2e603d20a8d1730685052e33a8684827b1174266413b9e1604ac09d903713fd04ee030896d0276093c505413b80c225b44f8813b142a04a429c887910fa19fc2a784c312461fcc3ce879f1d461e9c3de86b30a0e15c42b7875705b2071c709413b827604ac2708228827704ac09ac35f0bf21a9a096c66d031d04ae09589f1143604d40968f8f0ffe1f042a08a0b2206054209aca1b142a3f5c785896c825b001c4ff85bb0d8d04ae4f88a1b1e1625b47eb8b611429049609585e30bf23c2c56f899f1f1e3f5c3fb87f515aa1d3c3d88ea301e608942c8859506420c9c092865b02422b642a28018825704ac096804d00c2153c56d89070c5604ec56e808f026a32ca09dc627035504d631281aa825b2b244ff8adf1e160d8433a8035133e42a42a881f715b62e8c2f38021167635a4132842917cd04ae474812b15be3c2c4cf8fd7034504ae1af8f950d46018456a80270cbe42bc2eb8596823713bc088c2ab0c9903663148381028a478c06c410b926a)) (q (ReplayFast.packedGroup 6 0x2542d6403d808e3c2c1c0800d0b3a03e42c180e30cbe19942f78585041e17e468c80030bf6178c0488ee30922025c02780a50c660154013838b0702113c0c18371057a0bbc05580a9007a019c2a3867d0d6e206441087150ee6069c1d5891481573e3c3fb87150f3e0ac402680ab034e3d7c4d940ab809a1904797812901f9019e013803d0156042403381f71229019e0d380670e363c5c8a64109834a1c5c38d87a10ee20eb402689151ebe2c62055c189144a28bc046879880ab00342ce83811a3203e42c180e3000617bc2c2820f1e16124405285fb009e199c09f8319055e05b43248727015500361c080a31a3203e40018f0b0bf617e42f780470b1e0fe42028409027a17fc0288109024612ac0898cef021a1d0c1bb800d07ea02540bf400d86ee048401a8361214218a4054800d0e9641643e8855900aa09840c48799144904260238f0b0702028c68c840907f217fc028813d000617ec2fc81091bfe02540bc4109808e3c2c1c080a31a3210241fc85ff00a204f42fd85f91da20ddc0c7828502120d842098176821302548b7405187021a6c39c8051040612b41d1837681470c1405140fd9a7a26da01ec0a9137200f44f040ab831a04ec13591710c910256079851080e302a411f8ad303ee26aa023c745241a011c852406d945e02ac4fb4047870a1abc08482eb0606011c2f7809500da0bac03881390606011c2f78095229603f48958303074e0a4c0df818d036600fc034816311ba0b242a6819306e22e3425d81ad094a059a038c1390606011c2f7809505d60e1403883c706e245641b68419028a12dc08481330852013c16d41398bf217bc175813b008e452c07e830302723fec8ac810902820acc2d141418572157435c851104bd04e61458046812b0b9c6be8286808f0bac02383030c9244ac07e8303241a0e1415f8649008e1abc245903f0e963c2c09c81950372316404a8ed082730c0c9068385057e192407e80470d5e122c81f874b0372164478585f9063a3b4475090b4824b049454140fd870a3bf2068c06f148218843e785371e16265a064c0c9055a2bac1bf8ab71ffe3c2c9138b3913a62d2c094815e819302a406480d115d6052c55b91610e45034606480a901fa0cfc0ff838b06b201c406840fd8282034653b80d1156d032655b80c90151034678580c9080a1a7c068820d15d503460648541080a274c33881050fee1d3c2d78cff16a2160401687c71695032659c8f0b1fae274a047c30d011e03444ba898905061d54605408f94de017c51088270e9e02a42fc90ae809b28340018b07011e2c3407e80c90b02295c0268b09084e1fdc3e3874f0cb639dc54940c981fa295c0478b0d004e032458540fd81fa023c586804d161228342f39089071620a437882d481fb153c582408f941a023c81b8aca811f0134584808f0bd204e457c408f8bf20ca40268b09141a241c11f8b050a9e03f46fd8b0b085a023a026c0030bde387c5838af9141a152c02685110aba2c342f58e9081170d8404541cd805e280a0e5c02f13e9071e0178a1c838b3ac4191859e82b7056c0c641c19316039c53840b18afe1a3418a866b038a02c442d81c109b1071670f86730afe1a3418a866b0982387c08287f70f3e001c3488d3710b6070425f85ef1bf2009c28883eb0aba138c59b8e90838308c411140798aba1a44288802700c20ae466e807904f9059608290f10fed001600281648187001406140eb800a03aa009c005002506ee00281ca8363001444b41ab800a3d2a0cfc0051ec5030600280c082e300143744167800a3d82045c08b0151056e0b68132820304045794159825210cc1924147944e0bcc58740f5846e2c62076ca6d130e04a421140b793b63f5c5a040b38d8a0c9a055ca1f1fae25ca04fc615092102363bf89fc81172bbc03b8a2a8113394c2d38e3c80bb429c145838b028e07f2008cf8f0fea3a8c3fb87b10f3e021c008805c810f154c3178828810b14dc0f885550ae101fe034806504f101760028f7300ba2ab42a284d109a61afa02ec00509c613242638f4a80233e3c3fa8ea30fee1e7c11e863100ba232432b84e31559001600280110fee041403f887100221fdc74e800480ff001400887f700fd0046042871500223c2c0cf4085813e101404f874f00220214112832702420c8432d80b30e7a021c045855b1e1602244569189111902263d8873d01120234043808b0a3a1aa429982a71081021604f80ab010a101c00e4085813e02ac042847d07ee1d92042c09f129202dc04280ab051e0f6205bc0ab010a252407680b70612043c1c190ec81db02ac0428089011a022c696861d021e0e0a05bc0ab09120072059c09f0e9e02ac057c0f9044a0c9c09080f4813f1c54008809f1e164274429409f815e1ec438a8089011a021c847809f01660d947578858813f02ac042809e815f1c540448087016e1cf40088087011602bc463918b110902be04680890f62423c38a80111e16000c84e8858815702ac0448011000a0e9c01a81050fee1ec4046800318ba254a055c005002a02ac1db87d48157001400883a7006a02bc2798089011a02ac32886570cb205c43fb874f0f6247a47408027044a14741908003119d02ae05784f3011a022c3098625000a00441d380350d1a02142bf8e810bde37e40ad80cf0bb2172c5b58609097e) (ReplayFast.packedGroup 6 0x7c00b4021898a152c13880e4803f017400f81050fee1d3c0108f0b004604ec11583271e16000c02e81050fee1d3c09d8e770cb6160403c87c7137d01e602e81050fee1d3c09d8e770cb616040628079020a1ffc3e080610572026c7878afc80f31f1c13e4023932222fc08288010ee61ffc3e087f51d46001c062800315222a8c0fb88c9230a0ec42b983930375008602e801f000e3c2c0108a391322011c54881f701264612010cf0b00ba007c01089810a6e031452a81f300c10086006801f0b02017408287f70e9e1664112832106160c9c0908f0b015e0e040018078803f01747858125003e008401180771471008600f80211522011c51c402180ba160404490ed044a007c092891d00ee178c09d85510041022600f812500ba3c2c044808b044a42a40068a3913023f5c530408b80ba0d4c0238c4f1521022600f812500ba3c2c045802382d61db403b8022803f007c044408b8816017200fc05d003e049433d85810bc604ec34987f70e9e302c54f809d00062a8a044c05d003e0a4c092858101062a7c3ca8e9d013a2a8a041c5810b76166200fc1250b0243b4112801f04a2178c48e8b611521007e8768225024a47a412885e3123a04ec00f8aa4810308ac095405d810601741cd8153010604b402ecb031e1627140408083062a000c598801701a644cc2a5805c810329a45818f0b138a07dc0018b31155204ec1158f9d0ed61d3c3d88e77064e196c094840301022c9a041cadf00062cc403b8a6901062aa418680890d02152c09d8e770e9a3a8c77c8b610d662c9c31286f91c0d02265548a6900062cc42978b350c420114095408380062cc4785854b033901de023810b002d01c6769832080ab0c6c28f401b8a92006c2de81990c0d01465aa87831a89010e037862113c6010600a806f01a2108451a403d8c4239dc03740378cf619dc81d81bd01ce269a017c06f0c4225ea011ca4901422602010c5e70bd6299200fc4951f3e109a007c0df006e04d4017815d055a17e48848f95003e3e441af86a30cbe35c4842859705a63ab444380230602003c112800301de10bc4838021108e135c04480c91382265c04789a6805f00dc2fc8f95003e3e441af86a30cbe35c484285971d5a221c00182ad01de241c01181c5026a05dc82e802e806f17e48148023003e46bc2fc80ef1aae17e4011801f01ae3d2489890a9010642147d88795017500be0a6831f0249008e2fc864c803f42e400f8581002d007e00685970082005e06f8381001a011c00f85990b2e00bc00b802304ae198c344868d006e0f5c2158e2501ba192c15583a4806f0d8401080350702478c11285db0c4a18ec22f8037007a21841338429169900f650489fd1e02284a01bce53000646b2011c01f001a008c1698381001a033c2cc81110bc9008e0238023001a007c06785990c5244ec16980372262192a01bc0cd0bfe0362011c02f001a007c2cb8599062a00dc01e8b0107b60f746c1834106723c2c288802302f500f61d1831510b6003406785990702011c3ef803d1da2062c08e8115021e0fd40218305232a0adc15f403d801a04442cc4037862a003400f811b0b31005e006838123ea005c12c83150e85005e00680cf0b2e0e048fa8017223a1f9c1ba85e507ae06da00bc00d0b32005c2cb91f510b60c54346904d03c2197489e811d023202e47a990d502f900be120801f801a199c01b84ef02221c447578667006e13bc142857f0b06197c3328381001a011c0e78051003e1abc81b86a30d420444286817502e6167c24682c301aa0bbc01781cd039600f40e38dc512e1014602380350006024200fc0470702478c00691f5003e02a421783810a7e17b41ab91ad06c2022c822819c803f007c083403d805e283a01bd0b91e1614f4023803d0c520e0433391e3001a014432280370e21014601e800d008e18a481490b90dc60034322865f0afe199406e81cf01b6011c0658203001a18a433383810c9a071419b828d027e04ec15c81110b4100de25b80dd0afe160c32f91430b26119401b81750d1500f62bf800d1aad00ae66e8d85190e41d468a400d807a00ac006859500a20aac159809f0c910146015800d0b22186481f864318a500f600685950d5a0aec24b402b807a01c408287f70e9e3c2c0068595044a17ec2fc85ef008e0e04001831500560154376805100ee3ffc28840778aba01dc55a832702420c548aa833722de353203bcc111d1239bc6c280e9079a474c2228e8a80e300f4785800d0b2a08c42fd85f90bde011c1c08003062a3ffc3a1802b0a2201542ae91ad0dda01446c28c111bee06241328e2905fe3e5c248403d808e042c01e830b00060e0400685ef174617e4023836100423c2c112803501521f440338fff00e201dc4d5815915d101c64bc81591449019e547823f13f900f60018381001a17bc5d185f9008e0d840108f0b0b2a08cc2fd91e308f200d40338fff005600f48508dff19de010c02ac30522fd010e376820302ed00f61c091e3018e036c0e1874b0dda014422f8d6b173a35846b28d59094e010c075402b8006038c015847511d6157a006c0470bde17e4785803d01f200d41c0800d0b0a083c1b0802100ce02a433e80a30b3a199c02885830cca000c2fd8055233a37fc6728d5f065e2bdc313810080cf01c40c44055806a02a431481451022))) (q (q (ReplayFast.packedGroup 6 0x3e3c3fe87cb007615fc029806f1f9218840214053802a3e3c3fe87cb0fee1d3c013805b01ce014c511872d13cd016e00a8fc900b626a426781c080b7188402f8966808314f4019403b806e005c00a803f000a01046fc83eb000600ec7c74041806e005c00a803f1e1619b433a86930fee1ff43e580610b3a089402d806f01a201a403685af1eb60102036cf0b0e4a263a034c9e30b5e25a202dc0150cea1a4c3fb874f0cda016c7e3806d140d016e00a86750d261ff43e5805b0382017c029cfd700a5016e00a86750d261fdc3a780270cda302c193805b1f9204a431089a880c3001401f8037002a19d4349801707d6000c01d405f93121c944be4043802e01bc7ad804280a71ff43e587f70e9e0054336805f00b6014c3f0405b95ce26842d78a4a80a71ff43e587f70e9e005411f8d471816091c053403b8ffe1f043fa8ea30fee1ec43cf874f0ff219b401980e520a2022c0308621007a01bc1868ae6806f01dc01f8f0b00e200b4019807b0bde178c01b86930b02027402d807b0bde01c400e8f2b0b4a00fc785802d006600142f180370d261ffc3e087f51d461ff43e587f70f621d3c2c0802700be23243ab87050f8e43fc3188625086e111432b806321c616cc7d88fb308d601a401d805316d2177c62e405b80f617bc038803f1e1600b401985e3006e1a4c3fa8ea30fee1ec43cf874f0112039431290e308d63a6402d4071807e00140138f0b0b0201ec2f185ef006e1a4c3fe87310ffe1f041f580030fee1e7c01980e50e9e017c33687f920a21ec43fa8ea30116018400880890c4a438c244846b0b2a139c62e87c721fe196c03889930102066c37e4061949628ec4518060802300cc14e822b044e08b403f899321fe02140fa8010811700cc072888113e62804030c0611a8d0226464803280f701ec312867500061a5c01987f51d46232203dc581019e01ec854403f811205442f78e6d0b0243b479585a50b2a19d42f186911e1600142a0802d0eba1a3c04581b509821a4c3fb87b1007e3ecc8f2403f8aba00cc81f846b007e06b4223856709ae06640d0851c811742147958935052a13ac0c640899cda3c2c04485410032213c8f24089806a05442f791950d7502060138a850d9a2a1a036c9e50b5e25aa030c52f0a9631ec464870521fe0e5c1ca8757097a06c406087930e1a404462e85190c0a134423740339e16003c019405582522fc2019c03300aa2c640308033152e26cc7eb804d0b0203848768005044a430462787f70fea2b3c3a787a706422c3c0588f790cb63c5458b406180662a5c4d98fd70106013202ac05513ba2b040fb8061168604a45f88b4e80c3018402a89dd03ee33a4560808101124094579806d14f646b41508cfd22023c3a044c9dd03ee02241d687691d464372044c12101c21604019838b1c1e0c543418673080a06d427e89490cc202b48d3408193ba07dc15a8c4b169d018602a89dd19d200cc15a8b59002e29ec310806080db0c543c28b4e80c346ac07a405580c2160402a803300da03848768005044a43043fb87f50ffe1d3c3d387c1064202bc32d91e9080a1a7c04089d913a2135c78a40818cea14dc0fb8f0f167643cc0a38a7480db018402a80270b021804120800521822cfc3ff88010f821dcc04081f71fae3c0c7878577125e0e4425e80130c463e7403640818b02090400290c10ffe272414189d080c3015401982b5006a04143fb8017025e02043ee8083016e018431089868107005c0978ee281033b8c0134061806600d408287f7056a3f5c2d78ee314d9015615a80331892018401a81050fee1f7400b805480c326540fb806115122ad40c84061820a001c4008773230a0ec41c58683147e0bcc4fb40599bfe1c7c689405580de188451f4033835e00cc02a8b61001e33a40238a7b15e627745a1805d0d0200140948af3061a28bc8af85ab073e08ac3a987550c420fac39887cb0f462d646fc84e520a602a43e886570bc609dc21d85b280ab19d4019800f056a011c02c801500c20c3448e820d1f1e03b411580550fed018600a8589149e171c5784059808e003c5b090c10fee1e7c02c85e309ee0c3448e80ed045601b202cd05301060fac4d2824b15c500ce0078ac1008e28fc5448b61155a19ec02e80610436188403785810d261ff43e587310fee1e7c0028c4913ee13b455e8143047e0dfc8ac803101020074112823504ea09dc02c829f006631aa040c3eb090e138c2e8861680f3414c243917680c300142f589f680bb17ec38882411c3e0ffc1698581022e047a02ac97313d216bc51640339f1e1fd43ac87fd0f9619d4222843b1dbe16d42d986b104d100c62c68033051e0c6c02a803118a1008e25b902e803f03fc1014005801e00140308f0b00ba007c00a8005004e008c00c91731256048426c869900f223c2011c01f000a009c02e8023020a1fdc3a780891e16086400c812101020c9a044c00500c3009c105852f080a296c5514023803e001402e8015024a19ec34987f70e9e3c2c013820b0c060062002c05d003e008c00a866d011204143fb8f0b0e9e1f7404586211302228451c8fd714c247a40b4800500c1022e0378a6713863f5c09d8b25045602ca044c05d003e005478581250cf61a5434987f70e9e0224310806f181604aa044ca390dde3f1c8af838914c101e611280948047) (ReplayFast.packedGroup 6 0x1763b5805c800b1114002405b882e0012019c52b0065013e23f80328087120c019403189b600ca016c4dd006500ae29a80c2803714bc00d400d802e3c2c01a80010b02011c006806504a200ac69884008003013c02181970d52000423f8211005a3b8c31283eb00e21cac02f400180b6013c01586a9030201bc2b881ef0ade01a42f780850cfa178c0028043032e00cc5b0915906fe031402f803100c6097400080790c4a190c35983c510360e2c3e4878b058101e62f78181000a16048718473115e121c0df406f80b601a42f780850cfa013c01587bd0f761ec475186b30c4a0844871803308d62d84703805e80d3016c023804f00f2456202dc04300ca016c01b802b03ee3c3c3e0877100bb3e74017405b80ca013c01580430322018c0088682809f002c3108017006d010e78580348057153c0384003800601ea00fc06b03ee0142008ce6d1d5e005c0c08003003e0e0400880470526003400b82d3207e42a449a810b08a2414c3ef83291982053c5c684890a2201fc015401f8516005a008c1dd0022011c757801e802307740238eaf040603dc23d80168017002c736804280173c2c034800b00ba013c021801103ee01bc36281a88087010c00b804f00de3c2c005805d00b614c4034808100cf07dc0d440018002019a02bc00100ad022e000808c81130004100400980020022039c00100e5021e0008272810b0004054408380020dea040c0010f0501fe00091ac80fb000448a407b800233a203ac00115dd01c60008aba80db00044bc406b80022632034c00113c101960008a9c80c70004547405f80022aca02ec0011639016e0008b4880b300045744053800229ca028c00114bd013e0008a7e80970004529403f800229e201ec001145500de0008a44806b00044cd402f800227f2014c0011411007600089d6802b000451240138002273a005cf0b00022d845a4806f00a2000457b874500150046000859a80173c2c017806f00023c2c5b08b490f062bdc001815f0065001e1fc802880033c2c00585810482001c0068007008e000400285eb0016058400a8f8f10021dcc3ff87c10fee1e7c0138935000e041c081858120a6193c1f58691007e19d4288804d1cfe393c3068361043a07dc59d8f031e1e345c2bb82f505e2075c24f87e3033d001e003800b0026005400085811f1e1fdc3fe87ff0f3e1cc43e08037003a43b41f58027006a3f2401e803f15562abc00887870de500fe07284e3006613043a84035801600dc0a4801d0b0243b40138005002a193c00386911f1e1ff439880011f9200f404a835b00ea013c01a403d8026002c01b81490b0200148768007002a3e3c3fa87a7148228ec3b38a3c806f004c02e80050016160484280071f1e1fd475189350c02000c0198157013a23243128063082a2aac7d9805e806b1bd413d40138016004c01b8581000600cc000822b020a1fdc3a783210cb61f1c00540138026002c06280348027001c00585810c02090400280371f1e1fdc3fa87ff0f623a8c3d387c100261014016805a802700547c788010ee61ffc3e0800b0c020004013803d14de260c52b88a301f619dc7878f0316763f242bb839105ea004c311403d802a3e3c40087730ffe1f0400586011fae26244bf883d1f92021c05a80530d860e441c98170802b002c2c38e810bde215406780d31f61002e00a800b008e00d67568036805f42547aa839b0006016200acf0b025a002e785803f0002019400b86a9006a041440087730ffe1f043fa8ea30fee1e7c3a7801500ba000c002803301ca3d7c1f5804b07da37e4005802f024e01a4310803d136e217c18780b5206a077c1c88393035501a64c58ef71311019600b8f0b007e00d408287ff0f82000c0418033009a173c4c18621139900fe01a8165006a04143fc866d004e4144010c0330046135487a84050a761d7401f40018002338c00080170066152c9188450801743043ff87c10fee1ec43cf86e68003010c005854b0a5e00048608705102a02643fb87ff09420b643d887c121fe03c40e4802108d6145c28d84d3030a1c340608f0b106900867718f0b12dd002e2a580010cea3884860809908d61fdc312879f0f62438c010801512ee1bac4b34001832e000402e80048003065c0038f8f0ffe1f043fa8ea30ffa1e243fb87b10f3e14dc0ef8085006e000c19480330a961c146f788c91e1e12f416c83990ec21d7c3b187790e12030427d80650002002c03583f30895001e003803780ba00da030c42f1d7e231202fc5411cb9014e08287f51d46001c3208f1d1bde1894029405b8b1600cc02d8f1d10520b6402f89851e1e296202fc4cb017e3c540d18e9680b7152c01940538a4200ca024c671100d010e00180328033003c0248541162a010c01b81050fee1d3c54a8f0b01e610140a882250b220c9c67f81210032156c3e3803280932a5478589b1162a01340248f4680873c2c4d88a95162a241439b8fd70099008e1fe85410a163e3403e813109ea04dc33086650cd2014c5bf83e50aea123c011861505121b246d285f302dd008e029857500fa04dc28582e90a820ff427a813107f63e341f480430d92118c011846880a7010c1fe8f8d0a1615040c340438a160ff42a084f50cd20ba403e83fb065900fe20280051dc63afc0ad403b8836142201bc03f004e3c2c01b8015002e)) (q (ReplayFast.packedGroup 4 0x1c0138d3100020dfc3bd8070800f009c00a8013008e000400f822b005e3c2c0449067000d007e7858013008e00540138d3100021fa43ee87ef0f9a3bb440c87d70112302c73b837f010e0c2c062815500161a340254015802a00f426180131a62000401382090ef60e1c03140139e16004c0268d310002000c03e88090f461fcc00c40139e1634c40008011002600b400f80031a6200043ee88190055007e044801f17e200fa015c00300620074790802a805b00d401b8fb503ee0172009c011000634c4029801300021f743b581f71f3a0052003c02b007d0006003800b0c423c2c016804722b2014c01f806b0082153c000808907761fcc3028220805b3c2c003800b0c420044029803f00d6007c02a8000800f06042888f0b0022001c030802d007200cc33984ec80670004042808300b601cc0198129018a057c03a402d8b02013c30e828f008224d4357836b0086102401640398a96095473e40338d5200fc00e8019006304a4033402d806200cc0168038802f419c03a401180ee004434180168097183c04240298006015c02c86af008213146bc802880870104027848e80530c9c025822b0051001e7958006806300c4021803280c7022c036402f80be014c1158014801b00bc006803700ca3c2c01a81f71f3a1dc43e080bd00e1) (q (ReplayFast.packedGroup 3 0x12004c009001b008400040098002003420280230a82004c310800b23d23c2c12a854b010a1d74002807300120bcc0fb83b1083a1dc2002c001080a008c0b0803b1cca300c0028e788027000401f867f0aae008c8f48f0b010a01ac05e87bf0f56004a006cf0b00060004011800723d2152c042867d001a19c402487dd0f4e1ef40098f0f0039004e02d8378800f2d84000cf0b0026011c0038d3100020054044835900ae018c00b805f006a4564038801b0081005e0138001008900560098027000e00041ac8015003e004c1bf8016803f009c00085bd00bd005e0098047004e00048338028802b005c03840078026) (ReplayFast.packedGroup 1 0x1e004400380090002008c2a080650ce2014400c91e91e16003404287410006155c12a805b004a38f473e800b02ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31236 : (runProg 6 (evenMask 217) (s31236,get4 s31236 0) p31236).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h48 h50 h63 h64 h76 h84 h90 h93 h102 h104 h107 h114 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u114 Z2809 114) 120) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31236 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u76 Z801 76),(R Z5092 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u114 Z1752 114),(R Z6865 u44 44),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2719,(R Z7645 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R Z166 u12 12),(R Z4149 u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1046,(R Z5314 u90 90),Z1046,Z1046⟩,⟨Z1911,Z7025,Z1911,Z1911⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7829 u44 44),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z386 u104 104),Z4431,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u120 Z1217 120),Z5594,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2207,(R Z7254 u28 28),Z2207,Z2207⟩,Z3427⟩,⟨⟨(R u76 Z598 76),Z4925,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z6754 u28 28),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u121 (R u114 Z2538 114) 121),(R (R Z7479 u44 44) u104 104),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R Z5152 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1789,Z6887,Z1789,Z1789⟩,⟨(R u62 Z2781 62),Z7715,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u102 Z288 102),Z4205,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1095,(R (R Z5354 u90 90) u107 107),Z1095,Z1095⟩,⟨(R u7 Z1987 7),(R Z7078 u44 44),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3118 u122 122) u128 128)⟩,⟨⟨Z440,Z4494,Z440,Z440⟩,⟨(R (R Z1310 u28 28) u30 30),Z5664,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2332,(R Z7303 u44 44),Z2332,Z2332⟩,Z3471⟩,⟨⟨Z665,Z4956,Z665,Z665⟩,⟨(R u93 Z1590 93),Z6786,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2613,Z7520,Z2613,Z2613⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4055,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z928,(R Z5203 u90 90),Z928,Z928⟩,⟨Z1828,Z6919,Z1828,Z1828⟩,⟨(R Z2877 u127 127),(R Z7753 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4266 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1127 u118 118),(R Z5395 u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2083,Z7145,Z2083,Z2083⟩,Z3322⟩,⟨⟨Z509,(R Z4591 u107 107),Z509,Z509⟩,⟨Z1379,Z5764,Z1379,Z1379⟩,⟨(R u126 (R u102 Z2391 102) 126),Z7398,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3534⟩,⟨⟨Z704,Z4997,Z704,Z704⟩,⟨(R Z1654 u128 128),Z6811,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2646,(R Z7568 u28 28),Z2646,Z2646⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4106,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z973,Z5248,Z973,Z973⟩,⟨(R Z1865 u104 104),Z6946,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u121 Z2956 121),(R Z7798 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z334,(R Z4308 u90 90),Z334,Z334⟩,⟨(R u71 Z1165 71),(R Z5464 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,Z7181,Z2136,Z2136⟩,Z3375⟩,⟨⟨(R u76 Z581 76),Z4704,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6715,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z7445 u28 28),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3609⟩,⟨⟨(R u71 Z742 71),Z5052,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),(R Z6842 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,Z7605,Z2665,Z2665⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3874,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R Z5100 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u114 (R u102 Z1757 102) 114),(R (R Z6874 u44 44) u104 104),(R u114 (R u102 Z1757 102) 114),(R u114 (R u102 Z1757 102) 114)⟩,⟨Z2735,(R Z7669 u44 44),Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4155 u84 84) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1056,(R Z5319 u90 90),Z1056,Z1056⟩,⟨(R u102 Z1957 102),(R Z7048 u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z3046 121),(R Z7837 u44 44),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4439,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1229 u84 84),Z5612,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2213 u44 44),(R Z7273 u104 104),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3443⟩,⟨⟨(R Z625 u29 29),Z4932,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u126 Z1546 126),(R Z6760 u44 44),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2548 121),Z7490,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3915,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z866,(R (R Z5161 u84 84) u107 107),Z866,Z866⟩,⟨Z1803,(R Z6891 u28 28),Z1803,Z1803⟩,⟨Z2837,(R Z7727 u44 44),Z2837,Z2837⟩⟩,⟨⟨Z294,(R Z4219 u107 107),Z294,Z294⟩,⟨(R Z1102 u30 30),(R Z5361 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1995 7),Z7092,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 Z3191 62)⟩,⟨⟨Z459,Z4508,Z459,Z459⟩,⟨Z1341,(R Z5672 u107 107),Z1341,Z1341⟩,⟨(R Z2345 u125 125),(R Z7322 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3498⟩,⟨⟨(R Z678 u30 30),Z4962,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1614,Z6790,Z1614,Z1614⟩,⟨Z2625,(R Z7529 u28 28),Z2625,Z2625⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4063,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z940,Z5210,Z940,Z940⟩,⟨Z1837,Z6924,Z1837,Z1837⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R Z7761 u28 28) u104 104),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4278 u90 90) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),Z5431,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2093 57),(R Z7153 u104 104),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3328⟩,⟨⟨(R Z518 u12 12),(R Z4614 u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1386,Z5784,Z1386,Z1386⟩,⟨(R u48 Z2402 48),Z7409,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3550⟩,⟨⟨(R u7 Z713 7),Z5013,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,Z6816,Z1659,Z1659⟩,⟨Z2651,Z7586,Z2651,Z2651⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4116,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z980,Z5256,Z980,Z980⟩,⟨(R Z1870 u104 104),(R Z6961 u28 28),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u121 Z2963 121),(R (R Z7808 u44 44) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4324,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),Z5471,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2164,(R Z7197 u104 104),Z2164,Z2164⟩,Z3384⟩,⟨⟨(R u76 Z586 76),(R (R Z4905 u84 84) u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u93 Z1479 93),Z6724,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R u48 Z2458 48),(R Z7451 u28 28),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3614⟩,⟨⟨(R u71 Z749 71),(R Z5065 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1706,(R Z6847 u28 28),Z1706,Z1706⟩,⟨Z2676,(R Z7614 u44 44),Z2676,Z2676⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3878,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R Z5122 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1768,(R Z6878 u44 44),Z1768,Z1768⟩,⟨(R Z2744 u61 61),(R (R Z7692 u28 28) u104 104),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4172 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1072,(R Z5340 u90 90),Z1072,Z1072⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z7061,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨Z3071,(R Z7849 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z421 65),Z4462,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1245 57),(R Z5620 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2289 u107 107) u112 112),(R (R Z7283 u44 44) u104 104),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,Z3449⟩,⟨⟨(R u93 Z641 93),(R Z4940 u90 90),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u63 Z1562 63),Z6771,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u114 Z2590 114),Z7498,(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3955,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u114 Z897 114),(R Z5185 u84 84),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1816 u107 107),Z6895,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u63 Z2843 63),(R Z7741 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 Z306 7),Z4236,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1107,(R Z5378 u90 90),Z1107,Z1107⟩,⟨(R u71 Z2018 71),Z7104,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u76 Z470 76),Z4558,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1363 u28 28),Z5685,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2354 62),Z7346,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3512⟩,⟨⟨Z685,(R Z4982 u107 107),Z685,Z685⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6796 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2635,(R Z7548 u44 44),Z2635,Z2635⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4082,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z958,Z5217,Z958,Z958⟩,⟨Z1848,(R Z6928 u44 44),Z1848,Z1848⟩,⟨(R u57 Z2939 57),(R (R Z7765 u28 28) u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4294 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),Z5439,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2100 57),Z7157,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3351⟩,⟨⟨(R u76 Z525 76),Z4634,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1390,(R Z5807 u107 107),Z1390,Z1390⟩,⟨(R u48 Z2408 48),(R Z7419 u44 44),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3566⟩,⟨⟨(R u7 Z720 7),(R Z5021 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1669 1),(R Z6829 u28 28),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2657,(R Z7591 u28 28),Z2657,Z2657⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4131 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z989,Z5273,Z989,Z989⟩,⟨(R Z1895 u38 38),Z6976,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7813 u44 44),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4338,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1187,Z5484,Z1187,Z1187⟩,⟨Z2177,(R Z7210 u104 104),Z2177,Z2177⟩,Z3390⟩,⟨⟨(R u76 Z590 76),(R (R Z4912 u84 84) u107 107),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u93 Z1487 93),(R Z6738 u28 28),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R u48 (R Z2477 u44 44) 48) u64 64),Z7461,(R (R u48 (R Z2477 u44 44) 48) u64 64),(R (R u48 (R Z2477 u44 44) 48) u64 64)⟩,Z3618⟩,⟨⟨(R u48 Z762 48),(R (R Z5076 u84 84) u90 90),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R (R Z1735 u38 38) u50 50),Z6854,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R u114 Z2694 114),(R (R Z7623 u44 44) u104 104),(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R Z5133 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1779,Z6882,Z1779,Z1779⟩,⟨(R (R Z2767 u118 118) u125 125),Z7705,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z268,(R Z4184 u84 84),Z268,Z268⟩,⟨Z1082,(R Z5347 u90 90),Z1082,Z1082⟩,⟨Z1977,(R Z7072 u28 28),Z1977,Z1977⟩,(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,⟨⟨(R u65 Z428 65),(R Z4478 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),Z5630,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2318 u61 61),Z7294,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3455⟩,⟨⟨Z653,(R Z4948 u90 90),Z653,Z653⟩,⟨(R Z1574 u29 29),Z6780,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),Z7515,(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4051 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z919,(R Z5196 u90 90),Z919,Z919⟩,⟨Z1821,Z6899,Z1821,Z1821⟩,⟨(R u120 Z2855 120),(R (R Z7749 u28 28) u104 104),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4255 u90 90),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1116,(R (R Z5386 u90 90) u107 107),Z1116,Z1116⟩,⟨(R u71 Z2023 71),(R Z7130 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3317⟩,⟨⟨Z484,Z4582,Z484,Z484⟩,⟨Z1374,(R Z5756 u107 107),Z1374,Z1374⟩,⟨(R u62 Z2367 62),(R Z7378 u104 104),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3524⟩,⟨⟨Z700,Z4989,Z700,Z700⟩,⟨Z1640,Z6804,Z1640,Z1640⟩,⟨Z2642,(R Z7559 u104 104),Z2642,Z2642⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4091,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z967 u84 84),(R Z5238 u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1858,Z6937,Z1858,Z1858⟩,⟨(R u57 Z2946 57),(R Z7778 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4299 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),Z5446,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),(R Z7165 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3357⟩,⟨⟨(R u76 Z577 76),Z4644,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u76 Z1426 76),Z5833,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u63 Z2415 63),(R Z7434 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3572⟩,⟨⟨(R u71 Z733 71),Z5031,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),(R Z6835 u44 44),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2661,(R Z7595 u28 28),Z2661,Z2661⟩,Z3810⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4141 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z995 u28 28),(R Z5283 u107 107),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u102 Z1900 102),(R Z7011 u104 104),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z3021 57),(R Z7824 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4362,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1205 u56 56),Z5588,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2186 u122 122),Z7225,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3417⟩,⟨⟨(R u76 Z594 76),(R Z4919 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z6744 u44 44),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2507,(R Z7470 u44 44),Z2507,Z2507⟩,Z3635⟩,⟨⟨(R u48 Z778 48),(R (R Z5083 u84 84) u90 90),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u114 (R u102 Z1744 102) 114),Z6860,(R u114 (R u102 Z1744 102) 114),(R u114 (R u102 Z1744 102) 114)⟩,⟨(R u120 (R u114 Z2703 114) 120),(R Z7628 u44 44),(R u120 (R u114 Z2703 114) 120),(R u120 (R u114 Z2703 114) 120)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z808 u112 112),(R (R Z5093 u84 84) u107 107),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u114 Z1754 114),Z6866,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2720,(R Z7649 u28 28),Z2720,Z2720⟩⟩,⟨⟨(R Z190 u84 84),(R Z4150 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1049 u29 29),(R Z5315 u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1914,(R Z7028 u104 104),Z1914,Z1914⟩,⟨(R u57 Z3032 57),Z7830,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z387,(R Z4434 u107 107),Z387,Z387⟩,⟨(R u120 Z1223 120),Z5596,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2209,Z7262,Z2209,Z2209⟩,Z3428⟩,⟨⟨Z599,Z4927,Z599,Z599⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6756,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z7481 u104 104),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3899,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,(R Z5153 u84 84),Z859,Z859⟩,⟨Z1790,Z6888,Z1790,Z1790⟩,⟨(R (R (R Z2795 u38 38) u50 50) u56 56),(R Z7718 u104 104),(R (R (R Z2795 u38 38) u50 50) u56 56),(R (R (R Z2795 u38 38) u50 50) u56 56)⟩⟩,⟨⟨(R u102 Z289 102),Z4213,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1097 u30 30),(R Z5355 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1990 7),Z7079,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3119 u122 122) u128 128)⟩,⟨⟨Z446,Z4495,Z446,Z446⟩,⟨(R (R Z1311 u28 28) u30 30),Z5667,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2336,Z7304,Z2336,Z2336⟩,Z3472⟩,⟨⟨(R Z675 u30 30),(R Z4957 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u93 Z1591 93),Z6787,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2619,(R Z7524 u28 28),Z2619,Z2619⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4058 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z932,(R Z5204 u90 90),Z932,Z932⟩,⟨Z1830,Z6920,Z1830,Z1830⟩,⟨(R u120 Z2911 120),(R (R Z7754 u28 28) u104 104),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4267 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1128 u118 118),(R Z5408 u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u57 Z2086 57),(R Z7147 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3323⟩,⟨⟨Z512,(R Z4602 u107 107),Z512,Z512⟩,⟨Z1381,Z5766,Z1381,Z1381⟩,⟨(R u126 Z2393 126),(R Z7401 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3545⟩,⟨⟨Z705,Z4998,Z705,Z705⟩,⟨(R Z1655 u128 128),(R Z6813 u104 104),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2647,(R Z7578 u28 28),Z2647,Z2647⟩,Z3763⟩⟩,⟨⟨⟨Z88,Z4107,Z88,Z88⟩,⟨Z974,(R Z5249 u107 107),Z974,Z974⟩,⟨(R Z1866 u104 104),(R Z6949 u28 28),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z2957 121),(R Z7799 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4318,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),Z5465,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2157 u44 44),(R Z7183 u104 104),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3378⟩,⟨⟨(R u76 Z582 76),Z4714,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u93 Z1475 93),Z6716,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7446 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3610⟩,⟨⟨(R u71 Z745 71),(R (R Z5057 u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),(R (R Z6843 u28 28) u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2666,(R Z7607 u104 104),Z2666,Z2666⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3875,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z823 1),(R Z5115 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u114 Z1758 114),(R Z6875 u104 104),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2738,(R Z7673 u104 104),Z2738,Z2738⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4158 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1058 93),(R Z5322 u90 90),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u102 Z1959 102),Z7055,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u121 Z3048 121),(R (R Z7843 u44 44) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4450,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1235,Z5613,Z1235,Z1235⟩,⟨(R u76 Z2283 76),(R Z7274 u44 44),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3445⟩,⟨⟨(R u93 Z631 93),Z4933,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1553,Z6761,Z1553,Z1553⟩,⟨(R u121 Z2550 121),(R Z7491 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3923,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z875,(R (R Z5163 u84 84) u107 107),Z875,Z875⟩,⟨(R Z1813 u107 107),Z6892,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u63 Z2839 63),(R Z7734 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z302 7),Z4222,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1103,(R (R Z5373 u90 90) u107 107),Z1103,Z1103⟩,⟨(R u7 Z1996 7),(R Z7097 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩,⟨⟨Z460,(R Z4554 u107 107),Z460,Z460⟩,⟨Z1353,(R Z5675 u107 107),Z1353,Z1353⟩,⟨(R Z2346 u125 125),Z7325,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3501⟩,⟨⟨Z679,Z4964,Z679,Z679⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6791,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2629,(R Z7530 u28 28),Z2629,Z2629⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4064,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z941,Z5212,Z941,Z941⟩,⟨(R Z1842 u44 44),Z6925,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R Z7762 u28 28) u104 104),(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4279 u90 90) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),Z5433,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),(R Z7154 u44 44),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3333⟩,⟨⟨Z519,(R Z4615 u107 107),Z519,Z519⟩,⟨Z1387,(R Z5791 u107 107),Z1387,Z1387⟩,⟨(R u63 (R u48 Z2404 48) 63),(R Z7413 u28 28),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3551⟩,⟨⟨(R u7 Z714 7),Z5016,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),Z6823,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2652,(R Z7588 u28 28),Z2652,Z2652⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4124 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,(R Z5268 u107 107),Z982,Z982⟩,⟨Z1871,Z6963,Z1871,Z1871⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7809 u104 104),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z4330,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),(R Z5476 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2166,Z7199,Z2166,Z2166⟩,Z3385⟩,⟨⟨(R u76 Z587 76),(R Z4906 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u93 Z1481 93),(R Z6726 u104 104),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u48 Z2463 48),(R Z7452 u28 28),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3615⟩,⟨⟨(R u71 Z751 71),(R Z5071 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,(R Z6851 u104 104),Z1712,Z1712⟩,⟨Z2686,Z7615,Z2686,Z2686⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3879,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R Z5125 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1770,(R Z6879 u44 44),Z1770,Z1770⟩,⟨(R Z2745 u61 61),(R Z7694 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4175 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R Z5342 u90 90),Z1076,Z1076⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R Z7063 u104 104),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7852,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4463,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1250 57),(R Z5621 u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2295,(R Z7285 u104 104),Z2295,Z2295⟩,Z3451⟩,⟨⟨(R u93 Z644 93),(R Z4942 u90 90),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u63 Z1563 63),(R Z6774 u104 104),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u114 Z2596 114),Z7499,(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3967,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u114 Z909 114),(R Z5188 u84 84),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R Z1817 u107 107),(R Z6896 u104 104),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2848 u56 56),(R (R Z7743 u28 28) u104 104),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z308 7),Z4246,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1108,(R Z5380 u90 90),Z1108,Z1108⟩,⟨(R u71 Z2019 71),Z7105,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z473,Z4559,Z473,Z473⟩,⟨Z1369,Z5698,Z1369,Z1369⟩,⟨(R u62 Z2358 62),(R Z7355 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3517⟩,⟨⟨Z686,Z4983,Z686,Z686⟩,⟨Z1635,(R Z6801 u104 104),Z1635,Z1635⟩,⟨Z2637,Z7549,Z2637,Z2637⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4083,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z961,Z5220,Z961,Z961⟩,⟨Z1852,Z6929,Z1852,Z1852⟩,⟨(R u57 Z2940 57),(R Z7766 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4295 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),Z5441,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2102 57),(R Z7158 u104 104),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3352⟩,⟨⟨Z531,Z4635,Z531,Z531⟩,⟨Z1391,(R Z5809 u107 107),Z1391,Z1391⟩,⟨(R u63 (R u48 Z2409 48) 63),Z7420,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3568⟩,⟨⟨(R u7 Z722 7),(R Z5024 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),Z6831,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2658,(R (R Z7592 u28 28) u104 104),Z2658,Z2658⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4132 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z991 u28 28),Z5275,(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z1897,Z6979,Z1897,Z1897⟩,⟨Z3018,(R Z7818 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z344 7),Z4339,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1193,Z5486,Z1193,Z1193⟩,⟨Z2180,(R Z7217 u28 28),Z2180,Z2180⟩,Z3412⟩,⟨⟨(R u76 Z591 76),(R Z4913 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u93 Z1490 93),Z6740,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R u48 Z2478 48) u64 64),(R Z7463 u104 104),(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,Z3619⟩,⟨⟨(R u48 Z768 48),(R (R Z5078 u84 84) u90 90),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R (R Z1737 u38 38) u50 50),Z6856,(R (R Z1737 u38 38) u50 50),(R (R Z1737 u38 38) u50 50)⟩,⟨(R u114 Z2695 114),(R Z7624 u104 104),(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R Z5136 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1782,Z6884,Z1782,Z1782⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7707 u104 104),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4191 u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1088,(R Z5348 u90 90),Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z7073,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3106⟩,⟨⟨(R u65 Z430 65),(R Z4480 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5645,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2319 u61 61),(R Z7297 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3456⟩,⟨⟨Z654,(R Z4950 u90 90),Z654,Z654⟩,⟨(R u93 Z1580 93),Z6782,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z7517 u104 104),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3696⟩⟩,⟨⟨⟨Z35,(R Z4052 u84 84),Z35,Z35⟩,⟨Z922,(R Z5198 u90 90),Z922,Z922⟩,⟨Z1822,Z6900,Z1822,Z1822⟩,⟨(R u120 Z2857 120),(R (R Z7750 u28 28) u44 44),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4262 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1119,(R (R Z5388 u90 90) u107 107),Z1119,Z1119⟩,⟨(R u48 Z2035 48),(R (R Z7132 u28 28) u104 104),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3318⟩,⟨⟨(R Z491 u90 90),Z4583,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1375,(R Z5757 u107 107),Z1375,Z1375⟩,⟨(R u126 Z2380 126),(R Z7379 u44 44),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3525⟩,⟨⟨Z701,Z4992,Z701,Z701⟩,⟨Z1643,Z6807,Z1643,Z1643⟩,⟨Z2643,(R Z7560 u104 104),Z2643,Z2643⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4102,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z968 u84 84),Z5242,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1859,Z6939,Z1859,Z1859⟩,⟨(R u57 Z2947 57),Z7779,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4300 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),Z5449,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),(R Z7166 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3359⟩,⟨⟨(R u76 Z578 76),Z4695,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1427,(R Z6409 u28 28),Z1427,Z1427⟩,⟨(R u63 Z2418 63),Z7437,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3574⟩,⟨⟨(R u71 Z736 71),Z5032,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),Z6837,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2662,(R Z7596 u28 28),Z2662,Z2662⟩,Z3811⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4142 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z996 u28 28),Z5290,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u102 Z1902 102),(R Z7017 u104 104),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z3022 57),(R Z7825 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4364,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1206 u56 56),(R Z5589 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2187 u122 122),(R Z7243 u104 104),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3422⟩,⟨⟨(R u76 Z595 76),(R Z4921 u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R u93 Z1498 93) u125 125),Z6745,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u57 Z2518 57),Z7471,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3641⟩,⟨⟨(R Z779 u12 12),(R (R Z5084 u84 84) u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u114 Z1746 114),Z6861,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u120 (R u114 Z2704 114) 120),Z7630,(R u120 (R u114 Z2704 114) 120),(R u120 (R u114 Z2704 114) 120)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,(R Z5097 u84 84),Z811,Z811⟩,⟨(R u114 (R u102 Z1755 102) 114),Z6867,(R u114 (R u102 Z1755 102) 114),(R u114 (R u102 Z1755 102) 114)⟩,⟨Z2722,Z7661,Z2722,Z2722⟩⟩,⟨⟨Z194,(R Z4151 u84 84),Z194,Z194⟩,⟨(R u93 Z1051 93),(R Z5317 u90 90),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1923,(R Z7029 u104 104),Z1923,Z1923⟩,⟨(R u57 Z3033 57),Z7831,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4436 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1224 120),(R Z5608 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2210 u44 44),Z7265,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3430⟩,⟨⟨(R Z620 u29 29),(R Z4928 u107 107),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u126 Z1541 126),Z6757,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z7483 u44 44),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3903 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z864,(R Z5155 u84 84),Z864,Z864⟩,⟨Z1791,Z6889,Z1791,Z1791⟩,⟨Z2825,(R (R Z7723 u44 44) u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u102 Z292 102),Z4214,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1100 u30 30),(R Z5358 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1992 7),Z7088,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨Z447,Z4498,Z447,Z447⟩,⟨(R Z1312 u28 28),Z5668,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2342 u125 125),(R Z7310 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3488⟩,⟨⟨(R Z676 u30 30),Z4958,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1604 u127 127),(R Z6788 u104 104),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2620,(R (R Z7526 u28 28) u104 104),Z2620,Z2620⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4059 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z935,(R Z5206 u90 90),Z935,Z935⟩,⟨Z1831,(R Z6922 u28 28),Z1831,Z1831⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R (R Z7759 u28 28) u44 44) u104 104),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4274 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1129,(R Z5410 u90 90),Z1129,Z1129⟩,⟨(R u57 Z2089 57),Z7149,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3324⟩,⟨⟨(R Z514 u12 12),(R Z4603 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1384,Z5779,Z1384,Z1384⟩,⟨(R u126 (R u102 Z2394 102) 126),Z7404,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3546⟩,⟨⟨(R u7 Z707 7),Z5000,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1656 u128 128),(R Z6814 u44 44),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2648,(R Z7583 u104 104),Z2648,Z2648⟩,Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4114,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z976,Z5253,Z976,Z976⟩,⟨(R Z1867 u104 104),(R Z6954 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u121 Z2961 121),Z7800,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4319,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),Z5468,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2159 u44 44),(R Z7192 u28 28),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3380⟩,⟨⟨(R u76 Z584 76),Z4716,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u93 Z1476 93),(R Z6721 u28 28),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z7447 u28 28),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3611⟩,⟨⟨(R u71 Z746 71),(R Z5058 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),(R (R Z6844 u28 28) u44 44),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2674,Z7609,Z2674,Z2674⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3876,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z825 1),(R Z5117 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1765,(R Z6876 u104 104),Z1765,Z1765⟩,⟨(R Z2740 u61 61),Z7676,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4159 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1064 93),(R Z5323 u90 90),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u102 Z1968 102),(R Z7058 u28 28),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u121 Z3059 121),(R (R Z7844 u44 44) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4454,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),Z5615,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2284 76),Z7275,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3446⟩,⟨⟨(R u93 Z635 93),Z4935,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1558,Z6764,Z1558,Z1558⟩,⟨(R u121 Z2551 121),(R Z7496 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3927,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z876,(R Z5168 u84 84),Z876,Z876⟩,⟨Z1814,Z6893,Z1814,Z1814⟩,⟨(R u63 Z2840 63),(R (R Z7737 u28 28) u44 44),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z304 7),Z4223,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1104,(R Z5374 u90 90),Z1104,Z1104⟩,⟨(R u7 Z1997 7),Z7100,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3209 126)⟩,⟨⟨(R Z461 u12 12),(R Z4555 u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1355,(R Z5676 u107 107),Z1355,Z1355⟩,⟨Z2348,Z7337,Z2348,Z2348⟩,Z3503⟩,⟨⟨Z680,Z4979,Z680,Z680⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6793,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2632,Z7532,Z2632,Z2632⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4071,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z942,(R Z5213 u107 107),Z942,Z942⟩,⟨Z1846,Z6926,Z1846,Z1846⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R Z7763 u28 28) u44 44),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4282 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),(R Z5434 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2097 57),Z7155,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3337⟩,⟨⟨(R u76 Z520 76),Z4630,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1388,(R Z5792 u107 107),Z1388,Z1388⟩,⟨(R u48 Z2406 48),Z7416,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3563⟩,⟨⟨(R u7 Z716 7),Z5017,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),(R Z6824 u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2655,(R Z7589 u28 28),Z2655,Z2655⟩,Z3795⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4127 u84 84) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z983,Z5269,Z983,Z983⟩,⟨(R Z1893 u38 38),Z6965,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7810 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4331,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),(R Z5477 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2171,(R Z7205 u28 28),Z2171,Z2171⟩,Z3386⟩,⟨⟨(R u76 Z588 76),(R Z4909 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u93 Z1484 93),(R Z6727 u44 44),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u48 Z2469 48),Z7454,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3616⟩,⟨⟨Z754,(R (R Z5073 u84 84) u90 90),Z754,Z754⟩,⟨Z1714,(R Z6852 u44 44),Z1714,Z1714⟩,⟨(R (R Z2689 u50 50) u56 56),Z7616,(R (R Z2689 u50 50) u56 56),(R (R Z2689 u50 50) u56 56)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R Z5128 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1771,(R Z6880 u44 44),Z1771,Z1771⟩,⟨Z2761,(R Z7695 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4176 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,(R (R Z5343 u90 90) u107 107),Z1077,Z1077⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z7064 u44 44),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u65 Z424 65),Z4464,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5623 u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2310,(R Z7287 u44 44),Z2310,Z2310⟩,Z3452⟩,⟨⟨Z647,(R Z4944 u90 90),Z647,Z647⟩,⟨(R u63 Z1571 63),(R Z6775 u44 44),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u114 Z2602 114),Z7505,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4049 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5193 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1818,(R Z6897 u44 44),Z1818,Z1818⟩,⟨(R u120 Z2852 120),(R Z7747 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4253 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1113,(R (R Z5382 u90 90) u107 107),Z1113,Z1113⟩,⟨(R u71 Z2021 71),Z7115,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z479 76),Z4570,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1372,Z5703,Z1372,Z1372⟩,⟨(R u62 (R u48 Z2360 48) 62),Z7370,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3519⟩,⟨⟨Z692,Z4986,Z692,Z692⟩,⟨Z1637,(R Z6802 u44 44),Z1637,Z1637⟩,⟨Z2638,Z7551,Z2638,Z2638⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4086 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z964 u84 84),Z5235,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1853,Z6933,Z1853,Z1853⟩,⟨(R u57 Z2941 57),(R Z7768 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4297 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),Z5444,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),Z7160,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3353⟩,⟨⟨(R Z545 u107 107),Z4642,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1392,(R Z5812 u107 107),Z1392,Z1392⟩,⟨(R u63 (R u48 Z2411 48) 63),Z7421,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3569⟩,⟨⟨(R u7 Z723 7),(R Z5025 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1675 1),Z6832,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2659,(R (R Z7593 u28 28) u44 44),Z2659,Z2659⟩,Z3805⟩⟩,⟨⟨⟨Z141,(R Z4139 u84 84),Z141,Z141⟩,⟨(R Z992 u28 28),(R Z5277 u107 107),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u102 Z1898 102),(R Z6994 u28 28),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7820,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z361 71),Z4350,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1199,Z5501,Z1199,Z1199⟩,⟨(R Z2183 u122 122),(R Z7222 u104 104),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3413⟩,⟨⟨(R u76 Z592 76),(R Z4916 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R u93 Z1495 93) u125 125),Z6741,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R (R u48 (R Z2479 u44 44) 48) u64 64),(R Z7464 u44 44),(R (R u48 (R Z2479 u44 44) 48) u64 64),(R (R u48 (R Z2479 u44 44) 48) u64 64)⟩,Z3620⟩,⟨⟨(R u48 Z773 48),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u114 Z1741 114),(R Z6858 u104 104),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u120 Z2697 120),(R Z7625 u104 104),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R (R Z5148 u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1787,Z6885,Z1787,Z1787⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7713 u104 104),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z270 u38 38),Z4195,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1089,(R Z5350 u90 90),Z1089,Z1089⟩,⟨(R u7 Z1984 7),Z7075,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3107⟩,⟨⟨(R u65 Z431 65),Z4482,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5648,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2320 u61 61),Z7298,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3458⟩,⟨⟨Z657,Z4953,Z657,Z657⟩,⟨(R u93 Z1581 93),(R Z6783 u28 28),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),(R Z7518 u44 44),(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4053,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z924,(R (R Z5199 u90 90) u107 107),Z924,Z924⟩,⟨Z1824,Z6901,Z1824,Z1824⟩,⟨(R u120 Z2858 120),(R Z7751 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4263 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1124 u118 118),(R Z5392 u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u48 Z2048 48),(R Z7134 u28 28),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3319⟩,⟨⟨Z493,Z4584,Z493,Z493⟩,⟨Z1376,(R Z5759 u107 107),Z1376,Z1376⟩,⟨(R u126 (R u102 Z2382 102) 126),Z7380,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3528⟩,⟨⟨Z702,(R Z4993 u107 107),Z702,Z702⟩,⟨Z1644,(R Z6808 u28 28),Z1644,Z1644⟩,⟨Z2644,(R Z7561 u44 44),Z2644,Z2644⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4103,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z969,Z5243,Z969,Z969⟩,⟨Z1860,(R Z6941 u104 104),Z1860,Z1860⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7787 u44 44) u104 104),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4306 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),Z5450,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),(R Z7167 u44 44),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3372⟩,⟨⟨(R u76 Z579 76),Z4702,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u76 Z1430 76),(R Z6689 u44 44),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z7439 u104 104),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3575⟩,⟨⟨(R u71 Z739 71),Z5034,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),(R Z6840 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2663,(R Z7601 u44 44),Z2663,Z2663⟩,Z3818⟩⟩,⟨⟨⟨Z164,(R Z4143 u84 84),Z164,Z164⟩,⟨Z1023,Z5305,Z1023,Z1023⟩,⟨(R u102 Z1903 102),(R Z7018 u44 44),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7827 u44 44),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z366 71),Z4422,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1207 u56 56),Z5590,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2188 u122 122),(R Z7250 u28 28),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3424⟩,⟨⟨(R u76 Z596 76),Z4922,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6749,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u57 Z2522 57),Z7472,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3642⟩,⟨⟨(R u76 Z795 76),(R (R Z5086 u84 84) u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u102 Z1749 102),Z6862,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u114 Z2706 114),Z7631,(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3873,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R Z5098 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1756 102),(R Z6869 u104 104),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2731,(R Z7668 u104 104),Z2731,Z2731⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4154 u84 84) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1054 93),(R (R Z5318 u90 90) u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u102 Z1955 102),(R Z7031 u44 44),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u57 Z3034 57),(R Z7834 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4438,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1228 120),Z5609,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2212 u44 44),(R Z7267 u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3441⟩,⟨⟨Z621,Z4929,Z621,Z621⟩,⟨(R u126 Z1542 126),(R Z6759 u104 104),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2544 121),(R Z7485 u44 44),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3911 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z865,(R (R Z5157 u84 84) u107 107),Z865,Z865⟩,⟨Z1797,Z6890,Z1797,Z1797⟩,⟨(R u63 Z2836 63),(R Z7725 u104 104),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u102 Z293 102),Z4215,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1101 u30 30),(R Z5359 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1993 7),(R Z7090 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3123 u122 122) u128 128)⟩,⟨⟨Z450,Z4506,Z450,Z450⟩,⟨(R (R Z1314 u28 28) u30 30),Z5670,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2344 u125 125),Z7313,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3489⟩,⟨⟨(R Z677 u30 30),Z4961,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1606,(R Z6789 u44 44),Z1606,Z1606⟩,⟨Z2623,(R (R Z7527 u28 28) u44 44),Z2623,Z2623⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4062,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z938,Z5209,Z938,Z938⟩,⟨Z1834,Z6923,Z1834,Z1834⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R Z7760 u28 28) u104 104),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4275 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),(R Z5413 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2091 57),Z7152,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3326⟩,⟨⟨(R Z515 u12 12),(R Z4606 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1385,Z5781,Z1385,Z1385⟩,⟨Z2401,(R Z7406 u104 104),Z2401,Z2401⟩,Z3547⟩,⟨⟨(R u7 Z710 7),(R Z5012 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1658 u128 128),Z6815,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2649,(R Z7584 u44 44),Z2649,Z2649⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4115,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z977,Z5254,Z977,Z977⟩,⟨(R Z1869 u104 104),(R Z6955 u44 44),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u121 Z2962 121),Z7801,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4322,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),Z5469,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2162 u44 44),Z7195,(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3382⟩,⟨⟨(R u76 Z585 76),(R Z4904 u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u93 Z1478 93),Z6723,(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z7448 u28 28) u104 104),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3613⟩,⟨⟨(R u71 Z748 71),(R Z5063 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),(R Z6846 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2675,(R Z7613 u104 104),Z2675,Z2675⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3877,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z827 1),(R (R Z5118 u84 84) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1767,(R Z6877 u104 104),Z1767,Z1767⟩,⟨(R Z2741 u61 61),(R Z7690 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4170 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1067 93),(R Z5325 u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z7059,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z7845 u44 44) u104 104),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4455,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1244 57),(R Z5617 u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u76 Z2288 76),(R Z7278 u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3447⟩,⟨⟨(R u93 Z637 93),(R Z4937 u90 90),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u63 Z1560 63),(R Z6769 u28 28),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u114 Z2589 114),(R Z7497 u44 44),(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3939 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z887 u50 50),(R Z5170 u84 84),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R Z1815 u107 107),Z6894,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u63 Z2842 63),(R Z7738 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z305 7),Z4235,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1105,(R Z5377 u90 90),Z1105,Z1105⟩,⟨(R u71 Z2016 71),(R Z7102 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R Z462 u12 12),Z4557,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1358,(R Z5678 u107 107),Z1358,Z1358⟩,⟨(R u62 (R u48 Z2351 48) 62),Z7340,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3505⟩,⟨⟨Z682,Z4981,Z682,Z682⟩,⟨(R (R Z1630 u30 30) u64 64),Z6795,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2634,(R Z7547 u104 104),Z2634,Z2634⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4074,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z943,Z5214,Z943,Z943⟩,⟨Z1847,(R Z6927 u104 104),Z1847,Z1847⟩,⟨(R u57 Z2935 57),(R (R Z7764 u28 28) u44 44),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4283 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),Z5435,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2099 57),Z7156,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3341⟩,⟨⟨(R u76 Z522 76),Z4631,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1389,(R Z5794 u107 107),Z1389,Z1389⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z7418 u104 104),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3564⟩,⟨⟨(R u7 Z719 7),Z5019,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1668 1),Z6828,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2656,(R Z7590 u28 28),Z2656,Z2656⟩,Z3799⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4128 u84 84) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z986,Z5272,Z986,Z986⟩,⟨(R Z1894 u38 38),(R Z6966 u104 104),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7812 u44 44),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4334 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,(R Z5479 u107 107),Z1182,Z1182⟩,⟨Z2173,Z7208,Z2173,Z2173⟩,Z3388⟩,⟨⟨(R u76 Z589 76),(R Z4911 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u93 Z1485 93),Z6733,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R u48 (R Z2475 u44 44) 48) u64 64),(R Z7457 u44 44),(R (R u48 (R Z2475 u44 44) 48) u64 64),(R (R u48 (R Z2475 u44 44) 48) u64 64)⟩,Z3617⟩,⟨⟨Z758,(R (R Z5075 u84 84) u90 90),Z758,Z758⟩,⟨(R Z1734 u38 38),Z6853,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u120 (R u114 Z2693 114) 120),(R Z7618 u104 104),(R u120 (R u114 Z2693 114) 120),(R u120 (R u114 Z2693 114) 120)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R (R Z5129 u84 84) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1773,Z6881,Z1773,Z1773⟩,⟨(R (R Z2766 u118 118) u125 125),Z7698,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z247,(R Z4182 u84 84),Z247,Z247⟩,⟨Z1079,(R Z5344 u90 90),Z1079,Z1079⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z7069,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R u65 Z427 65),Z4474,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),Z5627,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2316 u61 61),(R Z7288 u44 44),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3454⟩,⟨⟨Z652,(R Z4947 u90 90),Z652,Z652⟩,⟨(R u63 Z1572 63),Z6779,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R (R u114 Z2607 114) u118 118) u122 122),(R Z7512 u28 28),(R (R (R u114 Z2607 114) u118 118) u122 122),(R (R (R u114 Z2607 114) u118 118) u122 122)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4050 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,(R Z5195 u90 90),Z917,Z917⟩,⟨Z1819,Z6898,Z1819,Z1819⟩,⟨(R u120 Z2854 120),(R Z7748 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4254 u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1114,(R (R Z5385 u90 90) u107 107),Z1114,Z1114⟩,⟨(R u71 Z2022 71),(R Z7123 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z481 76),Z4571,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1373,(R Z5753 u107 107),Z1373,Z1373⟩,⟨(R u62 (R u48 Z2364 48) 62),Z7377,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3521⟩,⟨⟨Z699,Z4987,Z699,Z699⟩,⟨Z1638,Z6803,Z1638,Z1638⟩,⟨Z2640,(R (R Z7557 u44 44) u104 104),Z2640,Z2640⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4087 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z966 u84 84),Z5237,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1854,(R Z6936 u28 28),Z1854,Z1854⟩,⟨(R u57 Z2945 57),(R Z7777 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4298 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),(R Z5445 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),(R (R Z7163 u44 44) u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3355⟩,⟨⟨(R u76 Z576 76),Z4643,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1393,Z5830,Z1393,Z1393⟩,⟨(R u63 Z2413 63),Z7427,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3570⟩,⟨⟨(R u7 Z725 7),(R Z5027 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),(R Z6834 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2660,(R Z7594 u28 28),Z2660,Z2660⟩,Z3806⟩⟩,⟨⟨⟨Z160,(R Z4140 u84 84),Z160,Z160⟩,⟨(R Z994 u28 28),(R Z5280 u107 107),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u102 Z1899 102),(R (R Z6996 u28 28) u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z3020 57),(R (R Z7823 u44 44) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4351,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1203,Z5504,Z1203,Z1203⟩,⟨(R Z2185 u122 122),Z7224,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3415⟩,⟨⟨(R u76 Z593 76),(R Z4917 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z6743 u104 104),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R (R u48 (R Z2480 u44 44) 48) u64 64),(R Z7469 u104 104),(R (R u48 (R Z2480 u44 44) 48) u64 64),(R (R u48 (R Z2480 u44 44) 48) u64 64)⟩,Z3633⟩,⟨⟨(R u48 Z774 48),(R (R Z5080 u84 84) u90 90),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u102 Z1743 102),(R Z6859 u44 44),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u120 Z2698 120),(R Z7627 u44 44),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R Z5149 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,Z6886,Z1788,Z1788⟩,⟨(R Z2771 u125 125),(R Z7714 u44 44),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u102 Z286 102),Z4203,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1092,(R Z5353 u90 90),Z1092,Z1092⟩,⟨(R u7 Z1986 7),(R Z7077 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3117⟩,⟨⟨Z436,Z4483,Z436,Z436⟩,⟨Z1296,(R Z5663 u107 107),Z1296,Z1296⟩,⟨Z2325,Z7300,Z2325,Z2325⟩,Z3469⟩,⟨⟨Z663,Z4954,Z663,Z663⟩,⟨(R u93 Z1582 93),Z6785,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z7519,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4054,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,(R Z5200 u90 90),Z926,Z926⟩,⟨Z1825,(R Z6912 u104 104),Z1825,Z1825⟩,⟨Z2863,(R Z7752 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z316 7),(R Z4265 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1126 u118 118),(R Z5393 u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z2053 u38 38) u56 56),Z7138,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,Z3321⟩,⟨⟨Z506,(R Z4590 u107 107),Z506,Z506⟩,⟨Z1377,Z5763,Z1377,Z1377⟩,⟨(R u126 Z2384 126),(R Z7392 u44 44),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3531⟩,⟨⟨Z703,Z4994,Z703,Z703⟩,⟨Z1649,Z6810,Z1649,Z1649⟩,⟨Z2645,Z7564,Z2645,Z2645⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4105,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z971,Z5245,Z971,Z971⟩,⟨Z1864,(R Z6942 u44 44),Z1864,Z1864⟩,⟨(R u121 Z2955 121),(R Z7792 u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4307 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1163 71),Z5452,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2131 u107 107),Z7170,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3373⟩,⟨⟨(R u76 Z580 76),Z4703,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u76 Z1439 76),Z6713,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z7444 u28 28),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3608⟩,⟨⟨(R u71 Z740 71),Z5049,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),(R Z6841 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2664,Z7602,Z2664,Z2664⟩,Z3821⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4144 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1044 u29 29),Z5308,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u102 Z1905 102),Z7019,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7828 u44 44),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z368 71),Z4430,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u120 Z1212 120),Z5593,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2204,(R (R Z7252 u28 28) u104 104),Z2204,Z2204⟩,Z3425⟩,⟨⟨(R u76 Z597 76),Z4924,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6751,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z7474 u104 104),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3644⟩,⟨⟨(R u76 Z796 76),(R Z5090 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u114 (R u102 Z1750 102) 114),(R Z6864 u104 104),(R u114 (R u102 Z1750 102) 114),(R u114 (R u102 Z1750 102) 114)⟩,⟨(R u120 Z2709 120),Z7636,(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31236 ok31236)
