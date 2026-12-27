import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s26561 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819738698957897752) (lf 90117) (lf 90117)) (node (lf 1333088032240467976) (lf 1144026463994839116) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7449731143) (lf 7305793441184017317910) (lf 7449731143) (lf 7449731143)) (lf 3326217)) (node (node (lf 106507) (lf 1008911876090232872) (lf 106507) (lf 106507)) (node (lf 12953460911) (lf 6125012661583527231496) (lf 12953460911) (lf 12953460911)) (node (lf 1108007568218308758) (lf 7305703376888051138596) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3522875)) (node (node (lf 10403111059) (lf 1008900881376870444) (lf 10403111059) (lf 10403111059)) (node (lf 69823216705583) (lf 738671712144752652) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114587295) (lf 1071971072872398928) (lf 17114587295) (lf 17114587295)) (lf 3359091)) (node (node (lf 2214846487) (lf 981901273039798330) (lf 2214846487) (lf 2214846487)) (node (lf 113263053914246) (lf 108861583835168) (lf 113263053914246) (lf 113263053914246)) (lf 2023635) (lf 105562176487482))) (node (node (node (lf 1204359) (lf 7822284261949826400280) (lf 1204359) (lf 1204359)) (node (lf 59926672416781) (lf 123153356210272) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750363153) (lf 828755800259641370) (lf 53331750363153) (lf 53331750363153)) (lf 3326231)) (node (node (lf 253969) (lf 1008922871206674472) (lf 253969) (lf 253969)) (node (lf 2523186) (lf 6125057697579801018376) (lf 2523186) (lf 2523186)) (node (lf 104576584825608357357961242) (lf 855785095410728998) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3342663)) (node (node (lf 84022336846697872777953286) (lf 8043645207327418089526) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1581121) (lf 675616915825278988) (lf 1581121) (lf 1581121)) (node (lf 140752589668572) (lf 936857580050448454) (lf 140752589668572) (lf 140752589668572)) (lf 3506557)) (node (node (lf 6509830175) (lf 1008911876090298432) (lf 6509830175) (lf 6509830175)) (node (lf 50032947060803) (lf 936839991890935846) (lf 50032947060803) (lf 50032947060803)) (lf 206716307161176) (lf 105562176553024))) (node (node (node (lf 4630814725) (lf 9371900836136794882072) (lf 4630814725) (lf 4630814725)) (node (lf 846773498580074636) (lf 828739306377019400) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1745107) (lf 90165859352608) (lf 1745107) (lf 1745107)) (lf 3211559)) (node (node (lf 1302663) (lf 8043600165833586163756) (lf 1302663) (lf 1302663)) (node (lf 135802102669479) (lf 765686709349597192) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869901) (lf 1071947978161979430) (lf 6241869901) (lf 6241869901)) (lf 3342673)) (node (node (lf 1261056276323049480) (lf 9371864823832450269238) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 1153027620096901296) (lf 882806691430170636) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 7315497005) (lf 83571943997464)) (node (node (lf 12013854883) (lf 1008911877701107776) (lf 12013854883) (lf 12013854883)) (node (lf 42336231399437) (lf 114361558532176) (lf 42336231399437) (lf 42336231399437)) (lf 14093884496544902398014) (lf 123154362794056))) (node (node (node (lf 1122439) (lf 100060390408232) (lf 1122439) (lf 1122439)) (node (lf 11745452199) (lf 81372987981832) (lf 11745452199) (lf 11745452199)) (node (lf 120960574963908) (lf 104459510726688) (lf 120960574963908) (lf 120960574963908)) (lf 3244337)) (node (node (lf 5436088337) (lf 1008900880974020652) (lf 5436088337) (lf 5436088337)) (node (lf 12886417560) (lf 7305793433487435923464) (lf 12886417560) (lf 12886417560)) (node (lf 69825498701915) (lf 882809992917844030) (lf 69825498701915) (lf 69825498701915)) (lf 3277151)) (node (node (lf 50031738740763) (lf 918839882200645690) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111747289283) (lf 1071939184619274262) (lf 117111747289283) (lf 117111747289283)) (lf 1958065) (lf 954857684640038919)) (node (node (lf 56628540203047) (lf 123152148201544) (lf 56628540203047) (lf 56628540203047)) (node (lf 121510062301325) (lf 122055723565144) (lf 121510062301325) (lf 121510062301325)) (lf 3187075) (lf 123153356161035)))) (node (node (node (node (lf 155659) (lf 8264961083723387158552) (lf 155659) (lf 155659)) (node (lf 10994466657705893576714) (lf 1008922871609426004) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14966989007) (lf 891795195497594902) (lf 14966989007) (lf 14966989007)) (lf 3293453)) (node (node (lf 1155211) (lf 116553870278696) (lf 1155211) (lf 1155211)) (node (lf 12953460881) (lf 693629115311538184) (lf 12953460881) (lf 12953460881)) (node (lf 66526426865737) (lf 936849888569327652) (lf 66526426865737) (lf 66526426865737)) (lf 3408193)) (node (node (lf 14161240211) (lf 1144008871808794668) (lf 14161240211) (lf 14161240211)) (node (lf 106115691372703) (lf 101165003014156) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690018337) (lf 7674737351848366751806) (lf 53332690018337) (lf 53332690018337)) (lf 3424633)) (node (node (lf 4228112411) (lf 1144030862041055290) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852103) (lf 130851816718368) (lf 48933703852103) (lf 48933703852103)) (lf 2023543) (lf 112155286781963))) (node (node (node (lf 1335435) (lf 9371810764144247308312) (lf 1335435) (lf 1335435)) (node (lf 97318390292645) (lf 630578722877046792) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632502259728) (lf 855785094605422618) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3375389)) (node (node (lf 385055) (lf 119854821228584) (lf 385055) (lf 385055)) (node (lf 30239992635415) (lf 738665111585325064) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439179) (lf 936849888703545382) (lf 121510733439179) (lf 121510733439179)) (lf 3162443)) (node (node (lf 10268893331) (lf 9371810780636921724982) (lf 10268893331) (lf 10268893331)) (node (lf 1441187619047604256) (lf 76971719786508) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1613989) (lf 3408255)) (node (node (lf 6509830161) (lf 8043699256020504772672) (lf 6509830161) (lf 6509830161)) (node (lf 120410416455883) (lf 882798995385647146) (lf 120410416455883) (lf 120410416455883)) (lf 1007675) (lf 1008911878976176192))) (node (node (node (lf 13221568645) (lf 1008889887468552216) (lf 13221568645) (lf 13221568645)) (node (lf 4228259887) (lf 7674476113383164837896) (lf 4228259887) (lf 4228259887)) (node (lf 1794259) (lf 91265370996768) (lf 1794259) (lf 1794259)) (lf 3326247)) (node (node (lf 1695903) (lf 864785690750566444) (lf 1695903) (lf 1695903)) (node (lf 135802505322647) (lf 7674638242969750470664) (lf 135802505322647) (lf 135802505322647)) (node (lf 794717) (lf 855785096081817648) (lf 794717) (lf 794717)) (lf 3490133)) (node (node (lf 101715094446217) (lf 954863184614424630) (lf 101715094446217) (lf 101715094446217)) (node (lf 5033746499) (lf 101164465717260) (lf 5033746499) (lf 5033746499)) (lf 1648378493358686254) (lf 83571944390680)) (node (node (lf 2751766563) (lf 1144019866925072448) (lf 2751766563) (lf 2751766563)) (node (lf 59928820162573) (lf 891820488291565636) (lf 59928820162573) (lf 59928820162573)) (lf 140204310257855) (lf 139647305891912))) (node (node (node (lf 1122313) (lf 1008906378532012072) (lf 1122313) (lf 1122313)) (node (lf 16040452263) (lf 6051207670890045292552) (lf 16040452263) (lf 16040452263)) (node (lf 120960574849172) (lf 107758045659168) (lf 120960574849172) (lf 120960574849172)) (lf 3424565)) (node (node (lf 14026940557) (lf 8043699245025388494892) (lf 14026940557) (lf 14026940557)) (node (lf 11585104749883086422042) (lf 8781532959386884407304) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12913288357932668928030) (lf 1071961177267748926) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3440993)) (node (node (lf 119857371897994) (lf 105559961894970) (lf 119857371897994) (lf 119857371897994)) (node (lf 117111747289221) (lf 101165405732890) (lf 117111747289221) (lf 117111747289221)) (lf 2105521) (lf 864791193073483830)) (node (node (lf 88859811120685952352403462) (lf 139646433280072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 990906280989769868) (lf 101165136347158) (lf 990906280989769868) (lf 990906280989769868)) (lf 3293443) (lf 9329115238)))) (node (node (node (node (lf 548883) (lf 918817891968040984) (lf 548883) (lf 548883)) (node (lf 11745452195) (lf 1144030862041202772) (lf 11745452195) (lf 11745452195)) (node (lf 16040714443) (lf 855768595756744730) (lf 16040714443) (lf 16040714443)) (lf 3260687)) (node (node (lf 1155085) (lf 8053653544) (lf 1155085) (lf 1155085)) (node (lf 483379) (lf 792708304429383688) (lf 483379) (lf 483379)) (node (lf 53332287234073) (lf 891802892078989348) (lf 53332287234073) (lf 53332287234073)) (lf 3547567)) (node (node (lf 83572884127876) (lf 954863182198292534) (lf 83572884127876) (lf 83572884127876)) (node (lf 140200551833775) (lf 909808497985142796) (lf 140200551833775) (lf 140200551833775)) (node (lf 12986944728738600517712) (lf 999903577189843006) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3539321)) (node (node (lf 6375858207) (lf 123152148201530) (lf 6375858207) (lf 6375858207)) (node (lf 44535120437257) (lf 936838892379308068) (lf 44535120437257) (lf 44535120437257)) (lf 8523800679) (lf 6845579275))) (node (node (node (lf 1597603) (lf 83569729404952) (lf 1597603) (lf 1597603)) (node (lf 103915460059277) (lf 101164466003980) (lf 103915460059277) (lf 103915460059277)) (node (lf 15101206735) (lf 101165405241370) (lf 15101206735) (lf 15101206735)) (lf 3522845)) (node (node (lf 1187979) (lf 1144037459110920232) (lf 1187979) (lf 1187979)) (node (lf 11437512780695877238806) (lf 7010510420318724866056) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999920078253867210) (lf 855775194571587622) (lf 999920078253867210) (lf 999920078253867210)) (lf 3342667)) (node (node (lf 12282159251) (lf 1008906378532159542) (lf 12282159251) (lf 12282159251)) (node (lf 141300197744825) (lf 828753600296828940) (lf 141300197744825) (lf 141300197744825)) (lf 61029808136231) (lf 9060024331)) (node (node (lf 1335331) (lf 8043735284817523802176) (lf 1335331) (lf 1335331)) (node (lf 14698520779) (lf 891809493175287856) (lf 14698520779) (lf 14698520779)) (lf 2105565) (lf 1144019866924613643))) (node (node (node (lf 11074183301) (lf 94561892663336) (lf 11074183301) (lf 11074183301)) (node (lf 7449468971) (lf 81372987523080) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 891809487940616224) (lf 14698569875) (lf 14698569875)) (lf 3244331)) (node (node (lf 1140957193) (lf 1008900880973905964) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651826838) (lf 882806691161735176) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853205) (lf 1071957878195994672) (lf 14832853205) (lf 14832853205)) (lf 3277145)) (node (node (lf 101165338640520) (lf 9371927874227233570870) (lf 101165338640520) (lf 101165338640520)) (node (lf 13624729795) (lf 891789697939456012) (lf 13624729795) (lf 13624729795)) (lf 1958095) (lf 9060286504)) (node (node (lf 11611185315) (lf 112158239719496) (lf 11611185315) (lf 11611185315)) (node (lf 114912724082885) (lf 1071964473386713156) (lf 114912724082885) (lf 114912724082885)) (lf 1153061708849987774) (lf 116557293076564))) (node (node (node (lf 79791760533807327459983364) (lf 105557411708968) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 35737416605737) (lf 7231799291609604079624) (lf 35737416605737) (lf 35737416605737)) (node (lf 14966907031) (lf 114355115524128) (lf 14966907031) (lf 14966907031)) (lf 3359031)) (node (node (lf 936845489248239752) (lf 8043735273822407524396) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 35738356244535) (lf 909801897425715208) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321423) (lf 107764488273988) (lf 15101321423) (lf 15101321423)) (lf 3457383)) (node (node (lf 6241394715) (lf 116553870278714) (lf 6241394715) (lf 6241394715)) (node (lf 1630279) (lf 936833394821169178) (lf 1630279) (lf 1630279)) (lf 1007735) (lf 954863185889493046)) (node (node (lf 100066766635142) (lf 8265123241897275113548) (lf 100066766635142) (lf 100066766635142)) (node (lf 5436465227) (lf 828753600967917590) (lf 5436465227) (lf 5436465227)) (lf 3514795) (lf 83566776352792)))) (node (node (node (node (lf 1138821) (lf 83570937249816) (lf 1138821) (lf 1138821)) (node (lf 26941055131661) (lf 9371954915616207143002) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092566125297862) (lf 828752501724708890) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3211543)) (node (node (lf 774698310208405636) (lf 1008918473160097832) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282388643) (lf 909801896485847048) (lf 12282388643) (lf 12282388643)) (node (lf 12691900407449987383320) (lf 828759099599880230) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3211591)) (node (node (lf 116558232961156) (lf 1144014369366425654) (lf 116558232961156) (lf 116558232961156)) (node (lf 1144019871287656606) (lf 1071938084570775564) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 123710025212113) (lf 936856480538820676) (lf 123710025212113) (lf 123710025212113)) (lf 3391869)) (node (node (lf 12819095703) (lf 139646433427514) (lf 12819095703) (lf 12819095703)) (node (lf 12101460473106039095304) (lf 855775198598119462) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 17114783927) (lf 139646432919559))) (node (node (node (lf 2483101701) (lf 918817894920978456) (lf 2483101701) (lf 2483101701)) (node (lf 846773498580123812) (lf 630578716770140168) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 15101206673) (lf 7674755346455666966554) (lf 15101206673) (lf 15101206673)) (lf 3195173)) (node (node (lf 1695889) (lf 7084369473998944649260) (lf 1695889) (lf 1695889)) (node (lf 105015777091751) (lf 747672310840082440) (lf 105015777091751) (lf 105015777091751)) (node (lf 999919527894007962) (lf 7674737338654227218470) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178833)) (node (node (lf 18143619768329) (lf 7822338321638029361206) (lf 18143619768329) (lf 18143619768329)) (node (lf 9445602264933595545776) (lf 765688908372852748) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1949866) (lf 83571943735320)) (node (node (lf 11208532131) (lf 9371900858127027437632) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 104465953882174) (lf 1679437) (lf 1679437)) (lf 2089087) (lf 116557292929096))) (node (node (node (lf 73735) (lf 94566053412904) (lf 73735) (lf 73735)) (node (lf 11879702699) (lf 101165002981384) (lf 11879702699) (lf 11879702699)) (node (lf 1531274456545771588) (lf 108863999754272) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 3391789)) (node (node (lf 2214731785) (lf 864785694508711980) (lf 2214731785) (lf 2214731785)) (node (lf 12886417590) (lf 1071957875511640072) (lf 12886417590) (lf 12886417590)) (node (lf 14832804045) (lf 882802289893998640) (lf 14832804045) (lf 14832804045)) (lf 3490139)) (node (node (lf 6107160603) (lf 100063612026934) (lf 6107160603) (lf 6107160603)) (node (lf 1613893) (lf 747680011448008726) (lf 1613893) (lf 1613893)) (lf 17114718415) (lf 9328967720)) (node (node (lf 30239321546787) (lf 1144030862041055304) (lf 30239321546787) (lf 30239321546787)) (node (lf 112713566560397) (lf 936859783100235850) (lf 112713566560397) (lf 112713566560397)) (lf 17249067201) (lf 119855827959898))) (node (node (node (lf 684626317392527492) (lf 123151745237032) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11215908654132681342992) (lf 8191029983444245594120) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122059885166742) (lf 7305658340891777351716) (lf 122059885166742) (lf 122059885166742)) (lf 3359035)) (node (node (lf 10134659219) (lf 9371900847131911159852) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956079) (lf 8781650052977196253192) (lf 69823350956079) (lf 69823350956079)) (node (lf 14967070927) (lf 1071965575314260038) (lf 14967070927) (lf 14967070927)) (lf 3285391)) (node (node (lf 156136825372684) (lf 139646433034298) (lf 156136825372684) (lf 156136825372684)) (node (lf 98531217785703672605851654) (lf 96766955749408) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1007667) (lf 100064618659894)) (node (node (lf 22542605918217) (lf 1008918473562914892) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302214727) (lf 792716003695263766) (lf 5302214727) (lf 5302214727)) (lf 3211529) (lf 83569729142808))))) (node (node (node (node (node (lf 155653) (lf 7084369463003828371480) (lf 155653) (lf 155653)) (node (lf 1333091880732491784) (lf 8265123246295321624660) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7449862223) (lf 7453367393773962166294) (lf 7449862223) (lf 7449862223)) (lf 3178765)) (node (node (lf 221195) (lf 105561169854504) (lf 221195) (lf 221195)) (node (lf 106114751766673) (lf 6493947543058389352456) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287332425) (lf 792723700276658212) (lf 53332287332425) (lf 53332287332425)) (lf 3244351)) (node (node (lf 12013723795) (lf 1008900882584829996) (lf 12013723795) (lf 12013723795)) (node (lf 69823216672815) (lf 747678911399510028) (lf 69823216672815) (lf 69823216672815)) (node (lf 9371954918371161129118) (lf 7305793463174249873470) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3252619)) (node (node (lf 4228128799) (lf 1008922871206674490) (lf 4228128799) (lf 4228128799)) (node (lf 44535120453701) (lf 111060607123488) (lf 44535120453701) (lf 44535120453701)) (lf 2023603) (lf 9060286522))) (node (node (node (lf 1335431) (lf 8043645190834743672856) (lf 1335431) (lf 1335431)) (node (lf 59926403915789) (lf 1144037459110969440) (lf 59926403915789) (lf 59926403915789)) (node (lf 101553310987325458780586000) (lf 765696604954247194) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3408153)) (node (node (lf 647185) (lf 116556286296104) (lf 647185) (lf 647185)) (node (lf 20669939748) (lf 828752500516749320) (lf 20669939748) (lf 20669939748)) (node (lf 104576584825608357357895706) (lf 882806693175001126) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3408201)) (node (node (lf 10256524826167014998022) (lf 8265006136212335362102) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 35738356162593) (lf 828747003226963980) (lf 35738356162593) (lf 35738356162593)) (node (lf 1153045214564942032) (lf 8191291226307494019142) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3539325)) (node (node (lf 4362346521) (lf 105561169920064) (lf 4362346521) (lf 4362346521)) (node (lf 99739700883462732043010058) (lf 91269397938214) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 25233924184) (lf 105562444988480))) (node (node (node (lf 9463472261) (lf 981868289704280088) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 7231754255613330292744) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 792724797103849504) (lf 14698586323) (lf 14698586323)) (lf 3227943)) (node (node (lf 1433735) (lf 8264961094718503436332) (lf 1433735) (lf 1433735)) (node (lf 105015642841239) (lf 828759097586614280) (lf 105015642841239) (lf 105015642841239)) (node (lf 761947) (lf 855785095679164458) (lf 761947) (lf 761947)) (lf 3375445)) (node (node (lf 84122774184073) (lf 8043735279319965663286) (lf 84122774184073) (lf 84122774184073)) (node (lf 1597507) (lf 891813890684928012) (lf 1597507) (lf 1597507)) (lf 200118431744044) (lf 954846692946640920)) (node (node (lf 12013887651) (lf 9371954901322555981888) (lf 12013887651) (lf 12013887651)) (node (lf 59928551710733) (lf 12349243480) (lf 59928551710733) (lf 59928551710733)) (lf 14093884496544365527102) (lf 9060532296))) (node (node (node (lf 1237127) (lf 918834384642424872) (lf 1237127) (lf 1237127)) (node (lf 12819226795) (lf 999880490264281096) (lf 12819226795) (lf 12819226795)) (node (lf 120960574963860) (lf 999903577189629984) (lf 120960574963860) (lf 120960574963860)) (lf 3309873)) (node (node (lf 5436219409) (lf 94564845682732) (lf 5436219409) (lf 5436219409)) (node (lf 34638576050203) (lf 7453367386077380771848) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701903) (lf 891817192172601406) (lf 69825498701903) (lf 69825498701903)) (lf 3318163)) (node (node (lf 85232590957989897410068490) (lf 954868679756480570) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13758931139) (lf 738675011216506906) (lf 13758931139) (lf 13758931139)) (lf 17248936145) (lf 94567060521004)) (node (node (lf 88858040197222780681601030) (lf 123153356161096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121509793800333) (lf 693636808134836246) (lf 121509793800333) (lf 121509793800333)) (lf 3195139) (lf 1144037459715145824)))) (node (node (node (node (lf 286731) (lf 9371765728147973521432) (lf 286731) (lf 286731)) (node (lf 10994520702000933650442) (lf 1008922872817385556) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16040730831) (lf 7674755344256643710998) (lf 16040730831) (lf 16040730831)) (lf 3162383)) (node (node (lf 1269899) (lf 119852807815208) (lf 1269899) (lf 1269899)) (node (lf 864788446912544912) (lf 8191047997842755108872) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48933972287513) (lf 101166076330020) (lf 48933972287513) (lf 48933972287513)) (lf 3440961)) (node (node (lf 7748434236364146507923) (lf 864791188308705334) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200686117047) (lf 855765302456598540) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332689952801) (lf 891817185730150462) (lf 53332689952801) (lf 53332689952801)) (lf 3449251)) (node (node (lf 6375596059) (lf 1008926169741606970) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453641) (lf 747687708029403172) (lf 44535120453641) (lf 44535120453641)) (lf 8523817079) (lf 116557292929082))) (node (node (node (lf 1597579) (lf 954846689523990552) (lf 1597579) (lf 1597579)) (node (lf 103915728511147) (lf 738667312957390860) (lf 103915728511147) (lf 103915728511147)) (node (lf 12396644407632368042000) (lf 891813891624452122) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 3391773)) (node (node (lf 647199) (lf 1144034160575987752) (lf 647199) (lf 647199)) (node (lf 34638307581975) (lf 8781388844198808289288) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066955) (lf 101166210547750) (lf 122610245066955) (lf 122610245066955)) (lf 3195211)) (node (node (lf 100615985504407) (lf 918834384642572342) (lf 100615985504407) (lf 100615985504407)) (node (lf 175926222913568) (lf 6125057699778824273932) (lf 175926222913568) (lf 175926222913568)) (lf 1605796) (lf 3441023)) (node (node (lf 6510092321) (lf 8265060184905422045248) (lf 6510092321) (lf 6510092321)) (node (lf 13893214411) (lf 93468421193770) (lf 13893214411) (lf 13893214411)) (lf 1007725) (lf 105562176946240))) (node (node (node (lf 10000375941) (lf 83570937610264) (lf 10000375941) (lf 10000375941)) (node (lf 7449485359) (lf 630578720528236552) (lf 7449485359) (lf 7449485359)) (node (lf 1728707) (lf 101166478606368) (lf 1728707) (lf 1728707)) (lf 3457321)) (node (node (lf 1695919) (lf 94562832302124) (lf 1695919) (lf 1695919)) (node (lf 7010591510958326464662) (lf 792708307113869320) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761941) (lf 882806693846089776) (lf 761941) (lf 761941)) (lf 3539285)) (node (node (lf 84122707067016) (lf 9371900852629469298742) (lf 84122707067016) (lf 84122707067016)) (node (lf 13356277955) (lf 855760900920426508) (lf 13356277955) (lf 13356277955)) (lf 1648386740299874350) (lf 1143997877296545816)) (node (node (lf 3020234789) (lf 981896874993221704) (lf 3020234789) (lf 3020234789)) (node (lf 59928551661581) (lf 909834886801080388) (lf 59928551661581) (lf 59928551661581)) (lf 140203773386943) (lf 112159246565452))) (node (node (node (lf 40134926016521) (lf 100062403674152) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040583343) (lf 6124994647185017716744) (lf 16040583343) (lf 16040583343)) (node (lf 14967005383) (lf 108857557303328) (lf 14967005383) (lf 14967005383)) (lf 3473717)) (node (node (lf 11879456905) (lf 8265060173910305767468) (lf 11879456905) (lf 11879456905)) (node (lf 12953559213) (lf 7674737322161552801800) (lf 12953559213) (lf 12953559213)) (node (lf 12913288357382577569822) (lf 891820490707484740) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3490145)) (node (node (lf 119857170497674) (lf 105561169854522) (lf 119857170497674) (lf 119857170497674)) (node (lf 13758931077) (lf 855768601528352794) (lf 13758931077) (lf 13758931077)) (lf 1712305) (lf 864791193341919286)) (node (node (lf 100617059360931) (lf 139646433427528) (lf 100617059360931) (lf 100617059360931)) (node (lf 990904631520952460) (lf 855766396733489174) (lf 990904631520952460) (lf 990904631520952460)) (lf 3318163) (lf 139647037456486)))) (node (node (node (node (lf 548899) (lf 954846689523875864) (lf 548899) (lf 548899)) (node (lf 783720904639398026) (lf 1144030862041350228) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972615) (lf 84668301180954) (lf 14966972615) (lf 14966972615)) (lf 3293455)) (node (node (lf 5167751181) (lf 139646433034280) (lf 5167751181) (lf 5167751181)) (node (lf 417827) (lf 101164196823048) (lf 417827) (lf 417827)) (node (lf 66526963769369) (lf 936838888352776228) (lf 66526963769369) (lf 66526963769369)) (lf 3195205)) (node (node (lf 954846693886673028) (lf 981884780365168694) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 140200551833759) (lf 936830095749414924) (lf 140200551833759) (lf 140200551833759)) (node (lf 12986944728738600517664) (lf 7674737355146901635140) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3187075)) (node (node (lf 10671579287) (lf 123153356161082) (lf 10671579287) (lf 10671579287)) (node (lf 48933166948361) (lf 90169886310436) (lf 48933166948361) (lf 48933166948361)) (lf 8523800631) (lf 9060679738))) (node (node (node (lf 7158066364012550996100) (lf 83570937364504) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915728511141) (lf 101166210834470) (lf 103915728511141) (lf 103915728511141)) (node (lf 15101206733) (lf 855768597501820954) (lf 15101206733) (lf 15101206733)) (lf 3178785)) (node (node (lf 1187975) (lf 8053899304) (lf 1187975) (lf 1187975)) (node (lf 105015777091763) (lf 7231871349203642138632) (lf 105015777091763) (lf 105015777091763)) (node (lf 999920078253867162) (lf 7305793449980110340134) (lf 999920078253867162) (lf 999920078253867162)) (lf 3391821)) (node (node (lf 12282224791) (lf 100062403821622) (lf 12282224791) (lf 12282224791)) (node (lf 106115557171377) (lf 747674509863337996) (lf 106115557171377) (lf 106115557171377)) (lf 13208400242012121219142) (lf 100064618266635)) (node (node (lf 2617548835) (lf 8265096213702441074752) (lf 2617548835) (lf 2617548835)) (node (lf 14698537163) (lf 909823891684802608) (lf 14698537163) (lf 14698537163)) (lf 2105533) (lf 1144019867797536832))) (node (node (node (lf 13221666949) (lf 94562832187432) (lf 13221666949) (lf 13221666949)) (node (lf 4228243495) (lf 738671711876317192) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 96762929217568) (lf 1744981) (lf 1744981)) (lf 3260715)) (node (node (lf 2214731789) (lf 94566053527596) (lf 2214731789) (lf 2214731789)) (node (lf 9076653868811560468630) (lf 891813890416492552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853197) (lf 7305766433879904206896) (lf 14832853197) (lf 14832853197)) (lf 3359067)) (node (node (lf 101165338624136) (lf 1008906378935009334) (lf 101165338624136) (lf 101165338624136)) (node (lf 14161600707) (lf 7674755338759085572108) (lf 14161600707) (lf 14161600707)) (lf 1958063) (lf 116557292929064)) (node (node (lf 11611185285) (lf 1144026463994478664) (lf 11611185285) (lf 11611185285)) (node (lf 121510062301387) (lf 936857584076980294) (lf 121510062301387) (lf 121510062301387)) (lf 1153061708313116862) (lf 116557293224020))) (node (node (node (lf 79791760605864921497911300) (lf 4832313384) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 35737416572945) (lf 7305586267904576503816) (lf 35737416572945) (lf 35737416572945)) (node (lf 16577716375) (lf 130849266401312) (lf 16577716375) (lf 16577716375)) (lf 3408183)) (node (node (lf 1204243) (lf 8265096202707324796972) (lf 1204243) (lf 1204243)) (node (lf 69823350956091) (lf 936823495189987336) (lf 69823350956091) (lf 69823350956091)) (node (lf 17114603743) (lf 1071964475802632260) (lf 17114603743) (lf 17114603743)) (lf 3178861)) (node (node (lf 6241394701) (lf 119852807815226) (lf 6241394701) (lf 6241394701)) (node (lf 56629748359235) (lf 84672328171546) (lf 56629748359235) (lf 56629748359235)) (lf 974931) (lf 981884783653765174)) (node (node (lf 100067236438150) (lf 981896875798642764) (lf 100067236438150) (lf 100067236438150)) (node (lf 5436465223) (lf 747680007421476886) (lf 5436465223) (lf 5436465223)) (lf 3547567) (lf 864774695634141208)))) (node (node (node (node (lf 1204357) (lf 1143997876692008984) (lf 1204357) (lf 1204357)) (node (lf 59926403964941) (lf 119854821326938) (lf 59926403964941) (lf 59926403964941)) (node (lf 1712209) (lf 738675007189975066) (lf 1712209) (lf 1712209)) (lf 3227927)) (node (node (lf 918813498284261508) (lf 112158239719464) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12282388627) (lf 936823494652723208) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 7305703377987562766374) (lf 1794139) (lf 1794139)) (lf 3227975)) (node (node (lf 116558434312324) (lf 864791188845625398) (lf 116558434312324) (lf 116558434312324)) (node (lf 1144019871287591070) (lf 7231799293808627335180) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 141302345490641) (lf 999906875724726340) (lf 141302345490641) (lf 141302345490641)) (lf 3416479)) (node (node (lf 14966579351) (lf 918839882200711232) (lf 14966579351) (lf 14966579351)) (node (lf 12101460473106039078920) (lf 882796796362391590) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 2023607) (lf 139647037456442))) (node (node (node (lf 4630585349) (lf 9371864807339775852568) (lf 4630585349) (lf 4630585349)) (node (lf 792728653582860428) (lf 6051162634893771505672) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1008921229322190992) (lf 909811793030365210) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3227941)) (node (node (lf 1302667) (lf 819749695013699628) (lf 1302667) (lf 1302667)) (node (lf 105015777091735) (lf 8191102041038283653128) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810525) (lf 891803991590617126) (lf 1810525) (lf 1810525)) (lf 3211601)) (node (node (lf 48930482233367) (lf 8043699250522946633782) (lf 48930482233367) (lf 48930482233367)) (node (lf 1153027620231151800) (lf 7674638245168773726220) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15973564586) (lf 819738704125280280)) (node (node (lf 11476967587) (lf 8265123235300205346880) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921925) (lf 107764488765508) (lf 44535388921925) (lf 44535388921925)) (lf 69826438225983) (lf 119855827861576))) (node (node (node (lf 188423) (lf 1144008871808172072) (lf 188423) (lf 188423)) (node (lf 11879702695) (lf 882786899952435208) (lf 11879702695) (lf 11879702695)) (node (lf 1531274456747122756) (lf 114361557975072) (lf 1531274456747122756) (lf 1531274456747122756)) (lf 3457325)) (node (node (lf 3288473609) (lf 9371810775139363586092) (lf 3288473609) (lf 3288473609)) (node (lf 105565532897432) (lf 7674701293364533772296) (lf 105565532897432) (lf 105565532897432)) (node (lf 1008927827197329612) (lf 891809489148756016) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3539291)) (node (node (lf 3959644179) (lf 1144014369366786102) (lf 3959644179) (lf 3959644179)) (node (lf 46734412161093) (lf 101165137297430) (lf 46734412161093) (lf 46734412161093)) (lf 17114718383) (lf 9060679720)) (node (node (lf 30239724216359) (lf 1008926169741606984) (lf 30239724216359) (lf 30239724216359)) (node (lf 121509793849485) (lf 111060607238218) (lf 121509793849485) (lf 121509793849485)) (lf 2105569) (lf 119856096542810))) (node (node (node (lf 79174032212100) (lf 8053538856) (lf 79174032212100) (lf 79174032212100)) (node (lf 11215908654132681310224) (lf 8781325793804024987656) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 135254830104726) (lf 747687704002871332) (lf 135254830104726) (lf 135254830104726)) (lf 3391803)) (node (node (lf 10403094675) (lf 8265123224305089069100) (lf 10403094675) (lf 10403094675)) (node (lf 69823350956063) (lf 675621317361451020) (lf 69823350956063) (lf 69823350956063)) (node (lf 17114587355) (lf 936859785516154954) (lf 17114587355) (lf 17114587355)) (lf 3309935)) (node (node (lf 156136825421836) (lf 1008918473160097850) (lf 156136825421836) (lf 156136825421836)) (node (lf 12027736542807803314182) (lf 12349243424) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 811059) (lf 100064618807350)) (node (node (lf 26940786663433) (lf 1008918474770874444) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989323) (lf 882806692101259286) (lf 6375989323) (lf 6375989323)) (lf 3227913) (lf 83570937102360))))) (node (node (node (node (node (lf 286725) (lf 819738699897421848) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 981901275053113428) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 7674728322658879438870) (lf 14027448523) (lf 14027448523)) (lf 3195149)) (node (node (lf 352267) (lf 1144019866924613672) (lf 352267) (lf 352267)) (node (lf 12953460909) (lf 828747002958528520) (lf 12953460909) (lf 12953460909)) (node (lf 66526963769429) (lf 855785095276511268) (lf 66526963769429) (lf 66526963769429)) (lf 3350935)) (node (node (lf 14161207443) (lf 9371954890327439704108) (lf 14161207443) (lf 14161207443)) (node (lf 96114251527134608588390430) (lf 765693309909024780) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1843297) (lf 7674728344649111994430) (lf 1843297) (lf 1843297)) (lf 3375481)) (node (node (lf 6375612447) (lf 116555078336570) (lf 6375612447) (lf 6375612447)) (node (lf 48933166964805) (lf 114359142055968) (lf 48933166964805) (lf 48933166964805)) (lf 1728691) (lf 9328721978))) (node (node (node (lf 1597575) (lf 8265006119719660945432) (lf 1597575) (lf 1597575)) (node (lf 11068532857727317475340) (lf 1144037459111116896) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12396576851988690042896) (lf 828759098794573850) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3490073)) (node (node (lf 253963) (lf 1144030862041055272) (lf 253963) (lf 253963)) (node (lf 2523172) (lf 7305649318299359805448) (lf 2523172) (lf 2523172)) (node (lf 104576584816600607743361050) (lf 891813892429758502) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3457353)) (node (node (lf 10256632915856673923078) (lf 864791190858891318) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 175926223028272) (lf 693631314334793740) (lf 175926223028272) (lf 175926223028272)) (node (lf 140752589668560) (lf 999907975236354118) (lf 140752589668560) (lf 140752589668560)) (lf 3359103)) (node (node (lf 6509830169) (lf 1144019866924679232) (lf 6509830169) (lf 6509830169)) (node (lf 12175202411205714526218) (lf 1071947980712296486) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1040507) (lf 954868683447631936))) (node (node (node (lf 10000343173) (lf 9371927857734559154200) (lf 10000343173) (lf 10000343173)) (node (lf 3288719403) (lf 7305541231908302716936) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 101166210138144) (lf 14295916739) (lf 14295916739)) (lf 3260711)) (node (node (lf 1695879) (lf 819749698234925100) (lf 1695879) (lf 1695879)) (node (lf 105015642742935) (lf 7231916385199915925512) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321749) (lf 101166478983210) (lf 6510321749) (lf 6510321749)) (lf 3391829)) (node (node (lf 101715094462613) (lf 8265096208204882935862) (lf 101715094462613) (lf 101715094462613)) (node (lf 4765294659) (lf 909828289194442764) (lf 4765294659) (lf 4765294659)) (lf 1957999) (lf 1008889888475185176)) (node (node (lf 801734203301724323) (lf 105561170165824) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 59928820162629) (lf 891817189756682302) (lf 59928820162629) (lf 59928820162629)) (lf 140204310388959) (lf 9060679752))) (node (node (node (lf 1368199) (lf 954863182198259752) (lf 1368199) (lf 1368199)) (node (lf 16040452267) (lf 5682272789415183171592) (lf 16040452267) (lf 16040452267)) (node (lf 117112082825364) (lf 891820483057057824) (lf 117112082825364) (lf 117112082825364)) (lf 3375413)) (node (node (lf 9731940489) (lf 94566053642284) (lf 9731940489) (lf 9731940489)) (node (lf 11585104751532957909034) (lf 7674728314962298044424) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825498701855) (lf 936853188446388286) (lf 69825498701855) (lf 69825498701855)) (lf 3342687)) (node (node (lf 86871821664394) (lf 981890277923356730) (lf 86871821664394) (lf 86871821664394)) (node (lf 14295802051) (lf 747682210471264282) (lf 14295802051) (lf 14295802051)) (lf 16040730801) (lf 100059450884107)) (node (node (lf 88859811084653856798556166) (lf 1144037459110920264) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 990906280989769924) (lf 7010456384819777716246) (lf 990906280989769924) (lf 990906280989769924)) (lf 3252619) (lf 8053899271)))) (node (node (node (node (lf 548875) (lf 864774695634288664) (lf 548875) (lf 548875)) (node (lf 11745468587) (lf 9371954912317672259668) (lf 11745468587) (lf 11745468587)) (node (lf 13893198023) (lf 747682203089240090) (lf 13893198023) (lf 13893198023)) (lf 3211535)) (node (node (lf 1400971) (lf 123151745351720) (lf 1400971) (lf 1400971)) (node (lf 1466419) (lf 738665108095631368) (lf 1466419) (lf 1466419)) (node (lf 66526426865689) (lf 1071957877390688292) (lf 66526426865689) (lf 66526426865689)) (lf 3506497)) (node (node (lf 117108257235091) (lf 100060390441014) (lf 117108257235091) (lf 117108257235091)) (node (lf 140200686117039) (lf 882786900220870668) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332555800609) (lf 936853182003937342) (lf 53332555800609) (lf 53332555800609)) (lf 3473785)) (node (node (lf 4228112407) (lf 119854821228602) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964745) (lf 792723704303190052) (lf 48933166964745) (lf 48933166964745)) (lf 8121147495) (lf 116553870163979))) (node (node (node (lf 1335443) (lf 981868287690866712) (lf 1335443) (lf 1335443)) (node (lf 103915460059301) (lf 747674512212148236) (lf 103915460059301) (lf 103915460059301)) (node (lf 123709085573325) (lf 909828290133966874) (lf 123709085573325) (lf 123709085573325)) (lf 3440925)) (node (node (lf 647215) (lf 123152148201512) (lf 647215) (lf 647215)) (node (lf 11437512784544503578662) (lf 6494001586253917896712) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066907) (lf 999900283486847014) (lf 122610245066907) (lf 122610245066907)) (lf 3244363)) (node (node (lf 10671562903) (lf 954863182198407222) (lf 10671562903) (lf 10671562903)) (node (lf 106115691421881) (lf 828752500785184780) (lf 106115691421881) (lf 106115691421881)) (lf 61029808365639) (lf 3506559)) (node (node (lf 53330676293657) (lf 918839885153534016) (lf 53330676293657) (lf 53330676293657)) (node (lf 120410282221763) (lf 101166882127920) (lf 120410282221763) (lf 120410282221763)) (lf 893021) (lf 105562445381696))) (node (node (node (lf 11074117765) (lf 1143997876692516888) (lf 11074117765) (lf 11074117765)) (node (lf 3154468903) (lf 8781280757807751200776) (lf 3154468903) (lf 3154468903)) (node (lf 1728659) (lf 93464394285088) (lf 1728659) (lf 1728659)) (lf 3162411)) (node (node (lf 7600842271574581133446) (lf 918828887084318764) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076653869361651925142) (lf 8781442887394336833544) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761933) (lf 891813893100847152) (lf 761933) (lf 761933)) (lf 3178841)) (node (node (lf 101165338640532) (lf 8265123229802647207990) (lf 101165338640532) (lf 101165338640532)) (node (lf 13624713411) (lf 7674728317161321299980) (lf 13624713411) (lf 13624713411)) (lf 13503584176538181550126) (lf 100064618266664)) (node (node (lf 2751766533) (lf 1008918473160097864) (lf 2751766533) (lf 2751766533)) (node (lf 100344827939107644646129676) (lf 936856484565352516) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1153061708850118878) (lf 981901276328181844))) (node (node (node (lf 40134926082057) (lf 100063611633704) (lf 40134926082057) (lf 40134926082057)) (node (lf 8781505959783715651750) (lf 6493929528659879837704) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14967005335) (lf 936859778536783904) (lf 14967005335) (lf 14967005335)) (lf 3506485)) (node (node (lf 14026940553) (lf 918828888829296684) (lf 14026940553) (lf 14026940553)) (node (lf 12886450348) (lf 891787498916200456) (lf 12886450348) (lf 12886450348)) (node (lf 15101321435) (lf 909834889216999492) (lf 15101321435) (lf 15101321435)) (lf 3514795)) (node (node (lf 981871590588432522) (lf 1144019866924613690) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14295801989) (lf 882790199292624922) (lf 14295801989) (lf 14295801989)) (lf 17248690353) (lf 100064618414134)) (node (node (lf 819750800901554310) (lf 8265096220299510841420) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 990906280989720716) (lf 82469277925398) (lf 990906280989720716) (lf 990906280989720716)) (lf 3350935) (lf 139647037456504)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981868287690752024) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 1008926170144309338) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 6125057707475405668378) (lf 16040714439) (lf 16040714439)) (lf 3326223)) (node (node (lf 81000834017446539126980612) (lf 954875276826345512) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 417811) (lf 882780298318970888) (lf 417811) (lf 417811)) (node (lf 66526426767385) (lf 1071946878650351652) (lf 66526426767385) (lf 66526426767385)) (lf 3227973)) (node (node (lf 116558434312338) (lf 1008906378532044854) (lf 116558434312338) (lf 116558434312338)) (node (lf 864796144030826654) (lf 81373256417292) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12986944728738600452128) (lf 891820484265033796) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3219847)) (node (node (lf 12819095707) (lf 1144037459110920250) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852041) (lf 792724803814817830) (lf 48933703852041) (lf 48933703852041)) (lf 7986798647) (lf 8053538827))) (node (node (node (lf 1089541) (lf 1143997876692123672) (lf 1089541) (lf 1089541)) (node (lf 103915728511117) (lf 91267720216614) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085556881) (lf 7674728324857902694426) (lf 123709085556881) (lf 123709085556881)) (lf 3244321)) (node (node (lf 1302673) (lf 139646433427496) (lf 1302673) (lf 1302673)) (node (lf 101717107957927) (lf 7305658325498614562824) (lf 101717107957927) (lf 101717107957927)) (node (lf 999920078253801626) (lf 7674728331454972461094) (lf 999920078253801626) (lf 999920078253801626)) (lf 3457357)) (node (node (lf 6715326495144419672198) (lf 100063611781174) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 141300197695665) (lf 828755799320117260) (lf 141300197695665) (lf 141300197695665)) (lf 16040681643) (lf 9060532235)) (node (node (lf 2885984291) (lf 954868680964603968) (lf 2885984291) (lf 2885984291)) (node (lf 14698504387) (lf 96766956077104) (lf 14698504387) (lf 14698504387)) (lf 1810621) (lf 112155286896647))) (node (node (node (lf 13221798021) (lf 954857684640038952) (lf 13221798021) (lf 13221798021)) (node (lf 7449468967) (lf 747678911131074568) (lf 7449468967) (lf 7449468967)) (node (lf 12544200349672429731908) (lf 104465953177632) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3309867)) (node (node (lf 3288473613) (lf 1144008871808286764) (lf 3288473613) (lf 3288473613)) (node (lf 106115288719513) (lf 936849886690279432) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101305045) (lf 7305793455477668479024) (lf 15101305045) (lf 15101305045)) (lf 3391835)) (node (node (lf 1269787) (lf 1008906380142968886) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 936825694213242892) (lf 14161633475) (lf 14161633475)) (lf 17114718415) (lf 123154362794024)) (node (node (lf 94569074278532) (lf 1008922871206674504) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912724082829) (lf 108861583982662) (lf 114912724082829) (lf 114912724082829)) (lf 2105599) (lf 1144030862913814612))) (node (node (node (lf 79791760605869320014209030) (lf 112155286781992) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 91880723694654925561987088) (lf 7674521149379438624776) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16577519767) (lf 6494001601647080685604) (lf 16577519767) (lf 16577519767)) (lf 3424567)) (node (node (lf 1812127763) (lf 954857685848326188) (lf 1812127763) (lf 1812127763)) (node (lf 35738356211759) (lf 999873890375893000) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101321375) (lf 936857586492899398) (lf 15101321375) (lf 15101321375)) (lf 3195245)) (node (node (lf 156136825421850) (lf 123151745351738) (lf 156136825421850) (lf 156136825421850)) (node (lf 56630151028807) (lf 90169885884448) (lf 56630151028807) (lf 56630151028807)) (lf 974899) (lf 1008906381149601846)) (node (node (lf 819750800901554310) (lf 981896877006602316) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6376005711) (lf 828759098526138390) (lf 6376005711) (lf 6376005711)) (lf 3383707) (lf 83567715876888)))) (node (node (node (node (lf 1335429) (lf 864774696171208728) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 1144034160576086106) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412361) (lf 828753601236353050) (lf 53331750412361) (lf 53331750412361)) (lf 3277079)) (node (node (lf 918828891648401546) (lf 1144026463994478632) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 100067571941522) (lf 74772696530952) (lf 100067571941522) (lf 100067571941522)) (node (lf 52232909840411) (lf 7674638259462424887334) (lf 52232909840411) (lf 52232909840411)) (lf 3260743)) (node (node (lf 1237015) (lf 7527136373262611120182) (lf 1237015) (lf 1237015)) (node (lf 9371810785588483047582) (lf 7453160222693544607756) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1153045214564942032) (lf 1071964470836396100) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3441021)) (node (node (lf 14966841503) (lf 954868679756546112) (lf 14966841503) (lf 14966841503)) (node (lf 1663051) (lf 891803995617148966) (lf 1663051) (lf 1663051)) (lf 206716307161176) (lf 139647305891898))) (node (node (node (lf 2483134469) (lf 8265096191712208519192) (lf 2483134469) (lf 2483134469)) (node (lf 846773498580123788) (lf 6124949611188743929864) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1728595) (lf 747687700647411744) (lf 1728595) (lf 1728595)) (lf 3309861)) (node (node (lf 1433739) (lf 7527091331768779194412) (lf 1433739) (lf 1433739)) (node (lf 135802505339063) (lf 8781397851398063046664) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510321755) (lf 909818390100131878) (lf 6510321755) (lf 6510321755)) (lf 3244369)) (node (node (lf 48929945346057) (lf 8265060179407863906358) (lf 48929945346057) (lf 48929945346057)) (node (lf 1153027620231151792) (lf 792710506137124876) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1654954) (lf 83571943882776)) (node (node (lf 12013838499) (lf 981890279936835648) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921869) (lf 108864000393286) (lf 44535388921869) (lf 44535388921869)) (lf 14093884496544902529118) (lf 119856096297032))) (node (node (node (lf 319495) (lf 100059450884136) (lf 319495) (lf 319495)) (node (lf 12819243183) (lf 891794099207192584) (lf 12819243183) (lf 12819243183)) (node (lf 117112149942421) (lf 12348751904) (lf 117112149942421) (lf 117112149942421)) (lf 3178801)) (node (node (lf 5435957257) (lf 918828887084433452) (lf 5435957257) (lf 5435957257)) (node (lf 12416630936) (lf 855758701897170952) (lf 12416630936) (lf 12416630936)) (node (lf 1826911) (lf 8781541988576371720240) (lf 1826911) (lf 1826911)) (lf 3162463)) (node (node (lf 6107127827) (lf 1144014369366933558) (lf 6107127827) (lf 6107127827)) (node (lf 97926090784102505085681668) (lf 909809598033641494) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 2105583) (lf 94561892663307)) (node (node (lf 56628003282983) (lf 119854821228616) (lf 56628003282983) (lf 56628003282983)) (node (lf 121510062301381) (lf 1071967771921596490) (lf 121510062301381) (lf 121510062301381)) (lf 2105537) (lf 1144034161448697946))) (node (node (node (lf 83572078723204) (lf 139646432919592) (lf 83572078723204) (lf 83572078723204)) (node (lf 106114751783085) (lf 693629111553441800) (lf 106114751783085) (lf 106114751783085)) (node (lf 135254024700054) (lf 828755800930730020) (lf 135254024700054) (lf 135254024700054)) (lf 3440955)) (node (node (lf 12013707411) (lf 981879284820557868) (lf 12013707411) (lf 12013707411)) (node (lf 34638576148527) (lf 693635715870965772) (lf 34638576148527) (lf 34638576148527)) (node (lf 14967070879) (lf 111063023157322) (lf 14967070879) (lf 14967070879)) (lf 3342703)) (node (node (lf 1302559) (lf 112158239719482) (lf 1302559) (lf 1302559)) (node (lf 12027736546106405347334) (lf 104463537258528) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 679987) (lf 100064887242806)) (node (node (lf 26940786647049) (lf 9371954907919625748556) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731147) (lf 891813891356016662) (lf 7449731147) (lf 7449731147)) (lf 3260681) (lf 774702702684110872))))) (node (node (node (node (node (lf 548869) (lf 7527091320773662916632) (lf 548869) (lf 548869)) (node (lf 90067113590792198824411146) (lf 9371927890719907987540) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448519) (lf 882787996242837526) (lf 14027448519) (lf 14027448519)) (lf 3244301)) (node (node (lf 614411) (lf 112155286896680) (lf 614411) (lf 614411)) (node (lf 11879686289) (lf 7305604282303086018568) (lf 11879686289) (lf 11879686289)) (node (lf 53332287332377) (lf 891813892295540772) (lf 53332287332377) (lf 53332287332377)) (lf 3375425)) (node (node (lf 12013756563) (lf 94566053888044) (lf 12013756563) (lf 12013756563)) (node (lf 106115691372719) (lf 792714907673296908) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690018385) (lf 882809986475393086) (lf 53332690018385) (lf 53332690018385)) (lf 3408249)) (node (node (lf 2080595991) (lf 116556286296122) (lf 2080595991) (lf 2080595991)) (node (lf 40136939708425) (lf 9932832800) (lf 40136939708425) (lf 40136939708425)) (lf 16510501042) (lf 112155286781959))) (node (node (node (lf 1204363) (lf 864774699392434200) (lf 1204363) (lf 1204363)) (node (lf 11068532859376786243596) (lf 139646433427558) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12396644407632502292496) (lf 792718202718519322) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3277083)) (node (node (lf 385035) (lf 1008926169741606952) (lf 385035) (lf 385035)) (node (lf 1499191) (lf 7674584199774221926408) (lf 1499191) (lf 1499191)) (node (lf 122610379350171) (lf 909828290939273254) (lf 122610379350171) (lf 122610379350171)) (lf 3490121)) (node (node (lf 10256632915856606773254) (lf 864791192066850870) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 175926223028256) (lf 909804095509102604) (lf 175926223028256) (lf 175926223028256)) (node (lf 140752589652176) (lf 1071965570348023878) (lf 140752589652176) (lf 140752589652176)) (lf 3383707)) (node (node (lf 4362346513) (lf 7822338327135587500096) (lf 4362346513) (lf 4362346513)) (node (lf 12175256455500754599946) (lf 101166479474730) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1007707) (lf 981890281211904064))) (node (node (node (lf 11074084997) (lf 1008889886260592664) (lf 11074084997) (lf 11074084997)) (node (lf 3288719399) (lf 7453115184498247565320) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 936839987327189024) (lf 14295916691) (lf 14295916691)) (lf 3309863)) (node (node (lf 1433759) (lf 9371765739143089799212) (lf 1433759) (lf 1433759)) (node (lf 135802505322663) (lf 7305703361494888349704) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321741) (lf 891806190613872682) (lf 6510321741) (lf 6510321741)) (lf 3424597)) (node (node (lf 101715094462601) (lf 954863183406465078) (lf 101715094462601) (lf 101715094462601)) (node (lf 5033730115) (lf 936849886958714892) (lf 5033730115) (lf 5033730115)) (lf 69826438291503) (lf 83571944243224)) (node (node (lf 1351717) (lf 1144019866924924992) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 104463537471550) (lf 44535388872717) (lf 44535388872717)) (lf 140204310388927) (lf 139647037456456))) (node (node (node (lf 1630343) (lf 981884780365135912) (lf 1630343) (lf 1630343)) (node (lf 12819226791) (lf 675614713043927048) (lf 12819226791) (lf 12819226791)) (node (lf 990909030104334484) (lf 936856480001851424) (lf 990909030104334484) (lf 990909030104334484)) (lf 3391797)) (node (node (lf 11879456909) (lf 1144008871808401452) (lf 11879456909) (lf 11879456909)) (node (lf 11585104751532957909018) (lf 882780299661443080) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12913153249393756454942) (lf 104465953390654) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3408225)) (node (node (lf 981871590588432522) (lf 1008911876090232890) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14295867589) (lf 792718206745051162) (lf 14295867589) (lf 14295867589)) (lf 2105553) (lf 100064886734902)) (node (node (lf 88859811120685952419553286) (lf 8053899336) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 936861435992506508) (lf 693636811892932630) (lf 936861435992506508) (lf 936861435992506508)) (lf 3260675) (lf 9060679782)))) (node (node (node (node (lf 286739) (lf 83567716024344) (lf 286739) (lf 286739)) (node (lf 11611234467) (lf 116556286443604) (lf 11611234467) (lf 11611234467)) (node (lf 14966972619) (lf 101165404782618) (lf 14966972619) (lf 14966972619)) (lf 3244303)) (node (node (lf 1663115) (lf 6845693992) (lf 1663115) (lf 1663115)) (node (lf 450611) (lf 747672307484590088) (lf 450611) (lf 450611)) (node (lf 66526963769417) (lf 7674737337554715590692) (lf 66526963769417) (lf 66526963769417)) (lf 3522881)) (node (node (lf 117108257235077) (lf 918834384642457654) (lf 117108257235077) (lf 117108257235077)) (node (lf 140200686117023) (lf 891794099475628044) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332287299617) (lf 8191291221909447508030) (lf 53332287299617) (lf 53332287299617)) (lf 3506553)) (node (node (lf 6375596055) (lf 1144034160575987770) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852101) (lf 101166076821540) (lf 48933703852101) (lf 48933703852101)) (lf 8121147447) (lf 123154631229498))) (node (node (node (lf 1597587) (lf 1008889885857742872) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 792710508485935116) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448525) (lf 936849887898239002) (lf 14027448525) (lf 14027448525)) (lf 3490077)) (node (node (lf 81605370723245044590002182) (lf 123153356161064) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512784544503578646) (lf 828753600028393480) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245001371) (lf 1071957877524906022) (lf 122610245001371) (lf 122610245001371)) (lf 3293515)) (node (node (lf 12282175639) (lf 981884780365283382) (lf 12282175639) (lf 12282175639)) (node (lf 106115691389105) (lf 738667310608580620) (lf 106115691389105) (lf 106115691389105)) (lf 65428391780423) (lf 3539327)) (node (node (lf 87046201075363972919787536) (lf 9371864829330008408128) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13758980291) (lf 882802293920530480) (lf 13758980291) (lf 13758980291)) (lf 208915397443676) (lf 1144019867529101376))) (node (node (node (lf 13221601413) (lf 819749693805658152) (lf 13221601413) (lf 13221601413)) (node (lf 4228243499) (lf 693635715602530312) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 101166881308704) (lf 14698569923) (lf 14698569923)) (lf 3195179)) (node (node (lf 1187857) (lf 954857684640153644) (lf 1187857) (lf 1187857)) (node (lf 9076626847213796245654) (lf 855785093397463048) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305051) (lf 101166881636400) (lf 15101305051) (lf 15101305051)) (lf 3227993)) (node (node (lf 828746454143238280) (lf 981884782378696758) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 14161584323) (lf 7674737324360576057356) (lf 14161584323) (lf 14161584323)) (lf 2089199) (lf 100059182333963)) (node (node (lf 10773096719422698307588) (lf 112157031759944) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 100344827939109294114897932) (lf 107762072354884) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1153061708850118846) (lf 1008922874092453972))) (node (node (node (lf 79790579942186610048679940) (lf 1144014369366392872) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1450033) (lf 828744803935240200) (lf 1450033) (lf 1450033)) (node (lf 16577716423) (lf 111056580591648) (lf 16577716423) (lf 16577716423)) (lf 3522869)) (node (node (lf 14027202705) (lf 918828890037256236) (lf 14027202705) (lf 14027202705)) (node (lf 1564735) (lf 7674755336560062316552) (lf 1564735) (lf 1564735)) (node (lf 140202833862875) (lf 936856486981271620) (lf 140202833862875) (lf 140202833862875)) (lf 3539297)) (node (node (lf 2214813709) (lf 112155286896698) (lf 2214813709) (lf 2214813709)) (node (lf 954875284410613892) (lf 891797398547382298) (lf 954875284410613892) (lf 954875284410613892)) (lf 140753461969072) (lf 100064886849590)) (node (node (lf 95668720124038) (lf 954875279242330188) (lf 95668720124038) (lf 95668720124038)) (node (lf 1695823) (lf 738672808166719510) (lf 1695823) (lf 1695823)) (lf 3449251) (lf 139647305891960)))) (node (node (node (node (lf 1106053) (lf 83569729290264) (lf 1106053) (lf 1106053)) (node (lf 26941055131685) (lf 1008926171352268890) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 6493992588950267789338) (lf 16040845519) (lf 16040845519)) (lf 3162391)) (node (node (lf 112711552868493) (lf 981896874993221672) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959873587) (lf 891787497707929608) (lf 3959873587) (lf 3959873587)) (node (lf 12691792317210304249880) (lf 828755801064947750) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3162439)) (node (node (lf 954846693886673028) (lf 100063611666486) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1144019871287656622) (lf 999880490532716556) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 12986944727638820388896) (lf 8191246189211708604484) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3375485)) (node (node (lf 14966579355) (lf 8053899322) (lf 14966579355) (lf 14966579355)) (node (lf 12101460473106039095364) (lf 101166211039270) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 2089207) (lf 9329115194))) (node (node (node (lf 872488965) (lf 8265060162915189489688) (lf 872488965) (lf 872488965)) (node (lf 103915460010125) (lf 666609719791681544) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432081) (lf 891797394520850458) (lf 14027432081) (lf 14027432081)) (lf 3277089)) (node (node (lf 1433745) (lf 819749694074175532) (lf 1433745) (lf 1433745)) (node (lf 101717107957911) (lf 7674593206973476683784) (lf 101717107957911) (lf 101717107957911)) (node (lf 990912328639266970) (lf 882796792335859750) (lf 990912328639266970) (lf 990912328639266970)) (lf 3490125)) (node (node (lf 1253401) (lf 1144014369366540342) (lf 1253401) (lf 1253401)) (node (lf 869299194305118384) (lf 7674611223571009454092) (lf 869299194305118384) (lf 869299194305118384)) (lf 1949898) (lf 9060679691)) (node (node (lf 2886000675) (lf 954868682172563520) (lf 2886000675) (lf 2886000675)) (node (lf 8043708269824413548682) (lf 1071953478270435376) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 17181671612) (lf 112159246352456))) (node (node (node (lf 1105927) (lf 1008900880973791272) (lf 1105927) (lf 1105927)) (node (lf 7449600047) (lf 792714907404861448) (lf 7449600047) (lf 7449600047)) (node (lf 1531274456747122770) (lf 107764488110112) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 3326251)) (node (node (lf 5435957261) (lf 7822284272944942678060) (lf 5435957261) (lf 5435957261)) (node (lf 105565532897432) (lf 101164197281800) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101305037) (lf 7674728336952530599984) (lf 15101305037) (lf 15101305037)) (lf 3440987)) (node (node (lf 3959676955) (lf 9371954895824997842998) (lf 3959676955) (lf 3959676955)) (node (lf 945866985711370435) (lf 82473304457238) (lf 945866985711370435) (lf 945866985711370435)) (lf 17114718383) (lf 9060532264)) (node (node (lf 1368103) (lf 116556286296136) (lf 1368103) (lf 1368103)) (node (lf 121509793849541) (lf 999907978860281926) (lf 121509793849541) (lf 121509793849541)) (lf 17249067233) (lf 1008926172627337306))) (node (node (node (lf 684626317392527492) (lf 116553870164008) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11215841098488869093392) (lf 675614716802023432) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135254830104774) (lf 828753601907441700) (lf 135254830104774) (lf 135254830104774)) (lf 3522871)) (node (node (lf 5570224147) (lf 954857687056285740) (lf 5570224147) (lf 5570224147)) (node (lf 69823350956087) (lf 1071931485487562760) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862863) (lf 108863999901766) (lf 140202833862863) (lf 140202833862863)) (lf 3309933)) (node (node (lf 1279072873855795212) (lf 8053653562) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 12027628456416746422278) (lf 91269397528608) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 1007699) (lf 1008906381418037302)) (node (node (lf 26940786663461) (lf 9371927886321861476428) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449747535) (lf 7305703369191469744150) (lf 7449747535) (lf 7449747535)) (lf 3178761) (lf 1008889885857480728)))) (node (node (node (node (lf 1597573) (lf 7527136356769936703512) (lf 1597573) (lf 1597573)) (node (lf 59926672416805) (lf 1144034160576233562) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750395977) (lf 747682206444732442) (lf 53331750395977) (lf 53331750395977)) (lf 3293463)) (node (node (lf 918828891447050372) (lf 981901273039798312) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 20669939748) (lf 1071931485487104008) (lf 20669939748) (lf 20669939748)) (node (lf 104576584825608357357961290) (lf 792724799788285990) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3293511)) (node (node (lf 30238650343447) (lf 7822284278442500816950) (lf 30238650343447) (lf 30238650343447)) (node (lf 1144019320927797406) (lf 7674521151578461880332) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 123709958095056) (lf 909835982286176326) (lf 123709958095056) (lf 123709958095056)) (lf 3473789)) (node (node (lf 4362346527) (lf 981890277923422272) (lf 4362346527) (lf 4362346527)) (node (lf 50033081294923) (lf 909818394126663718) (lf 50033081294923) (lf 50033081294923)) (lf 25233924214) (lf 105557948628999))) (node (node (node (lf 4630618117) (lf 954846691940007960) (lf 4630618117) (lf 4630618117)) (node (lf 846771849111306380) (lf 6493884492663606050824) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6107603027) (lf 792723697592205344) (lf 6107603027) (lf 6107603027)) (lf 3162407)) (node (node (lf 1695883) (lf 7822239236948668891180) (lf 1695883) (lf 1695883)) (node (lf 101717107859607) (lf 828755799051681800) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241869909) (lf 936839987864404006) (lf 6241869909) (lf 6241869909)) (lf 3293521)) (node (node (lf 48930482233353) (lf 918834387595395126) (lf 48930482233353) (lf 48930482233353)) (node (lf 1153027620231119024) (lf 855785093665898508) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15973564586) (lf 83572212318232)) (node (node (lf 11476983971) (lf 9371927879724791709760) (lf 11476983971) (lf 11476983971)) (node (lf 59928551710789) (lf 111063023648842) (lf 59928551710789) (lf 59928551710789)) (lf 14093884496544902529086) (lf 123151745351687))) (node (node (node (lf 581639) (lf 864791188308672552) (lf 581639) (lf 581639)) (node (lf 16040468655) (lf 936830095480979464) (lf 16040468655) (lf 16040468655)) (node (lf 121510330671253) (lf 936853181466918944) (lf 121510330671253) (lf 121510330671253)) (lf 3211569)) (node (node (lf 3288604689) (lf 954857684640268332) (lf 3288604689) (lf 3288604689)) (node (lf 105565532897432) (lf 8191210127429340741640) (lf 105565532897432) (lf 105565532897432)) (node (lf 53332690034767) (lf 936845485422542896) (lf 53332690034767) (lf 53332690034767)) (lf 3244383)) (node (node (lf 6107389979) (lf 105557948629050) (lf 6107389979) (lf 6107389979)) (node (lf 11953832472922519257092) (lf 82473304915990) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1958097) (lf 94567060275244)) (node (node (lf 56628540153895) (lf 1144034160575987784) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912724033677) (lf 114359142121552) (lf 114912724033677) (lf 114912724033677)) (lf 17248821441) (lf 123154362990688))) (node (node (node (lf 83572548509830) (lf 954868679756480552) (lf 83572548509830) (lf 83572548509830)) (node (lf 11879702701) (lf 6051225685288554807304) (lf 11879702701) (lf 11879702701)) (node (lf 135254830006422) (lf 828759099465662500) (lf 135254830006422) (lf 135254830006422)) (lf 3506491)) (node (node (lf 14161191059) (lf 9371927868729675431980) (lf 14161191059) (lf 14161191059)) (node (lf 69823216705591) (lf 81373255958540) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114587343) (lf 114361558040656) (lf 17114587343) (lf 17114587343)) (lf 3482023)) (node (node (lf 2214846491) (lf 1144026463994478650) (lf 2214846491) (lf 2214846491)) (node (lf 12027736546106338197510) (lf 107762072191008) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 13651140118577370775602) (lf 1144014370239397942)) (node (node (lf 1333091880732508196) (lf 112158239932492) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6375989319) (lf 101165136805910) (lf 6375989319) (lf 6375989319)) (lf 3293449) (lf 774702706844860440))))))
set_option maxRecDepth 524288 in
private def p26561 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x184604581971ced07be03281ee815f02bc30886f90dc2139a709ce1304153a0602480789cff140c0cd847c9cfb18440574e7b8046007403d4e7981de101c0664e7781de102406645ed8bda025272cc56b0a4d01de0a180768d3702142f2460f815e183c381869b1cb139d66ed85f69ce7016404385eb1cb539c61a483a69b8709346e14e6f8d321aae38a86aa9cdb023412c80cc9cd70a1c06646978d2e1c4c35c84289cd3019412d80cc9ccf0e442114e6580ea383e70781ae9cc306240418e609cc70aac6e74e6181ea397e15585e49cbb00dc04a4613815e184c2a6c6e30df6153272dc3f100b20d241c583789c8f391c0574e5980b20e2c1be4dc99b9202ba723c60f1c1a01ca30ac615015d13ae2dd84ea8247016409c81229b8b142c723460b8c1602ba323cdc503c91826304864690bb0bcc42e4e5780b207e401c806e9cab38343304e53827203640fd82471b9d3946191827a9bf3142c2144dcf80b237e4371864703c6003c0028dce9bf301642ff861f1bf1393e02c8139024918ce0578633035d393610a828a9baf00540578dd70bc5195637186548d2b1c0c34a46a18d0a1a822f6c5ed015d392e026822f1c9306ec0ea460d8c1a02ba6a3c0af1a8e108a723c0af0852351e6a3860a9c8b38cc1954e43850a08f20f6c1b903d9390670686069c7f03d4090420785c6081a6dcc0651b7138f612e831a9c7702141034e058e36381271cc271065538de17983249c6b1ca433dc71b0cf5194e37c86528ccf1c1c38d86671c41182637186089c671c243454e318e0e0c62717c59f1c5b16bc383871b0e3138ae335864b8dfe192a70dc08b1c3538a61488e259c4a0a82713ce07054137ce05a80c11be5389633786910e220c622d0c43f091a12fc2d04db984b636e26b6cd6d0a251b5638d86d48e131c2c3844e238c2602ba362c71b0d89388614882a09c3f0a4414f4e1d832a0c7a70dc0fb02d5386614b82ff05cd1c9639387251b5136c61488db09c2f102c0664e15882e140a704c2911c11384e0578dd70c9d1936389864c9c2306dc29881e88c871c0c3214e0f8c6a383638185fa9c17016c09145e580b61792704c29f1b160b9a33cc7270cf1381e6d3859e9c0b199c14f46058e2a18122facdc104ed17062fa85c09bfb17d46d44de78e2a193a31fc05d1bf917b630587130c0517ae35080af0bda18522f0c63f0c8e17842f585f70d3e379a701c60f015d379e6f380729c031c0c34d4dff8c8e1b8c34f4dfd836e07926fdc34906fd37e60378003024137de0238d489beb1c5432f4df3808a01da6f8c08f080a03326f7cdef015d37b66f680ae8c371c0c30d4def8c361c0c3074ded8c22356409045e5815e183c2f2861b024d37ae05786131bd309e4331c5eb0cc5379e00383789b7b02246de46178e26185a6e9c05b1ba5379602d803901b204e46dfc06f015e36fc2fb41ed84ce019415c81ec9bc71be43134dcb9b9618fa6f0c1870241377e389863e9bbb018403b4ddb8e261a5a6ecc0af0c1e179434d83769baf1c543064dc99b92184a319cdbf0c65375618f825d0681374e07a8dd1815e183c2f2861b0245187630e86f90c89373e090806f1b9b185c6e5c7130bed37260f18dc78bd6191a6e2c647015e17ac3094169811605a26e1c1b703c53706057865d1b7f1c4c3054dbd809602626ddc0b5016e0c7a6dcc1b903d901f6030807c9b47162c6d185be9b6f007c01881d49b6b012469e45f58e4a17d438bc7170b5d05b6045816c9a67162c6994db38826147218cc58b0b3d0c5e18c80c7062d361625f8d848cef136423045f38be619da6d8c2e70cf217d4382859e9b17362c33c45f18382161a2d0c4570d9216842f8870e9b47368c3924daf825e0b3a6d6c58d0b3936ae0af81749b53162c6c74d7b9af619e26d3c7071b4b1c6c33345ef8e1217bc34583249b4717d438285a09b4309bc1924d9f883615ba6c9c5af0a2a364c38c4d9d8dd617c434683269b37162c2d04d99837a00ca6cbc5930b8106b60d683269b2b0c9c15786878d0e19c639386709b271c6c3734d9183560c9a6c7c5a50b8119a633483270bde1a2a6c6c7251b171c9c3324d89854235562d78d550cd1361e14782a09b0b10fc22b4d83851e077c1564d81886e15ba363c70b0d8d18962f886249aff1b64376867e9afb1b0c369c7270da535ee39387049af317bc33a82ae9aef18b46bac70b0cd135ce1448281019935c6131821287cb134c1d883e49adf14446b6c7090e161ba26b5c59305ee0ab26b4c01b005e0dba6b3c1bb045a084a6b2c47108d6042a466c2eb119935161a88d449ac703e40884d61816a02e4281859708f9357e2ec8d5d85d616da1c0c0670701356e34e8d598df218726abc0bf018a00ca6aac70b0e3906f60de858688f311e46a9c067081a0e026a8c4170199353e27085148dbb1c4c36e4d4d89ae0fb26a5c06101d601ea6a4c06100f5351e38986b89a8b023c20683b688ff11fc2c084788a37146c28c85b69a87350423c4d39811e0d3469c4d41880e34fe033834b070134f603080ed00f534ee0308407070101e603080ed00f134e61e88405076d196e2d7865b0dfe1c7a69bc4d70b6d34d625e84a09a67167c2df87051a631c9c39241678212059a697c48f0b4534b62c785a0888f111422380329a5716a414b82f105c934a60df826103e9) (q (ReplayFast.packedGroup 6 0x6046f781249eb7065413183149e3f131478f85109eb335d43454f5789aa16da08dc4d508c1045608d801b02293c2e22184608f233c2c33e8f330f213d5602783d9069a0dba7a9c6c90e313d4627084bd0a253d3e268844308c53d3622184669e9715142de4f4986ce119a7a3c12f1e8b166c2404f438b360b327a0c44108c93cfe14782f7055d3cf622084629e770d9c2954f3981f6059279bc3b11dc53cd633e8f339aea3882798c59b025e0b32797c57d05413cb626983b109613cae2cd812f08f53ca627084a29e4f10fc792c6d70d8e115a791c26306353c862ee85b69e3f1b9c37486c51e3b1c2422b85730b393c6e22484b29e17020c0428f0a9cd709fc7354f199e0a15ba781c4bf1e053c5e2ab80cc9e2b38cc1934f138b2e3c32788c5af0ae21672787c5a90e2e0a4433c82e89e1b153c2e74f0b8f223c2614882e89e0f38b42ce4f05881210e40664f03887e129270ec2631c393c0602e869f1c02371c701800b03c93bfe04383fd0c153bf600d81d49df7134c25b4ef9809e026a59dc0dd01a2036c59d4e7586f239d4039471d80b61c746ad81269def03541e0803f01293bd606a83c1007e17b2779c03b070e0de4778ce7500e133565938cdb07263352593c387071a336254ccef1153203445934ef181b2034c5234eef8086026a27bc08b09ee13bc0668eed804205b2292c4f9089212c2256c193020205920b3c4ad02cd147e29285b10a3d3bae0758ee980923522773c14502693b960c682ab02413b8e22484cf09da12c2770c15302693b7e06b803f078e025276ec5990b993b6e1a985869db31a841bb4e13810a093c1718e129daf101c1c04ed5888211826e5c1b31cae372c0f14ed387ea182a768c06303320332767c3330b6d3b362cb85d709e61742765c39500e23b2630086c108513b1e0cd81349d8b15642e64ec38332097419782bb06293b062a7853a9d3309340db808500ba380c3218e989d7f032c21d4ebd833a0c5275dc4d90b6d15b62b685b69d7309740ce8e769aa306746a84e51836a082472881ce9d6f143c2114eb5868a0dda759c55101993ac602a836e9d5f0b2416185869aa309ac6a84eab808a3aaa756c29105c93aae0a4807c9d53051c03e4ea7880e10ea752c5670b6d3a8e11b85b686630cc42db4ea18c1618542fb86a100e6001c1bb4e9f8b960c7a74ece230df2152a74dc02303a93a660f182a706293a5e70680729d2b105469f457f8afe1992749c317062a165c13585cc9d23165c2e64e8f81f204d2746c18701ea382a745c68f0b5d39e635c84229ce7172c135831c9ce30c8416c4e6786420c52732c5af0d1e0c9a730c34f0b0d37860378dcd1bc139762eb859709e61732729c6710cc9394631d86509c3301146ee4e1182920b82322c6451ab2049a704c0f91bff05140884dfd827237826fdc59b05a50b4602180e51a910b2e165858305a137e66ff83789bcb016473245ed810217b2323c05d0c8d17062d285c09b63163c6d84da387f239ca2f0c05f0bc1365e0c08de49aa70d446a94207810a081a69ac0dd1ccd34ce1fa8df88e4f09247284723810e39c2275c40309d51c861298e608e3f017c708471d87f637ea38dc5a51bf91c562d28d3280f7019c03d471380ce39e2091c18102451c2e0c08e528e07020472e47018b52382237fc5a91c311bf602881d48df716946d146f58b4a365a039c05900e501be02c806e80e30164038407580b201d2251c5a70945127e2d3849e83c701740f1409581020252104c0850411058e041816286f7017c1bd437980be0de21d2c08707490dde02f837686ff017c1bf437d80be0df20f4c05d03d1079602e81e483cf01740f3412780b6049a092c05b0249048602d81208747021c1d1420b810a082a1d3c087074d16f62d285bc85cb16a417244a58b4e1292250c5a709411bb62d38d3485d316a417442e78b520b9a2dfc5a50b7d170e2d285c280ef018c03b46758e1619d2367c71b0e011ace38d86b28cb31c6c32c462b8e3618aa354c7030d9d18ee381863a8c171c4c30546918e261aa2347c6910d1d1a0634886808cdf1a4433746318d2218c2375c6ed0dd51b6637686d88d931bb436446b78dda1ada353c6ed0d4d18be376862e8de31bfc37846b58dfe1ad2352c6ff0d4915fe393857e8d0b1a1437e46e58d0a1b92360c6850d811b8e37186f48df31b8c37d463d8dc618f2370c6f90dc11b4637c86d08c6f1be431b45e98e2a17a22f1c7150bc51a4e38a86928c731c5431c45af8e4616ba38cc7210b5d1c0638c85ae8def1c7c2d746f38e3a16ba2bfc7010afd150e37985428deb1bdc2a145e98dea150a00ac5e90029179e2f380148bc7178c00a4dc380ba370a6f0c0f500b63782744c0e5008637726b8c08d1ae1359e0468d66876f023c1db409f8112027a0fac06503e907c603281f083e701940f94213811a084a09ac063026901fe030807e8137022404d40998112026204ec0890139059e045816682cb022c0b2416b811605aa6a5c0471a953a1e0768df69a5301946944e658a1e0e5473245fb8bf61c0c330827a9d0b0bac11c4df58492037c19182748c9f37d43274e3f831201741558e3e867f020c19f42d7826e0b5a19fc163067e082a741c5030ca7112425b46278a9e174e2ea85d2867f194c3134337867e16cc19b46b18d0a1ac203bc04500ed) (ReplayFast.packedGroup 6 0x31e663c81fd193532760fe8c9ca02707dc0fc8acaa023019c0308af70a622bb2807ce5504ed402606280c100ce018c804850294f70194031806115722fcc09c8c4894e7019c0318a6d888211f2534c06700c601845398a6914f629b4806c531201707dc3ab5009889211f2803d00700c60184537cad7027629ba5adcb5b14b1401e0308a9296b72dec09c8b5a8c8b19140f44adf80c6018453c82ab15bd401637584c90a21400e17b86f5064a4006347872e9fff369415046e99aea1ba27fec22905153fee3b58e209ff3019c031806117fa2b4c09c8c5898ff07ec0fc8c7e9fef191c7fac01306fd3fce033806115a607ec6664ff18bfa1a741c58fef86ee001c03845e18bc207927f6c345070a0dda7f5c1b31fd309540f24e979d2e1af234ac6950d59355e6ab83809fcf10541c04fe58baa3b127f1c3d91fc30d341db4fdf8b32173a7eec24b01aa380a7edc4fb02d93f662f881f48d5f0e942a486f90d5d3f5e02d818f1c453f5622585869fa709340f44fd1831a049a7e7c2a705560c7c56d43a989a60ea42924fcd8412195c342854896eb2dd42a44f1586da014429547d79e2a168a2ebc5d70fad3f2e031806102953f2603281ef005203327e3c4411f8b166c2c34d5d8bbe35727e1c04500f93eee2cd847a8efb15cc2ba877c8ee3166418587709f6311242588d5309010fae1d883ea9f57083429c46f78a82024c35ac6f70d6a0f3a7d4c59b08ed3dc625e84e1093d3c7617b832699f3013c04f4cf399e62b641c38cf8980b123c2648f06963f157c29d4b1b980a2c7c1dd8b1a980b0ef41e08c049e2700a40fa4ec19ee2144a721c5a91859390636787070b4536565bd8b6902de2c226bcc58f1c5d33161508c2b8cde1c442ce4c299aea0a8259ac2eb16692df626a8f3c96eb1be471147ef96ea05bc580439f873e0e846eb47dd9aaa387a3d4c7a90e0d1ece26284850e321bcc3648f1c8efb115c3b9c2a10ed719bc36542af803200a40ea421b84361df415785950fd10abe7d8876b043602ec3be8297017a1dcc18f87dd055e1f6a3b8c5d90ba11dae10d8fb10ed61df417887ac8ed7086c7d887710bb21daa3b8cfb104360bbc3be82ff1e261fba3b5c77d05fe1fba10dc21b0ee20bbc047808d0ed61dfc2b0853a8eff16d42d8833c8ed73ec43b887d50f661dfc179876a8f670bc417f87b296d717cc2cf4b358112023472147dd811e022c22484fb09711e9e2d486ce8ee3086c05e80bb0f4e1dc418f87d5811e02347604771804e02ec09a87710b6a16c40a2833a8ee7009c05d87728f9b3ea461447a99b4a387a3d3c0bb017a0c540138773826a02243b881451f52022c614476f8f4a2daa157c11d1989086e05d8b351f62047405e821b1e7a1dbc3b98297055e1e9c177831f0f521f342c78e408f5317643eb47a7966a1dcc79e877105fe1f7476687cd1f7602341718baa8ee302243b887a59f562df2157cfb10ee6163c14b811d017a02ec04483150f4e0bc46ca82af1f560b9c33d86728edf02ec10d8f3d1f6202f4045876f062a1e943b5815f0f523b343bf82f316d51e967e187d505e20bfc61587a48fab057c3b8c08b16d51dbe05d821b1e7a3ec405e8fc50bbe14843eb84dd063e1dbc0af87711f751f266bc872a8ee3022c0af87710faa0bfc5b5477182be130c21f848909421b6c34086ff0f911dbe3b8815f1f7612243b74fc584363cf47d88fbf0f531ea47e1c15f1f753efe2c782971c4d3eee0458b729c830abc2ce85f38be61c426a5cd4b068133160af82e71af219f23bbc4bd087e121422b421b8176009c7d88135023a02f40a2821b05de0c7c18a85d90fae3eec7df8777091e1dba3ebc4f30a41086e01380bb026a051459a8fb1023a086c3b98fbf05fe33143ee8ecd0fae123c3de421b9f62057c7208027017604d40a181451f6204dc10d4fc1811e023429e4c2b9d9a1eca10dc0bf0056022c662821b150a0e341c08c2a9c8316a42618c2d85223622607c4e109412cd6047808b0ca52c8e59a816f1895086e0478089011a022c6078c2d1646308454283c301a6086c01b80711c821c0a7dfc58f052e0a8472982ae8f9b1f3424287d68f531dc424287768f4b1ea424287a505e21dc23d4c7a905e21dda662c08d011630c466282e319cd36562c7829705e236527dec2eb050a0d027a9cf5308a93eee044808b1f7330c47dbcb491f6b05bc62e4fb38a9e15ba7d8c7970ece3ebe2c78fad851e389a7d5c16f16153ea659f816f18a93e9e1308fa5837e07ba7d1c25b1f2d3e86097844108c211ec7cfc47d082634fa7cecda50d9e088c1524f9b8386161a7ccc085048a388a7cbc1b903dd3e561fc834906fe39bc1d34f9387fa0d24298837e9f2314c41be4f8f810e0fec3054a3981aa037c51c4f8d827a04927c5c50709d13e260ca81649f0f16442df4f8584b208a47c1c1bb04253e0639287049eff112c7bec46f0b0d3dd60318f749ef70ef41dd8b0c9c5b38b46964f799de20dda7bbcb15027a2bea7bac06708fd3dce20a85cc974b091c1258ba49ee31bac38c4cc1993e330406d83fd1ba13dbe046826301993db6083816d09f60c5a7b5c0f515f93da61a38f678bc617e26e8c05b1ba13d9602a80329ec713cc18b4f6185060bac04b823c8c9f091413a864f1c753d7e12281b5042e08227aec0cb017239ee73d81ee9bdf))) (q (q (ReplayFast.packedGroup 6 0x2a5c060806700c2008400b816f02322a1c0b3811a8bd7019c032806300c2015c5768a7715722a740c087d31496020406987df15ce0d142b5855f1596404457b8247080217aa3efc06100ca2ae4294856b0abe2aa4565901120151f4e059801701351dd6220811a8eb710cc30943dd804a005c1ee845f06dd1d5657783c114911d4e6158e208e8b316c1c58c588e6f07e464446138432184c39046e989b23b52353c5750541184e07b87df205629cc3f1859b06321dd438385159b4a361a10cc21900ce018452e851517a60e545ea451580c2019c10c8a5d17ae14545ea83930c262f222e4cb6f0b922e02309c0671702009400b8b7d09da0dbc30983df16de17260b78b0e8a2b03dc10c806100ce29740328b9d0ad61ba45d842198a2a0e1c07b85c904321a9a374c1fb0ea91a9e1c3838b179a1a9c2948b908d4f01945d081f90ea9172628a8387071a0e2c5f08b7d09da2f7c0128017179e2e1c1b783df0c262c540b78b728a2b03dc0308a631f96018428a8389070a297c52d85c90e8a12543ef45c980c2009400b84ed16fa0dbc52883df0c26293a28ac06114c1080634e8e011ab2380c0048e0a81ef141407b85150b92123c24187d30fce29cc2cd877b0eb60a940ef866b0c9608022e4c0f700c2172457980651572157c8088a988a2b03dc2e486a70e6e123c24187d314e6166c264877b0a2a1ba46c3473780c22a72353c0f70e6e15ac2e486a70ea6123c24187d28ea701940308ab9159607dc3a946a7818a02cc21d85c909b22d7476a835916c2123c2d1839b0d4e1c3a5b0c1ab0f552d7606280b3087613642b385b70abe030c01182eb146b084c29c47378b92030c060806500c6018455b8a7515e6123c24187d3205629cc2cd8fcf0ef51826257816c8aff0dd40f240f78b9218241c68dc901ed0aa638582a9054114be1298e6281ef18241c683870b9201943f380f70afe14a4297457f9a32157c68e452f8eb614b629681f903fa32fc2b58c9e8a5b31ec64981fb0ad6320a07bc4010a8a1cdc1c68387018a02cc03285310a5a14bc65f8cb7087615ac1e88c9f197a092c07b8a7b0e9103de0328c9f01b6018c5f98a3500ae04dc62481811bde330414780f70afe0a82304c609091e120c3e9902b14e61fb42cd877b1b0e199469886f505fe1e4a304c5c900ce01946908cbb0ad6336c0fd8608953337243f346af9b4a0a92304cdc90eb5086606280b30876157c357806517362f44298825508020ee410c8dd3179508660328b9b0ad62ebc0fd80db17a209541dc80c300460f54586808116ba084c5d482190c7e182438146af877215ac1e883df0d5e2a625aec0c1004208540b28b5d16f22c1c0b78b6696bb018c02b80db03f6091c2fa82770cbe18143818b5995fe060457d4a9981820194031805700422e545ac8b9f1606036c5d283f9006e2a6410a85ed02ca061c0c08c0c9533030c01182130a751abe03180570d5e2d845db8b8917ba2c6406d81fb048e04e40c0808707f200dc6df46af80c6018402b84010d5e2a645c18b5d17662c4409c818103f6020401b806f1c1a3f72357c3f90692095429886ae9ba70d243574bfb97f604e462b4dc98b4640143874cc7870e33ba3a9c75b1e3e1d4a57cc52916592bd60338065194a15ac7f947218042005c08c45c98e420e5480a85c895bf04e45af4add888213647a44abb8b1616f23bcc3b10a6d17263908391072a172420e84210ef12a2e26485128fa30aac1298dee8ef3019c68a8c6b00c6019c604818100ca32ec0118529192207e401c8e57036617dc2fc86170c72048c09281cf00120aac10a8d971a1609346b88cc68e43172403380610e42143c54b47218b9201840338aec8bd717ac1bf45c98842107c20e8389071617242ee855d0baa1f44390877900ca018455c47798892126c0308779095e2bdc5458af08ef3030c060806700c6018457c84810a62166c18e8adf0ef12a2e1a48f931cde0e8a53cc2f31b511c86210841d07120e2c2e485b10bba17542ae87d11e360304061806500c6018453b8ab920122a242cd8721063a2b723e8c0c501820194031806100ae140c55d8a7915f2095429886131516020c0c38b748b930e0c1c5838900c21724573474d8042005c088473586920e8a399c1871ba5184e0608eec8b93009400b87330a520dbc1c58389083a108406280c100ca018c0308af514ee2ae456b8aa90b924024281859b09a616dc3098add05561de43a6901103ee158456546138186030481445c980c2019455c806314ee16e42e48dc90b9640443e887350fce184c2d181810e1e1bac80e4dc980ca018455c81b300c629dc02b8add0b9e063415582530ac22b2c0fb87311b911cce1c58389083a10840308af515ae40ac399461380ca018455c805715ee404412a8612a02f0cb416c45c980ca018455c806314ee16642e285c92022405c56e502b8b2e29ca399c06500c22ae40318a77018a030c0608021002e4024281859b1e9e13442db8111026e2a743998add20530cb418e473380ae0aac12987331bdd409e7028706a04b199c2d1502394a2293e51b816f149d408680d8ad2a03f19a4710501d898a144a73ac013000a39d25adc06300c22d6a80dc38b072233aa80cc5f71bb60dda80bc2ab0ef12bd6033806115ea0e2c692501580ce018c1c58c09027231aa779c3451de5) (ReplayFast.packedGroup 6 0x161a68fcf2f08b134766c38d1b9eb20caa68bc4e10e9133fe0d5832b1c66167a675cd750dad148e2ed852286533a2c1944cdd9e12362c70f4cdb9f02167266ac28f0a3234b2669c36b1983074c2954cbd8e120c62659c285150d32c63798c9b9aea361a64ac6cf1c61320602d8dee98f30bcc3804c7388b61dac15247b9804a1ee2632c1ab02e93146063816488af3cbc22b4c498b4a162c78346f7899a1bda61bc19b1dc130360c48e12981303746f24c078b5236c2556c0dd1559300606e8ff097f3038c13d4bf787ea3e2a5f9c19d1ed91c760c7871c97df03746d143eb89a60faa5f0c4011f212f7e25e8f28840f093c1034bdd81c234ca393c0df0e4d2f5e1fe83a697a70fe439144eb832213aa38fc2510e3d2f4625e8d4e970707045c143a387e20e8a535c19714d52f360cb86088fc72df43f14bcb8bba3ef25e4c2f70de92ede0ce8e72976703a404d4bb181d601ea381c0d10e052e462ec8b9082cf065c0b345e18a6217825d7c083010a3c225d4c26501992e966bb82a0974306e40fa4b9f89da14725c8c30b1fbd2e2612d81f297070ad40f84b79837207c25b7c00d06ed2d9e10b8df48bc339d42f04b5d882e06742e58502964f06dc7e94af78b2e112427d847695eb13ec78d4aef80a20462574c4d508c52b36077851e957b166c23882ce955b0e542878428955706cc12981e2954303947774113808a03e40a18112953f110c2594a99832e3ce254bc4c31b552a1e2ee856e87470d1c1dd83a294f7065415d81011c3a05b42248fdb0b2e11da3a3cc7903f61d1a538c31b1dba0c52535c40f095e140a534c3af0a6d298e00f81108d2703e415b8ee686bb0e3c1e3803f01ae0fcc1a28fed0d32380434986bd06ba121c2114a5f868a0fcc76f86071c020dda52ec0491bb9296e2988fe8949f13642334a4d897e10fc22a47df83021f7a51cc1d50a5528d671d86551f311fae1538f5a8fc7018c033847f018a03047a7902b0a051f7e06f8dd08fb317542db47cb9e9e0dba3adc43b16fa0dba3abc2f30e911d1e0fc8c808e73005c74d46a3818200840b2463f854e0492309c2ab0e150cd619a8ece8beb1c442d144278c2a1b0421345eb8bd62b4c1c98cea8bd70e341c28ad0804b00942bfc4dd1ee914666d382a089ef036c0fd82470433182c6e885f7000601ba07bc38b19fd015e1ca8cf4804b086430985eb0bb600941c58387071a03dc72c805681ef17d468d85191a31015e30985db0a4e184c2f5802507ba0e341c380c301820194031805718d233c46038cb7164e036409c81810e1607ec1238e63054e341c196831480af086430985eb004a0e341ee806500c603dc5f68bf917e614a40fd824717de018c1c6806517e606cc06c80c100ae008400b8f3902222f9c09b808302fe395c2fb8ddf0afe182a07bc5eb004a0e3407b806509ee327c629852901b204e40c08c83007207e40d98e570bf217f431c8637035e0c841768215039d13de10c85eb004a0e3407b806501b613dc6248a7b0a52060463d803903fa01bc2fe8637035e0c841918cb1018603040328f39062a307c1538de089ef17ac01281fb048e0e342af85290eae1cc41ba853118e6365c64a43dd8bb616da012c2190c2617ac2ed8067004a0f741c983950e8e344a1eec0671a420e443a38d148553093431f40258bd6018c03387391812184c10c83dd18d604e406c8065197603dc1548d150076009403781fb0ad63352012c06300ce30246358181027203640328cbb018a030c06080b300ae00942fb85fd0c6e06bc190856b19b6091c3858323054e342c18e8e7309de13dc6938c371dfe05bc68f8b5107aa0eda154c06300ce1ce460485eb18d6019465d841b06b20e5c3518da50ad60aa466d473980c601843ad81511ff22bd439c476383f2372a3adc5eb0726184c10c83dd0a32009400b84330eb61d8c3e5836f05c20b643e9c59b1f411f2e06180c100ce01940318c65180232cc38582ab054e0c5468147638abe030c0118d5d14691d6e2af856b00ce01940318cd519362fdc6288cdd1d4a14a409e80d90302095464081f91b96398c153901719a50f762ed80671a4a0e4c1ca8d171a460f7429045eb8c26086403380610bd61d8c5768aeb071e1d6c570476380c21d8c57983830eb62b9a3b1c06107120e14572875b8bb61d1a3a4cf8106311d1e29385f5804a005c22f84d706dd17ae3098f7500ce019403180610bd62b4c5578151200e13cc3a587490b160c643828d310b7a14c43a345eb8c2608647ba875b0bd6019c03085f50ec61f4c522838514851d8e033806500c21f4c5228a3d0ad6157c2948a3f149a403451d45f58bd6019c032806300c2015c04085f5156a29ac54783850ad6157c09d818101a62acc5568abd0a52092c2008aa11bde08741538e711bd517d62f5806700c21f7c2fa8a9701a614a42b58aa5158e06cc01e81f7043a091c0e782770c72197a2fac017004a0dbc1ac8519083614a42b5855f14d217d43e584f309da29cc3f587d90b36169426082d90dee35743b145f58102018402b83750a622a7c5668aab0302034c12381f7043a17d23efc06700c2157c3f187df15c214c457447e380ce01842b5855f0fc62b141c28ac68fc70244040806700c6018402b824714721f7c5708a71152a2ba409d818108023744100801106fd1f7e0308067070a)) (q (ReplayFast.packedGroup 6 0xc3c18680cca087410c8574a8b83562a2a87dc4e10de943e6024807ca1ef2a2460d8c33183e2f9c0fc852ea1eb022c04784b6a1e704c41674d23a11e348a878c2bd0b0d042e2c08583021543be21f8458a1db0bcc400502d880a10ea688cd11205942c685889c8a1d732840fc8acea1d3166c7ea50e78a8a36c61798db11c3d43962a990cf0add438e26e8520a1c313b478d50df8b1a381a86ec29121a5436e2948aa2a1b30d9c1f641cd839a387a86bc4ed0a4143562d385a9131d430604790c0916f0bdc17988b6a1a70bcc173452d8a5a0e6a868c4c50a2d3f168478e8388923f1225ace830969432606590c8a19f096412f8538a19b0964109503f816a40fa865ccc9167e087464250c981720a2a863c193020204d2862c0b7019610ec2b750c3832a05b277ec02d1df943061a68032a17f0d3471883b6a147428c4ba84891305428e24290a2a17b00740188ede95bf2e1c56f8a60a177382c004860aa1530a141204dc98296018c6e4435586aa0eda692c4bd1a493446688848f215141e62a088989b1f363c37a9078a1732b5c66781fb195542de13381eea16b309c1918c12a167104c1c04f3f8b263cfa858c99905e22572857c2f3064d426629b853d03764262856c3b50a6d1d163a28a92a15703d43ef50a9925a24c42428934913b150444e508b8a6222ca843c891115e107c44d506da0da421a486c2f31219217e2a0822690bb422c42e885ea14f426429b5073a0e62a8c63f8c76a14b072c0ff50a3891e25c2850c1cb1c3d427e4db82f3130d42760ce847e9157229452688aaa13702dc05a831a9a47166c69150998a7a425e2a98212a12b238424288dea127293447d509192b63c1a847c299211d416e03280c320b542164728903090623da839d08520e5423e14d8032a11b102421d508b85ee0bfc438508984d207ba4ead0891056124c4ea5089891a121441744f780ba13da687c4c71a1d421e4b582ff124d343e20f851693af32ac64581f915ad122e2458d0f13ae282a842c1fd03ee2aba841c59b089a0a6c2c350819326261c83ec48312ed41ee26e9058a05f41f483d902e8b87170c7c38a1b09c228826d7c59b1b5d40b68168948a0ff1214488501da03a268c4db84831381407680e8489090a268283ec9eb1426120c512507b891212144f250798b222562835cdd320d616fa83bc2f305c941d6178881aa0e7326463f8ac2a0e30a74730506f92c60bfc48f506d85ee41ae1798916a0d304cc7a25067937a13844e046758cea1caa832c0fd01fe161a831c44b06ad372e70f82f31b954186148828f1229417e3d483189ad7077c6b54c0d836e303282ec8af03be288282dc06301820c6c165448189ea04cc2405059997a2aea23bc47d1d8e11da82bc0b7016a0c7282ac95b0b39414e26e8bc8a0770bdc1924435a0761c5a216c435085a0332828c5dd0679413e1b0846699b7162c66d504d89c2210a825c6d32069173e2ea85cea09313fc2e64fdf8baa3f7a51ac24514691dae3b58458a08f15cc3765045979236347704c29985217020d6c1ad20873d6415046239b4a188a820c47b08fa104c28149d78922275a81fc0c9087540f62258de4a0771b4c25050398d9e1ca42e15037894213742e84d6f9ade167281ac43f0dd937ee0978dfaa0670074018836e9e233c44337829f0af215d47834c0f887e303a245c48b1a1d40c62428489091a20ba4a3c58f0b1a251a245c4870916278a817ca0d091e2762816c955090624d2815c28f0b1e0ab280ed01d136540a61388324a04f285c21f8a0aa03b123c4ce4d11928a12244984d0f909220cc241883e8e8300943a0495b8b16163c2c6895a98c711046f24c5f98be343c2878c6298bf14242838c5e9a1b3184686850b1a213c463888f10a02f162c66250159e5e1282808c1cb053d40360e58ee0a0171b3c803c689065540160d58fe902f53fe610e82a49fe739042b8857919893fc669385a29fd318b43188d750b5e15e41504c65899231925d2c09317493f7626484c3142d3f6e03681409fa7107c2884fcf84e217ba5d2c28f174a05e2614c6f30aea30a27e5c4cd099227ea7dec4c9099a27f27d0c1ab1e393e4626884431f17015402884669f03130c2648a028bdf17bc2cf4f6d8a8a09bc2b74f499ade366a794c1ab0cd13bbe26b8eee8ee71dcc22d4f2785de368278fc4c91411384e2248fa89a5b384c6964eff9aea1a9e38486a69ddf10cc28e4eed809a027a773c28f1ad53b86147829e947300c400f8a389b3f09bc6cf46b78cb608921e6c0930e321adc1e64a39869a28e276fc36f0a553b76012876c93db132c26484cd13d93b3e026809a9d3713344f74e8b8356399273ac26f047139ce24284569ce315d42cf4e5988923d12334c2f70cd139162c6859e9c7716347d64e3382aa3c6a718c405082215ba685c09104811df62cc85d088af1df422b4d079a1a342c1c18d069c270a3c8134df5845615ba6f7c5731b1d37962cb85868f8b00943e247a1804a1e826f0ce450b39374e2c982f70b7d372e6c58eac9af70bcc18c8d7b1d5932f665e872a9b9304a40194db19b1a16fa22bc59d0e0e369436284569b57071c6d1c3590a5519a63348d86992b169464a4d978e12168a6a7c6cf0de61c1c6ba86a78d4e167a699c1ab02f534962418f271a49349e35787069a4b10fc7b84d23889a) (ReplayFast.packedGroup 6 0x431c579cafd02fe2bfa4eac0eb11b7231c03f48c9803e34f2463c147161122e6298834508020dfa45bd0291eb2404241ec83d15ce0e2c68c483d87060e1c579448b891627548188495091e20f22e1c5bf0b16170a414c8291172232417f88da905322dc46382f111a911be235846f0be1202e40190751051200e401880a97d33174549813d17d142c683690b0a0ff41b48d382f3230e0bdc83f51a7a0de121449182ff12cd46964dc89c3090a27225abc13d027e2d5a8d1c44908f546861fa8ecaa33f11d42c3519d82663eea887c5d522a12f668878bd907822c4a887c3c707762c4274bc0dd1d2e443a8cdc4fd1a8946660228118a32f0fcc2878389085146560c08124a327100c305519180a604628c7c04b0231443e1dd910e9d970374765518d9f4e3e8c11f518b85c23d0a8c4c2510a9546166e8820121db00441bb44a7832e129c0b44803a1da200a440c88123093c9621f8f25093d461e17982f7122922060d281a3110146163fb81ab0fe5460e28180bb019946060838164921b0bdc486517f9296262417889b8844b150411250438b4a16a44bc4f4b82be31e278ec1ab152d12d678e8bc8817f16447a540bb817e02ec047808b096935fe6bf84a4879f024c1e74e8b89923a2a5b1c29120851fbe3f78b629baf380454f4c2182ae056c6eb4b2396463082823c6a1208d37d62d9854f1bea1f8a14ec031005e0a728bec4c90996260a8bdc02f089e3bec83884b0a2f313244d951778986132c4c0498b898613244c551758992130c4dd4cc186da33028b9c23f22e3039c04d516f89f63a4214ac295054145b67d38538a2d71324367516985e61d2c8575167875614da8b2c58f1c0e3b828b1cddb0d9945861ef8ef8a2bf0374803515d89ea14827f2c4ff1fc9420685190809b83038c6e04e7581f62f32192c2f11a560c941028e74a2b7132c6c44fd984ce3f628accefb191f2a642584aa7954e0e34647515782be1c028aac04b013d33661c88cd8a2a713641b384609a47348c01951518b2e14042e8514f85fe163c33b85f30631453622483548cef077c33b514981b645228a5c2930541452606f80e31535299e0c3817f14cd395689381fd1ca9451e22091458b3604bc23e514389a216da34ac4e115750d7e1a383a50d2a0d7a6ffc4411e7a37fc230514188823caa89fcb7d09aa014c230513d85fe0a5c172513b81f603fc25945e188021782823c18301c21852800c4e11a621b4c82385bc9e3b400478e4b6596ca2c0a89ccb1516e605bc5c34b7796da05bc5bf4b6596ca05bc5bb4f139e260332893c039224d44de01c807094df29bc09f813917fd0b060f981ef058217c289ac02d022144ce83281109bff03e40298dfea2633e6c109512f881e12bc7f0512d881e3f82895c4e701e6126c0b651299f3635c272ace5504e9448e8918a8902722f9a5f2c18317c9449e0fe806ea24b00dc0385123827e04ec532512189aa149a88fc29705cd41c60cb8164985316946144dc1849637045fc464f836a085c3274d0d806200bc8384c5f98be34326f9c0f91be604d26b1c0451ac5447600680130c8d446e220847a9d6f0e2475b511987623bea88bc26903e544562688af4a22704bc0a851118996115a807c0db201e01ca887c3f108493b062648ec0a21b165c2e684fb2217103c1db51099c62154429b50518aa214e280bc309066d391e226847c9b5b133464a4d6d85d60a148284bc58cf20b9a3e4c5930f921bd22f3c3470082179a5ccc0591c8d2d861ff8fec95bf023413080cc953f0fe41a483768fdb04045e647e7831e049a1eac0e9080a0f5404d801f076d1d2e3a586888fc7153c29c47b789a22a7a3d7c0db00e51d0e79a82e6898b131473946698a2a1ca22bfc291202d031606287c10afe19a424984850042005c2cd87af02221f8c3a147af80c6018416c81508cd303143e08b610cd11dee6c68e208cd303143d5859b0b2e1dec33487ec8aff03142bf87ab018603042cd85970ef61fb418e82f705b2339a3b4c2f10e7515fe2bf80c50b36165c3db87690f5e336c17f87808f6f1f042c4859d0e1e1bac545475f880206cc6fc474b8cf61cee14882e68cef0a5c156411782aa1bfa062c7c50b02045c39d8677022e165c01287c70f820314059843b0f6e131c3a5875f05d6177465985b70a8a134482c84e10f751d2e2a08c948e7700942cb87c70b4a166c3b687c106ce1edc2638cb10f6e005c05985410ebe0bac04d85292151146628c8e448e43123c6b68dac822f1f0439081171eea13742cb859b0fce1cec3a1874b090a336c17f873c8fcf018c0308021002e04640a541178f821c8403180610042005c09b8493022e2b7a390c7210b36165c3f3877b0fda030c060806700ca1e4c18f8e2105fe19945cc8bc51a6214c47c351078996116a882caaf0a622b4a7b3cf6700e51f0601287c0a207153c29b51018b0a11f2600c3f318012fe61258bf89f03132c7c050e1899e438286ac5a521a93c2e2688f0a873f021c1cf47d180ba1f426f6c05b1bd9080602d82009bf314c46fc8a5aa00f0e4401d80709ef304e4600838b1ab2048c00880031ef13fe67ce8ff89a37346c7104f9d8b5608847ce90069ff31b3c37986891aea3fe4195427d850609f406650ff89821bca87ec4d50bad0dbe029836e9e2f2a5c6bbcd771c410c3e2aa8f16861b)))) (q (q (ReplayFast.packedGroup 6 0x65c7b58697161e0fc45888c810a1e04ec77286210d8210ac1dc919a814f14bc589817d15fe029c5858199032a067457d8f6b162e480c705862103271b045ee40a78a5e2c4c64089cb014e2bfc0638b0300ba05f4129819315f6066c69d8b168327031c581852f1626320412981e8814f14bc5898c81018e2c0c04180a715fa064c0ca8afb03d22c2a6e6d1b3160d32060708afe9397320451b8aff0d2e2c3c2978b13018e2c0c06480b50702354c00f834b06a62c441f38ddd010e3dec09b812d15f61f445858195033a2bf425c8b17093a272a640d1cf018e2c0c12981e103ba2c2c9058dcd1901473e34b8b0f0192473c8f3cd3f1619473e8fc852f1626031c581805d02fa00ec80392050bee077c30b860b0106002457e812103262bea8cac03b161938fe1c18eb48d2f14bc5898e3f15f62bfc0cd8b170a162c5428f91fd071204b4417437d8d2e0df271fcb1515fe14bc58980e123ce04ec0638b03232a47bc8fb452f95fe031c581856b160e091c06f852f146e02d48fd80c7160638fc58b91932422020c0048afd0326065457d8b0b241e0aac8e74e3f9c7e066c57d4e3f832e2bf40ce8b0b018e2c0c1558e3f239f18748e7519387fe464c58751cf9616031c581852f146e3a1c58091cf155548462978a37018e2c0c02e817d1cfa356490a921115f5485605a88daa427051c03f521195fe031c581920f1ed606543e88b0aa41f05f4705452f8a5e2c2c0cc819515fe2bec7b5920f1ab2048a907c52f1616067458b819515fe03649078b0f23262bf404180c7160601740be92111cf9464e20183fb1632464c5885211818e2c0c12391cca41f14bc585819515fa020c0ce8b1703322bec90580c7160605f41ff84f7239914be29791cca3270d447f3452f8a5e2bec57f80d903262bf4041819b162e031c58181fb018e2c0c129805d02fa157c3938b1923261972297d1f90a5d48362af8b188a5f031c581852f03f64732297c0c7160605f429780db239937366e68074a41706647bb5205a3f2031c581805d02fa36fc0418afd032606546fc8b0aa3ef0aac58551f181be2bfa8f7c17d033206549028afa9cf7036c8934c818332065457f91ef15f5031e063868523e1031e73d91f715f632040be80c7146e47e457f80d9162a3e346ac85fd00de482601c92079f2e2c02902cf6b1c15231e4638ddc990339ec51b91f91901480e09d8b14a373037c8e64e7b816a031c73d4c81818e28dc7cb81f3160246e457d8b090572320457f509d83324272900c6210d420df28fecb1515fe02d48fe51ff8dc21a728fec13f146e47ee09b807ea3f32c5409f8afea3ef0a9c8f8c0c703e532060638c81054e07ca640ca3701b22c2c06391f1160207f458385611632095c8fb8b0f03de3e9c582846f010a2c5c2018c80a3ef095c20091f5990202148f9cfa7160947c60638f96a3df37f457e51eda24e2c028f5cd29010a2c122b2c565160d47a61248257160e2c64077840b1cd1479e8cb86c10c41479612d8fa303e646e458051e387e20d1c1d24fed87e61af47008feca3c309ac7f38415005603328efc6f90a9107a60c6805b0556191470185e50c86003c0f446458012002c32251dd84ce2edc58151db8476085c0fe88529de303bc58983f307ea3bc458751d99b9a393a8ebc1370272475609a8afaa3a72bfc58a814b0a1e11c458b83f5030a13a2733c245042e399c72a4dc5830a2bfa69dc3f51b891d6e3ad8b0f1193232469d475b81da0954298840123a63e4c45c837f16222c341a1840507a201243ad51d38d3a1a7c6ac8dc71c16003c0f251d181da37dc58091cf83ee47362b58b06a38f011c58081f7160e03ac57f91c7239715ac58951c7a38e47266a98b10a1771af435c861b2175471e1f8808701c23ba403f8d49161a3dec00f8fe716323d74581805d04aa2c240a38b1515f6143c1c781811a8d3d767ae8380a38b00640588d48a387018407580cca383060c124860aa37f059457e51bd8abe03c28ddc085049e380a8dcc1f916120afc5814f659cc23d928dbc18d16120afc57d51b59ebe03846eb86bd232e2c528d9c56116313e961218245048e2c147d28b02a363105c2088b171622021c57f81851c0638047af8a9ea35f2c1c0fe80e304963e9c13b91ad842e2c128d5c32f161146a606e8072a313038c2144f5f87122c52342c2bf1611195e200837c85f709140428f5f042e195c6f386850cbe18348c482fb04f13f361288fcca34f0ae458450c7854e41d65828f5b15f940c60fb81fb160228dc5db8e8716252ede298840101c62c5457f919707122edc35e4fef81c609540fd8fd987161782731c1811cc53bce57d8ef188e22c5a731c47115f537e657d8f771cc51fb60c0817f15fa1fb457d4d19806a2c225dbce0106f929ee58481470e3f28dc1bcc38d162900d657f817f030a060c57e8b171616431c09b814708e228dc58a8b0f071a00d47008e0d1fdd00d623684730cc200d47ec8b02806b11c453d8b05161e431c0a38a37162a0e3409b803516322edc190832f160e07ec13d4035806a2f840038ef0806b100429881b7010a0954031805d1bf20de40fd81f90d3e38043508b071602371c300871f054e3d647018d19026e3bcc0388aff161a00d40bf818503062bf458b8b0b01160404239846d065e06f45f98e6100653d6606c8afe9a33) (q (ReplayFast.packedGroup 6 0x2c1404282d7019e03646a48a3685af063c16b8dd082c700d457d80f304b209745828b0b0556058c3f3431d8c3a2bfc3208b0704be102c01a8afb031e47640798dd10bca04e458482a7055628dc18e8b0a8c8300d457d818f23b203cc8f88aff0c822c6430e86b1a4063742320d1f1006a2bec0c78199161e4764298903106fd18760428087160a14d4588437f9e0244741bf410b806a055408581991c8d171e0cc8b0f006a2bec0798021004e029c0678c81019a2c4c2048405162e1c7458844eb806a2bec0108027014e13aa0ccc02f03320e02275ceb901de2c2c73482ab1605066601a8afb23b203cc1f78413081a101c58b8b111626063c0438c811ba2066457d42c983f61ebc00281e28577060457f41638c3a2c9a082d1d901e600b42f2807b854e07c201ac103020a467c01a807b163209a45818265160a476412f8b0700ba040457e826b16160b8c8f881030576020c08280f30592058c6f18e7d07fe47bc58b42c9803600d405b807b163209a4581825f160e171c1328b0505922c240db91d903ca190451b805d23e20aec0808afd0106126c27585f90c1a0fe41f9837516222c4c3d78d39232913ae01a807b163209ac080826515fa2c2c58282e304d213aa320c1471bb9171e0fd88c7146d0b2601a807b163209a4581810115fa09ac5858265160a0b8c0db91d90592190203dc5c7006a01ec583825b160601740808afd0576020c8ec8d650c1a27547ac8a368b8f040457e803500f62c1c12e8b0b04b22c14171825b09d72c0c0db91d90593379c105407b80f62c0c584802d057e07c203dc035016e006c16481fb206228dc03d8b0e859347c42758b1708060aec02e810115fa020c8ec8e031c02388c6e382c9161e14c47fa8a5a859300d406582c88a932e6401d91e689d7359402e91f1057600d40808afd0106476471186631b8e13ac585872715fd13ae1318b05036e296c8f642bb82022bca01ac03505762c3c164c02f07010aee1648b190576009c01080a7006a033406791e51606040457e808323b214c42008aff02fe3c047fb42bb806a00bc15d8381161d0aee2758b0b23ca2c0c16482bb16310b260818105014e13ac58585870b8e0b2418f42bba0622c247618b06806b00d46408b1323722bfa01ac3ef09d62c2c8ec854916120aec01a454987de4794581805d02022bf404191d91c46185437c86b10e462c64606840d0a9130360808afd010647641f791e51606017430a86b10e4614da2a4cb0f0a621522391c3ef082a105c2088b0f162e2c4424e872289d713ac081810523dd13ae275840b02022bf404191d903124794581805d020604148fb86150d622c5c6068b11093a161c1d3834908ea2c3a606cafd00ba14d46068b04a3ef47bc58b83ff233f467c58751ef88e6161a8f6c471161d1b862e285868817008401380a7019e3204066840b162513ae0808afd23ca2c0c0108027014e2c6437080cf190203345898407081210145878b17162212747c991ff09d51b8658c810115fa06248f28b0300ba020c8ec8d651cfa380c3708e01025247b458788b917c22c3487c871ea3db040457e8189005e11c458b8b150b762fdc76b8b129acb040c080840308022c5c6b28b0ea3cb1a1401681f4a3b3476412191e1805a07ba8eccb03048e2c1c0538027048647641298b0b004203341268b05005a35c41419083062947665818247160e094c5858243014e47648d5831aa3b309542ac8b18a3a3171c2c351cf8152064401a82bb1615468620691e7146e00ec28391a0a33706fc29c4713830a34ea341c3f708020ff45898b0f1622023c38943058b722bfc0c082a7019e02c45838269014e01a409c80f116120ae458591e906460c143418e0d1f2e47b2876c18d027243b48ec912b9902031e0638070a1db00e47d18b0084af0fdc12b8e029ed72c2c0c18afe8f5f07ec3d74ee58d7a2f72731c4230772385e2738d4497631054053825f238600645d84733810e0fd46408aff00c2029c09d87d11616155458380eb23c1155609d805d010e06141fa850f1902029c12386150e663744372912b15f9139e24d84e6863b09ac03080a701d60cbc8e2831d0aaa0332307c25f1c2d0df606c813f00e10b163078191031e2c2c57d838b08020b146408b150a0e0df2162c53116060b145c4460f87163204200805f04a2021473e860b0c2a35642fb86a10c1e14c45818fa317122c04153803900e6479457d90ed0fcd183e04282510802017c640860e93970944104475f9f4e2c0a10bcb1501da10243da8b0f00c2029c7438b01042e2c1c77591c5161a03347348345070a097c5818b1923a21d7a10bcdb51d0e03b420487b5161e01840538b0d068a0e144e58b11011e03345848fa515fe037c1378b0124262bec0c08bd908022c64134826516062c1411d81f7042d2f66100837693971ed45878b0d070a3e9457f80df01da021c1fc8b0924262bec0c09184842f085c42947b5a166007c69e875b803e2ec45838fa515fe037c1a88b11010e0d2c5868b1307ce2f641f88b150a1e0e3c21187b50d72398c3054697814e090c12591c3160d14be6e38b2688572bfc57d818123a21d6a0ccd20315fd029e0cc8a37014e14bc58980b5162a3ba41c78b0c8333029c2978b13018f0e5458a40a7962a031c581852f1626029c1fa8b17033a2c2c0cd8afb15fe) (ReplayFast.packedGroup 6 0x85410083ef0ac22c642b485b7045608cc5828b01036a3f322aac33516110b161c591a88403472c1628561163208045818531161e354c58883fd00ce01ec51b80a71902155412c8e6d0516104c1148b17160207e401c8565162917168eb8afe8acb0e542838ec9235115562b08b1904022c0c2988427961e0d166a9853a858b080458185610ad60a0458c8b1304aa14c45878c81014e1a0c03d8a3700b200ac6a9841316222c5c04391ab161616ec0c88e9c842f07e40d980392352073c31e85fe8057019c066802b070108068e58fa7160a029c2b08b1904b63f241008b0f00f628dc1628b17081e14f2100c25b00f614bc51b41e98be207ba03dc07b1626171457d8201163207a45878fe71aa600c43ad8b1121122c5c5818733162907a60f48b071f4a01ec5898c8115fe171457d8b15001b0fcc0c0813b0712085c0069184840307a45838fa500f62c4c6408aff0b8a2bec0c0805b07ee08045878b15027642ec8cb421782760e242b242018402021c8e4420184021ed458b420180f62c4c64083f70b8a2bec02d81e9160e3e9457f81810c2a1b942a28b0904022c0c28584270772085c70b8b10842f07a4583807b1626171457d8aff0aaa2c52100cf5d1706466c87481f083d3471410081e91631080603d8b1315fe029c5d885c7161e46d458841e99dd62c340758aff238a01ec5898d4923f6007c58a850f071e07a458787b51eba147c30741e980f62c4c58a838f07ee320457f85c515f606041b891b5068a2f6423f8b11081e1a5a03dd1cd00f6157c58c85c501da47ec6a4801f1eba07a203dcfa523e2157c58c85c515f62bfc07691fb042e2c5c2018181161e34f400e804904022c3445c8b0300f647d22e2c5c5162603b446d45c595fe17140c28b1708e22c3c8da87ed162117162e289d5160d183e44691c71605171e208825f238517162e28b0f1612051c909807d0172007c1c045c58b8a2c340248ea9161117161a2838307e63e94640805f004e029c1bb8e011c06020c8df456583022f6220bcb0f1606091c02f8c8107de2edc8d88b18837f2c642088b11082e2c5c7af8349010e017c64083ef037e2c141228dc51bb114be2978415020914be27580a71f9113ae5c48aff01de2c4c237cb09057f0a9c15f82b915f643b4585442b816e3e5c58085ff0cc610ac58584eb15f60afc23744eb8bee10ac58580b71f2e2c042ff86630c2e063431f846f9a522c145b38afe885702dc7cb8b01019e029c15c8d291cce2c12205c03906fa2bfa164c1fb048e47c401380a71c1a190c03a82c9026e3ddc1538134863b47c42144305961a00ec1ca81fb1d2e472216bcafb031a37e20b1c401162a092c8f8838d02c62c1404282d7160640c42f042d7962a0e340f68b7916160afc57d8f77031a46120b1c24b23e2058c7d3903116050b1e6a9853685830e341c98b0f1a822c320f4c42b1605066612d8fc882c70e342f0875e824f09a47e441098a8a099c082d19b03dd028e0c28f8e814303bc307403595fe28dc05080350ac9028601480a70146097c73b4029804e00a400c802b011e2c441fc8d57161d00d601a80a700ca028458140a395fe28dc583803507de029c06681051606042405183051e0a0fbc05385031d060ad458440a396160c8c51b80350272028c0568ba11602395469491ac82132bfc51b810502122c0a085c46f03dd042605385cb006a469c18f4105806a029c050c70b0c260a9c74f8b0a806b09a41358b030c262c2a013c0a7004e0084017803515f60664587810b15fa041c08480a107de10041ff83f907e62c6458b8b11162612bc1db85870b8a29ac57f842d162a09a412f826b02762c0c5838b0b042e184c51b40a195fe02840828b190c3a058c58b82c1006a2bec8ec80f303021ac2082c0a102c62c5c010810b15fa049c58386111626041458191d903322c3c2988f5f17c2477c34f412783322c3c0828b030a62058c58b80a1058200d457d91d920620aec1bf40a1820a2c0c0cc8b0f006a2bec8ec82c701420b5c58c853103d22c2c12e8263160e2c1481891dd05522c4c32486a11f2622e45888d391619028606581051606058c58b8199161e00d457d80f3014232048f88b13160e13ac12f8259024e2c64582861f0a6214ba16bc105160600d457d91d901e609ac1328b0b160a0634155869a858f04145818163162e042c57e803515f6476407984af1622021c16382d7163209ac585818d1cbd0b5e0858afd02c62c5c2578b11093604145818199161e14c47ca42c78196058c58b803515f603cc0508c8123e22c4c58384eb024e1864355810b15fa0664587849b095e2f4c5884105a3c2096c58391f1006a2bec1338b0b031a0984582808502090b060108027014e033c64080cd08122c4a0b1c16316060b04133810b15fa0424083802d03ea0b1c2c342c182c62c0c01682c123e22c1c12d81ee85832c2c16080f3006a2bec16b87e70c36058c581818f02162bf4083805b005a46ec58282611e8607d2160c0f3006a2bec16b87e70c36058c581818f00b60b048dd91f28583042c57e810923e22c1c12d82c085af058c58182a7005a07c20b1c03515f6058c15582d71615058e3208b0703322c3c18e8b190a62058c01a8afb031e476407985c70c8a179216bcaff0c822c1c0858afd006a2bec8ec80f300360a9c584832f1eb6))) (q (q (ReplayFast.packedGroup 6 0x414581824700f628dc0fd91f1004e029c0db8b05011a06fc586803b0722062c5cc85f70bfe021c0058ddf0dba198c58881e3081a0a9c7b780cd161609941558b1915f62fe409a82f723a506fe0458b0f0696022c587838100f628dc02c812723e20414581824701162c3c2068b1103f6104c58b8f8f0cba09ec19081b7160a029c1008b0b037e16e479141bf824e0414581824723e201ec51b80590052022c587840d1622021c30a86e5023e2c4c20981bf162d080609381051606091c8f8807b146e0164014808b161e103458880870c2a1b942098b17023e2c4c20a8b190b7606fe5fb8b14836f047c589802901162c3c09381051606091c03d8a3703f647c402c80a7010a06dc7cc8e030caa1be4706818b161a0d2c7f383811632032c6e0820b0a960c841798e991615062e01d83912351047e2af808b161e101c033807b146e049c0828b0303f647c4053825704023dbc5828d41161a00ec0c586ad1c1a190c037811f1b85062e0458b0f080e0e041a181bf16222c640538257004e2f5c24d8259162e062c0b68afc84b311c45ac4257824e0414581824723e206fc588808700f628dc014808b161e101c0fd854905822c52100cb0b031a064477941bf8116058e6a98b0e82c3009c0538137026a0adc584402981162c3c0148b1907fa4722014c163162e049c0828b03048e47c403d8a3703f6058416b8b0b01162c3c03380291aa1058e09381051606091c8f8807b146e07ec0b082d71616022c5878067014e0fd420183fb16262c64588826b1be105860458b0f08e2464c58b411f854e009c0538137023e4752084c5312419022e03d8a3706f2022c5898127020a2c0c123807b146e07ec8f885e12419022e1b88127020a2c0c123807b146e07ec8f880a71fde105c1c583f31632022c582808d04ca03340318afb02121cc40b14109831a0804585408b820a2c0c03d8a37024e091c1f9838b1fde2c641b88417036e0424585826b037e080457d8ed10116023c57e8b1106920b2432886ad041605841d3420184d6029c0c38afd01161a8c06641bf820a2c0c04283f300f628dc1c58127048e07ec8f8816380b23a82084c105160606dc04283f300f628dc1c58127048e07ec8f880591d420fcc03d8a370716049c0828b03048e07ec08481e30c92377c2fb87af000e3b62084c18d15f6049c0828b03048e47c41538d18820b04141308269084e04141308b0504d22c64084840104ce2c2c09391f100f628dc02c852905f62c02084c07b146e2c341c3810504c22c14093826f02122de48ed8b00821301ec51b8b0d070e00ec0828269163210041308b05010a099c5858243024e04240fe8b0102c62c22084d1f100f628dc8db8b98820b0194093807b146e029c0df8b131be22c440828b0f021207f49034109837e2c4c03280a7073a042458b840915be2c7a084c07b146e0de41fc8087037e2c4c09391f100f628dc2af8b19049604249048b98821306440848b0a831f063c58441bf820a2c3c093826f00f628dc0538f97160200e40fe82c50bfe198c8d781ef037e3f22082c105014e10547e4412780f628dc583812704022c0c12d852e840347345898b07024e019c05382a904020fdc1f88b191622097c04780cc84032c1c8d98b070402095c582824d239a2c4c640807b146e016412c8257160a06dc5848b07040202ac7b5825d065e15841458b19042a3f32154c257160a093403d8a37161247345898c81160e049c100805907de104c20a8b17163209640c7d1cf031e2bea12cc08516e9095e03d8a3704ae2c240fc8b01239a2c4c6408b07024e019c02c80a71cda09642948413081a10541978b0d162e2c4458c8aff16160e440438255030634ea12bd1cd16263204583812700ce08040538b0904ae39b415f83ef0826103420a8b01162e2c4458c81b3010e3fac12a8dc7084a191a12bcb09239a2c4c6408b07024e019c100807b146e01640538b05010a093415486431b8e095c3ac80cd07de104c7118b17084b473c7eb8afa84af2c140428c8100f628dc02c825f04ba2c645858f6b04ad0afe8e68b13160e049c033807b146e029c7368529081a2c34588803b07223a5a093c56b057e2c3c100807b146e029c5898c8107160fcc2aa8b111cb6380435e8127160a02347348b030ac2109458c8f7b04aa153429481f91601049e587820100f628dc58985551622396c34f8dc707e6320429f812716060934593856517de0a9c68c8afa824f08142aa82bf014e049a29fc2050aaa2c445878b13057e029c2e38b03024f049c29f45c7840201ec51b8e5b0d32379c0db824d17de158458c8f6b13960974726456587e601ec51b8c8100b22c241978b0b1ed60aac8dd8643164d155615f80a7011e39a45818b13161e01ec51b8561163209542a681f91602155414287391ae5155603d8a370ac22c6458982550a9a07e4580853904b309647fe42bf961e08042aa85b5057e15842b58b19162615948c68b028acb08541f7807b146e09542a681f9160208a458281b71f99153603d8a3719023f6215fc2010ac22c6403d8a370ad62c4c1c58c8121920fbc02c8027014e15345818fa316022c241978aff16160afc0c18d2923ae2c1489b8e0d2375153603d8a3707160fbc12a8b09065e2bfc585818317de2c442078b1717ba16ec2a686be8aab15942aa90c88acb) (ReplayFast.packedGroup 6 0x2c6c6014305899631ca17dc54f17210b5e1ff850906ee458c24b42c985e20bfc4d242c181be0c8c171864e857f10141db42bb89e2147c203847e85570bac8a142a9991e194a145c04b17650a0e6368c3902de2d4a13dc04b0135097e2b98f0684bb153c12cc5970b9d095e836895c843327d42a088fc841714f411f84111fc50806018821304ca29a20fac1f504022a440fc8c42840307f40fb8a8e83eb30fc54681fb18790796023807c83c316a478341dd8bb634da0edc5db1ead06fe2a98eb283770da452741b78b620fb20c7c1a31a35062e0c5858d1429062e0c5818f1cb906462d985b522b9063e2a7818b8b16163450e4163847609042da853507d105860178a62826b422429c4127850a0ce2090c83d07222bb208fca6f17d104261478cc481e311048a940c79f8a0b62059c4cb1ff6116a056c5410799029e2a08093099a1ada052c5450a71028e6c686f481333554806408b876214f203dc09901d20f92039c4cb0992282a01ac3f50322182a014c0fb02d9009e401880b05ee0bfc406401381c23b4a007c04f2181002e2458bc2801300240058b03048e09546e6400b95fe00240568029016201ec51b80a7004e2c2c12491e9160e2c4c237800e8013002403d8073005203c40058b11006a058a005c01315f601ec1fe83fb001501ce0048029016e029c34191b2806b004c57d807b07e610041ff8b1300172c6401a8b168013002c0048b03004f469c01480b703e50026009807b146e3ddc0048029019e009c5838073064217ec0048029019e01ec51b806f0146000404540738012002c0098afb00e60aec04540a380262d62045c027160e004c57d807b09ee28da039c01315f600a4067807b146e021404180a5160a2bf43f58dce804f0024005801315f600a4067807b146e2bfc0c08dcf16120a9c1978027010a020c83a402780262bec0148aff0302033c03d8a3700b20862004c00b00262bec01480cf00f628dc02c81fb03f22c1c5808b0901de0cbc5898aff02720604004860b0bee009c0018dd08013004c57d8aff030201ec51b8139010a020c8638008804f00a4067807b018e28da005c01315f600a406780b900f628dc02c8b0b031a002c58380ef16262bfc09c802716060aac3b180731601009e0058b0701162c2c007c07b146e36e458080390052004c57d8aff027203bc589818d019e01646948b0523763834895400b811601ec51b800b03fa07ec0848b0103722c0a005c029019e01ec51b805900262bec585818d0016380c321861b004e2c0c155811f001e3f42013c08b00f628dc0138039160206e401480b703e9009e045801315f62c2c0c6807b146e016401480cf0016009c05385c51b7d002e0458b0b00262bec01480b7010a00040058b0501462c040dd8109016617dc6ef811f17422c0a08fc2ab03c5042601480b700f628dc0fd81f5160502ce01480cf00f628dc01380a70b8a01ba051c08b00262bec585807b146e07f40518b0305561d3a051d1eb01172c2c045808315fa009c053816481170a9c0098afb031a00a4067807b146e0164701861b00262bec03d8a37004e029c57f8dfd237d01ce004860b1bda17dc001900700e22c341c58d3f161d002601480ef1626004c57d80cf00f628dc00481210a52356458685fd200d004e03d8a3715fe004c09f8b148027028c581807b146e01cc0fc8b010052004c57f80ef1626033c05b80a70a522c3480385610c022c643608683155a2c52039c0b30642028c58180731bbe022c1538dc3160a1b74014801315fe03bc58980cf00f628dc7c28b010ec62aac77880a904aa2c2c58c909b0b9616e458b81058a1613a2059c0a3160601cc6ef808b054e370c582812f0052004c57f80ef162601ec51b87f3050643340d881e3162a02a460440a38d0a022e009802900f628dc045802900262bfc0598b0f08e22c5c0c280ef16260fd458a850f00f628dc5668073019e016405188ad12a61e440ed860a814700a40098aff01de2c4c0598b0f162a143c2388acd162e01cc067807b146e01648d08b11014607740f08868816701cc6ed8029002603bc589807b146e0e2c5f091b280e700a403d8a37002601cc045c4eb160501ce2fb802900262bfc0778b13019e01ec51b807303f22c0458a813f200e14a458640738052004c57f80ef1626033c03d8a37162a0e5409f8074802701ec51b8b0701162c0c0fd8013161e11c458a8b1700e617dc35c80b316260fd41ca8507063902ce01480cf00f628dc57f813f058201d2039c013161e11c458b8b0701162c0c123807b146e00a4067805915fe028c8e44013960e022c581824700f628dc0fd80730bee376c6ef80b3020a04240f2801306f5041603d80f1005102ce03d871e80e701ec51b8b0701162c0c0fd8029019e009c0538073026a04dc53d807480e701ec51b8b0701162c0c0fd8029019e02cc05880270b36041458b846d162a0e34205807300ea2c0401d8161037a3d945864105848e01ec51b81fb07fe371401480cf00f628dc02c837f02122c4c1c581048117009c053808b0d0a04d2082cea100020b12045c12f026e2c1c01480cf016e01ec51b8b0917422c040fe842b224d00a609391f101162c3c014818b020a104c0c78b16820b047c589808b161e01ec51b8127020a2c0c58a8d3f0609062e08f8b130052022c5878067024e)) (q (ReplayFast.packedGroup 6 0x11f42da85f90c72354c329463989fa13e42cd91811db60e02011c2eb004617e4276811505c2002a301c97d016627ba2fcc1f1089216d478d84ad1f75173e2da82a88a3306ac50641178b260bfc2da8cdb0b3a13743838f1b0cf6045a209cd770a19102e4c484c51331028e0518e2085c71dec5e441f1889207c417184130a323cdc2059187122a3cb488c906109ba05542e790d28817008c17184130a32102c0f845cf8d021cbc2e7440b889206ac2fc8911081644622fcc4c50d62245a28cc41305c607c42248f2d09ba19a45e4441383e2112488c82e303e20bac209890b052224942c88e27124d11be1f885e488270bac2c9828f075a389c4b543ad82aa16d41d6844905fe1bfc340872f0dea137419fc46f09610b8e0f885b505d6008c15482e3125225b479b89c70b2a27248d2875285c707c42da82eb00460aa4224841309da44640aa82e322fe26244a58c0714250b8e17190611446146451242e3898a31944ae8c9b0c590aa622484fb0d462bd20f8c5b30b6a0bac0f882a905c61adc4bf8941051e0bc415086651b4a19e43448769064e05540d590e113f90b8e34f89ae85530bac0f885b5055224744b0828f05fe0a843328d310cf21bd437f84dd1c650aa62d981f10b6a0aa44878b630356435c49e42a9851e0a8422485b50cca34c43388bc91e7e137408e86bf096109362248f3d228e354c15441b19cd608ea063cf4f0892166c8a3847d01f21592011c1f1089216d487a849b0b663c2c1b6836506ce1a8439081371e7a043434d82a9004606c40e8846f179a3f14063820f0a723a5438f8473028617c41758317042a093419f82e319150cfe2fc8215067e41cc11a86390c0619341048b228c7318e45498a8502de290231cc1f90e062cc2171cc8718fa2a8c60c838d05c625ba2fcc253049e325a19fc5f9000600e45498a85157e060c171833e8bf339440e78c4b157e18e406c85f900dd09365678ca1198632140fc824d0072394238fc20f0a723a5423e85830e3d1c862d985b51e160d9c350836d03e20bac7a790d70aca44ec07c84dd21060b6c390807d023d1c8640f88071076152441b469b889243d479e90d70d2e03160628a72878b3be411d41f1878a3d3c22485b5055216cc1e286a121ea0bac23090d706da14a41b280c708de137427c84fd0d5a07c47e290650b0e00cc2b2828d0d36070423e81431cd641cc390895b1c4d1c86441886d116a1524457446f889211bc78d41f18b6616d41e282eb0b3611242c190d7018a031c23083650a5216b487a84dd09f213f4239871f0d2e07c47e18e6b20e6047c3fb88810ff61fd439087f88e3f14a410781c50e3b445c29c40c7889216d4230836506da16cc86b82a90d4243d41758dff08f21ab406346f98b0611f2372c2b3062d0f161e286f90dca13b484046f9878a1b942da82eb09f613b4817901d05e6137414884490df21c742cd908308fa0de41a890b28e3b0bcc3bd85ce8df3122c08e812f0f923442372c4490b6a3c6c25884ad0d7f354c23f43c58dca0f1435f85ad08ad1afe29581c70d7d0f1637282eb0b660f144db8a0f130e1a7c2958a13038e08b42c890e70a710f161e2897706b61c7a1e2c6e50b5a16d42d9869f0a56071c751822d0a7215142af8e1f18e6199433683c507960d6c698862f166e19744f389eb05c63e1a372c3b908920bac2da85b306b235a41bc91911eaa1a7c6a986e50df21c7438fd1070d9619bc1508d87051a3a0c48b471d8b6a0bac37280b30df30bac4db8a13130e38840048b630cca05bc33c90dc8dcb112488885a30e0e1c143878da50ce21bac7108963131221dc4c286e51e3612b47a28911051e35aa372c4dd09da2a2c4c146bf9a5a168c3838da51c3e0a7c488828d1d051ade22484fb15ea165c2e88de5032a4602358c1ab16c51ab606290088d47165c256847a8d4313ec88a8597095a3ec234fc54f22dd1a6e03390c103863f9c29c44ff89fe3dca1bcc379096d1a5e086810f00650036070800c8d0f0604727468581c2465a341c4bf1e490eb61d6917a8cbb132c0bc465b87f21cd232ac3bb23c50aae2ee82aa8ca30fcc71f464f8baa3c32324c4d9209d191e0a18d628c8b03448924641850a3a1231fc1431be518f60328ade8c3b0b5480b46158b2e3f92308c441227d183e07491608bf70e0c52f45cf9b52363a2e3c2eb215112062cd84808b8b12fc60744158a6e14f420a8ba88b7701446cc4565822204540298f0a8243048441e838d07120e145724121824215941c9838f15d51596689839515c104860908d148aab408467a454d84ce07ca194c5a90651152e2ca86768a9306ac25a44358986057c21a453f89aa1482297c5db1ddd04860908d20824f0bac2ee81268a1b132c0ba450b8a4e36d40a544f782be287a113c093099a196c11344eb8a8245aa274c44309da4384771834d08df12b423c42cd9dfa2bba0eec2ed03b907a616682cf04ce07a2215cc4517e204e455744278d0e0ab2212c2ff11a5105e27d841388923cb2206c2910b4a2d8c2868d88881705548b444098f52366a1f7c48f1b350fae2638fd287cb0fcc7bc43cd88860ec48ac8466874f334c7e2437f891e10742718f4880f7022c29583eb009a08bc03d430f861a443c187437b978e2ed45af8a61170e184c5d1437982ca05ac0cb84b0865f2b941de8ae2863b) (ReplayFast.packedGroup 6 0x5042388b7317aa020c02f852722722e1c1ea8231046e08d4307817f17b62eac5c98bb5179e0fe41a48245036a010406f8c2114690506011811709ea05a408a80a10b720bac2da85b302820c6c791826b0a4e44e41ea853a8283045c27a84f10b6a16cc293802302d2045489c808907aa08c411b823501d20504066815702b309a429d4157970e2dcc5e38b9317562ed45d181f70581050608a806100ca0dea08dc3d50a6d02862da85b30a42008c17585b50b66085427a84f302d2149c05082910282046c422815f02ae1dd408a8b7282af211426190d51a723a043078c3b151244e45928053022203cc07c8be70246186430287030786362208dc1a3137e057c5b981150882046c3088e81022203e48914141814216d42d98527004613d40b484f305d6304c041815f02b6055c4df8845170e388462e81150cda110408d8dff0c4a34e43078bed028231bc59480d1049a063c12185e5054e0bc414940a18b6a16cc293802309e6435427a816905d608544b687990f36206c3ce898f0346130c6098b8702ba056408a8441023634e4740860f18de2a7459480d1006e093412b81f118a608ac050853a83e3090c0f84293862e3182121c24304920c6c63042578f3a1e6c3cc897f0bda090c216424d87f2350463541f1873e0f0c1498d888363130c0ba862d0c5235d43699014835311046a1811a82ef3fec6c2417181a617b208bc5b5018f16cc29040238b6616d486b82eb0046031c2cd81a90362045c2648c94822f06c41758023018e166c0bb81a90b6a05c44b389231c86045c266824d075a26aa0b8d061230e16942248171122a32c4266915312f505c67218e2116c619940b88bc483630bac01180c70b3606a42c481b120c2389a0d8c0c70b360bac2e780230b1206a42648e431f5a24620d4c5cf035228944e4899912ba13240d58328835316d483681a9132627044aa906105c6137478d81550e8506a683685a5035207c44b541a98b4a3a2a0bbc0c70b36162417580230352173c0bb85a50b9e16d426486cf0e2e1a2433c81b1081a170426e8f1b02aa095c39d9091090a258a206c5a520da41fc84841b18b4a132436786891d1619a4836907f0d6d06a6063859b05d6008c2e781770b4a41840d4915b130506a6063859b20c20bac01185cf02ee16948ad80c70b360bac01185cf02ee282c5048945229e22820bbc177132a283483085a922b505de35f81770b52102a0bbc1770f6626e20bbc4c903564244732848522fd031e17585cf004611242da81770966137406381a90d7e173c0d889950bf228320d8c40b0b52132436786e70f6626e48178a8a835316d42248177096606a42248f4f02c2159407c90b308f906a617580230b6a05dc32984490966031c27e84f90b9e43d479e810d021e1ab423090c10a323e6c0de81b1138606a44b643298b520bc473241b18362265483089570b5238841788d890cca369433c8689223e05c419341b1899206ac7f4817b012206c20d4c4c91c85031e2da844902ee12cc32982eb0b9e008c06381a9065211bc35685f10a32152420689168a9313742a445f18b9e1ab426e899305c6255428ccf4f089216d42308053069a43d47e2446f8b4a16d422484b309ba0bac011863905e630a42da8653089206a401182eb096613742d2863908c23f2c1ec8b6302e205cc5924329938225ac2d281f1899230b20d4c5a50b6a112425982eb004601cc3798d75035238844b541a985d6008c26e85a500e616cc0f881a9213e0ca44c341a985d6008c26e81a903e216cc24189770b4a01cc1798329a072151403981ab1b26367c19441f18b4a01cc3798d751c42264a0d4c5a50c7216940398c2c818f0bac01181a9018e07c462482eb03524074063c46f035216942da844902ee12cc26e865305d6008c87a85b30a321e04264871b19620bbc48586a309263d3c23080c7101a0d340298471211e1a6c2f882d28a3311bc14884c90b4a008c6c4446f8352162c17589670ea60bac0d48967052216942da8177004609348ad89b2849b259c22484b309ba11bc4d0824d092a2092237c29112460a8417f87250cc906a60d484c90b6a11240bb84b309ba1d5c2da81770ca606a426683b112f506a60118c9482ef008c0aa86ff09ba2a6438f8177192a0bac26484cb03523d3c4d941a983523d3c8be41a994f238d486e41778dfe2a642e781770992132c7a78a0c82ef1bfc54c85cf02ee26547a7840a82ef1c7c37f84fd02ca03cc2578a9909ba12b40aa82eb0b9e008c2d487170cf205dc787873b049e1ec44e187190c5e1b3c3738f4f137246942868e2d16be14445ed8183035211ba0bbc5a90046173c3ee81c702aa3c3c10282910dfe2a647a787190c5e456c28c817720160244137823a8e3f1bfc54c815505d6173c011871f144a27244cc81ab099216a438c862f1e9e1434509471f8dfe2a640aa82eb00461c7a390c2f30b4a1c5c2e086790aea434a38fcf4f0e3d18e64c9863912d51c7e2d280730de61c646ba862f1c42264c632896a8dff12b48d146bf9332284c2fcc5a90bf10256069809484af1afc48b82570e751afe35f86ff0ed2272235fc9991f4225aa35bcc491c5a2462351c4c918911a862648a0c8cd306ac857464d83e20bcc8be433f88920cfa31cc1ab1d8117e62658c2c83e3132c8bc402383e2166c2248023025e))))) (q (q (q (ReplayFast.packedGroup 6 0x16cc28e847b08963b5a0f5c5b50b66101c6d941b58b6a16cc29384f1008607ac2958e87029506c68c8850a812b13742798095108a06c44204095834602542468177143d025604a8a0683230454308811081b7068c5ab8a5080873dfc1c040219f82008409782eb00b6064408b84f301b616d42d9852709e2010c0a580ed019a16d42d9852701da008c10690cf0a7a0f546fb823a8087016c1758191022e13cc06d804282bb083429d40438086420c0ae81b483d711f422681b595de14aa0d3c02f003e04620aed0832321010e308804280430bac170802081b7166c539878b0f26036c246873c80f307ac130803303a60f1429540218b6a16cc8ae82eb0b6a16cc29084f320b600843088b7d008707b43ba40218b6616d4010805b004605a4051811516d2010c52c852700b2020c08a8b7b034e068c0b7881310322054004848902ba0f541188237046a183c5df8ba7171e2eb45dd8347036a01040fe8f6680870454011816916d201e402180f5801205bc5bd40798b6a16cc03c852680430bac2da81910486093414d8256802f005c010806101e9095e097814d2332444a126cf311b5e099c2eb831a8487166c3088b7d0eea29cc0f640a385d6028c12785b30b6a008c5be877521fa184428282430542199433786790e22095c12d89bd0f5a093212dc2a10cde1c4433286d3063226fc0af852109ba12842b98e2684af25b418c896a849f0a3414782911f8e242a126c9c90f56057c39d906d03db420c7e3811103da423a121c24309862592121c291098626f40f8c18b1c4d07b61a591468147028c08b417782be104a051c05b00460bac26e80a302ee208c4d8848d137905de0bb8821136e06a624a899c82ef06c4406848d12d5056e0af81a8814713cc02d82eb014626e44e484891349028e175805b0046028c4de89b10912267a051c4c302b6028c097859b09ba05dc21e857d087e11f40af81ed09460e7417589b702b6137411982e90d021cbc0f88aba84670e74116c2050a7907b617589b702b6137436d86d90d021cb47848abb040a15141a2417782b613741758177136e057c25086db0db21a043968f091576029610280a482ef056c175805b09e605cc01190d509ba10cc0af843509421b5c36d86c70c6205dc24489ad06b611620bbc99b0cba0f2c22c415b85d607b402d40a3804613cc26e82eb02ee028c485896522ee258c0ad8593087e199469886d3093e08262de8207873a07c62a285368147028c490891f0363130c0af81b081470bfc05141ed92d6258c244895e836310fc0d4c4a1031f3ccc36b4177925225b44df89b9087e12fc0af84a119361b5a0b9c5b50b66149a0adcd871215016e2da85b300b6149a0abcd4506aa11f20a9c9b702ee26f206dc12f0b36019403380c308fa0c6c2c28dfa812b057c0d8405b804606440b4805b1862036c1158023012a06440b4805b184608cc17585b5042a054c153812f17ce306c0da81370bae304c71e81811866049412786191bce08220a9c023012a06440b4805b01b608d4592823301de04dc17585b50b6602846198521182613c40c180d3227205140a490f700ca096c78940f58232053a06dc023012a06440b4805b01ea04bc5f382a7184e04dc17582151862056c0a981571512036c72a8173031a04946f4861e82e730c461982b9183e07ec380887082b709241238c330572307a0a9c023012a06440b4805b02a62a240abc14916e5054e0118095032205a402d80f5025e2f9c1538c2702a630cc15c8c1f0e16304a0a9c023032205a402d90b481eb008c0c8816900b630c417582d881433d8c749405b8b6616d4290815700b62d2404a80a100b60b440a881530252463a02dc1570106028404a81370046016c02c80f516522e1c1ea8231046e08d48c7860f18de31346208c5301e631a40da80391ed239ea07ac505012a13d4279815700b604dc175821502fe036407a815b16423a3430c861f0c3635646f38dc70c6a17f40d78173167a08ac1198b39165e06d472b820716662d2c12d831a82e70bac73d8323165e2d2c11681ed062e2ce459982a703f6370a0adc09500b601a4279815701ea052c219828a81eb0bac0978145062e00245e38231046e08d45d58b93176a07f4160405b812a055c09b802302b63a346ac805b01ea05245258231046e2b040da8aa881eb00241188237175606d45c9405b82b603d402d8083031e05240b9418f94960f5411b860f15e22aa42f38ae682e7020c0aa913907aa08dc3078bdb1726179c5e741578142025401182151f6a05bc0ab415b82b605140a48a7682b72d7c0a38a6082af02440aa9139026e05140a48bed153a3a3430c8d590c0a17f438186450772050463483c1070e31bc6a28c6a828335a48c840a1812a0bac2da85b316fa14fc3ba8a990c1e02846ff8fb881431dd42d9853f16fa2a64050814918621dd45be80a10292183c5a48b7d02923ed2050c1511a82451c16c40958a0a008c2da85b3042a02842d281410c222df43ba811101e603e407d815717ce016c29381a91a723a0430784dd18762a245928c13010e04e406c8037024605cc0c086190c36181431a8095035e0f0c39085af102a19bc1d0914b0bc5055e0a082eb0eea16d42d985271a821dd4293860f16fa184408880f914da166c16d8fb68283008c2da85b3042a045408b84f502d2) (q (ReplayFast.packedGroup 6 0xa843368625014625da0b1c441051a0a3c48b859b03d204c408880531da9053e01e85b5029e0a3c3e98916829f16d479e844108c2008c01e87970f2604340d580211fba1f4c15089170cda3ca468e862f133209bc0bd85970122053a0a9c5b5021a06ac01e80230522058c50d88a90332210c3e9894f0b2a077c178815283330a440d581ad16c605d6177825d143d058e0b1810c814304340d5803d004628144c3815f014245a4177825d1425054e2138326821b00f401082eb1382008c175803d137a00f41758153136e16d44d1817506ce26b420f836506da25ac0af89c50f561eb4011888301ea209c3e98f3d124e0b6434b810d03be07440b58c1d185e34a45c48bb3047505d601e82eb02a626dc2da8ed482a705d40a9418f82be05dc7108509209619920bac03d0042008c17585b312d6057c0b9873b05de063c2cd8174831f0bac01e896b02be114c0b9873b05de008401185b320da46942cb817582ea063c81a415385d6008c01e845302a625aa0c8c67b0daa0b9c2be86ec82eb137483385d1139105ce33e867f0d8e18bc36c8d850a1a142481a41639aee3c7208bcd871b161da2020c43f1b0a40d478184590906137c1df804106bd042e39d90dd18ca0bbc5128a17204e40da07ac1a51c42188c051c4911fb5025611882370a563d5429e40798b2e0d2c27f8380807b01e401e82910042008c2d98e210cca1b4c33c80951c52389c2b985890b1a062c261815f05ce128417784dd0ba2288a04ace210cde1c446974079807a008c04a80791f7e028c2208e211b4a1a2433686eb0c5e16d42d984c9035636443348f1d05de1eec3de892f13be166c2e884dd0a26124c79e8461021620b2051c03d00f2025401080231f0239cc7108da50d1219b43178d910cd23c74177825d140d01e6010802305d645d404a803d052216d42d98e210cca19e405184410f421e8c4cf815f01ea0b9c40e8f3d021e11840f6891b00f20b22051ce731c42199433c86d3052226c408b815f0b36028a08bce210cda1b2431786650cf21b4c1488777123e057c54b858f1e12331411985090945025601082eb1342008401e8023012a057c4ed4095812a00f4148802303e1025601e8e210cca19e414882e705de437478486d3004216cc261820513ca165c04a85d0807b045c2208021007a1f04011878f0b6a3cf4230836d00f207b44ca90611c49045e010803d0046262c062c9832146115a01ec117018a008c010898b214606ac01e4117818a008c010898b05d639cc4b140c585d6031408b89690b1a093c662415985c22dea08bc48f12bd03160118021131606ac062803d807a0cac6f086890aea3ffa01ec1ab0fae09241378ff30b6608542d18ff10e0e1c3c0e3862b0dd605d40bd8a8b0a2e0624048803d01aa106c1fa83c90bda1e1c0b1856e818b123c3c281ab018a09bc0ac832a818b124c247880f004203140d581171b220566344868b1b4a1a9a08bc4410b6a118479e80230042262c085811702f602440a7859702af24344bc414f821a34342dd86971f3608ea08bceff0c59042e08781ec81eb06942498a971b2e18b206dc57b0a6502f68478fc681471cec17482ef0466128c26e84e10ba226e2050c74b064d01e62a78df500b734e429b404388220eda010c0430146028417882970b6a016c01085d7004601e415086651b4a34c433886790d1234ac88f8baf09ee164c5b1906b17923cfc71b840304a204ec85540a18b6616d405185d7008601e44cc8d870cca1484698905280f33ebc021c5b30b6a148405180210046010c03c8917122616d42eb891909ba13d465e8abb017a1c1c6d28f2f014102f618c89188143151426e84c30ece16cc36a849f073a14ec115820d1e3101e62d985b50bae0284179811709ba1d5c4a784c302be01e486e40a192a2130c0af8e210cca1b4c33c8f09040a148404ac4dd09460e7429e40798cfe1a0436c872f1bde1282021c079012a01e47ba84f30b660bac01080c10142018c030814f00850256031806102a21d3203cc2eb00420b62021c2db16b6009c5dc402b89ea4672010c02b00b616d42d9812f026206445be852108da00842cd80a30046161c15b82c3012a0bcc5dc402b8b36010c278802b0eea34fc5364043846a11fa015c59b05d616d42d985d70a42149c15d84f50872010c015831b08fa1614169863d0332042a021c02300b60aec2cd85b50b66149c21981570a4213d42eb80790086008405182eb02b2036c23e8585017a0b4a06dc5b50b66149c21984390a42175c08a8ed7003e3dfc5d98ddd01ea036c0af884481eb04540b982b301e905ce17987a482b3008c15d859b0b6a16cc293843302ae10e429084f50c7a056203cc59b0b6a16cc293817300f211f20b9ced71192069c0a540798b6a16cc290859b0b0a11340d881b48087010c23f84f509e60bac2cd847d0b0a01e416984f1004605cc2198157017b3c8c29e4079808611fc27a84f10b3611f40b98439033218f403284330896113408580bd00f1042e0328f051f2e022411d40438b6a16cc29380430046166c11a84f502d213cc0f5802105d600ac76b827f1efe0a346a087751dae069c5b486e50abe09b41028f3505d1010e011859b046a13d40b481eb0b66042c13f82690ade350402187751dae0ad40d38b688217166c0858234805710e401542358b6a) (ReplayFast.packedGroup 6 0xf9606c83e4832b06540b44433886635322c0c4f50a3d111622286488417082c29c40ad899a02b21e6c4d30799037e06f91c0802706140094105830a041212ac2550bc115ee1f98eb68aef16a43ee4573a10a053e84a814f091e23ca0d4c1a9091a122440e41a9835220821b7c5871cc211741b745658912125442045578b6608e2293c5df0a4d15262658f1e8a7f0a3c28645018a023a42249c2eb09261902242ca11090a288a29dc4c9099a24f2299c4cd09922262290c4cb099a24e2255c4cb0955147626584c9114114660d58e38898313042638a148a1b132c3b9450b81d23b3a284c3bf1e7913f626684c3127513e622084d1096212dc22884fd2301097e27c825e89ff024c00444fb9a5a252a27cc57708a913de42e85be89e70c7c19e44df892608e225fc5390a7a15641db44b384fa0bac19e43118622155c7ef44ab899a2252198c89d10b50cb61968330894f269c2a088d6826b3e9c09a41ef83de42247d5412b85aa0c2409582ca893f06ac68744939d9e08f223dc36d017910be21b842f019911be6a98fa888d3133c2db44679f4e3e5c11c4463889213f48344459816a02e428144518886161a1b4c04508cd0d8626c836908c611841b083be86d31364222830f077e0da4234444f83462dea226c58b097a13846b7444789da384a113c541044d056e261815a886b03e4167442d86120332213cdd31eda40ea0c8c2ff21f613840af81910e51105625f843f0ed63882209c4d521ad103627691a28593176c21984d70a4d055e0ab891b02ae0b244af415782ae0bc44868936855317542a782a90c9d102e6d290a0880f098c3f14403851236021eac73b05de35b2154c2a90fc50f1626684c91399094612883c5077a0eec5a043c599da0f1c5a2406180c21d541dd83c7148d09465a38cfb078233ba118c61504a10276073809c802f005c11841ed802e07b2115c0170455080e00b8202817b005c05e43c3802e16ea1dfc0170d2d043600b810c875b005c20a43a7802e0e9a0dfc017037d094600b82508743005c6f8400f802e003a1cfc0171ec90dee00b918284fb005c13e430d802e0c321afc01721810d1600b908e865f005c7b74329802e39aa18ec0171aa10c6e00b8e768627005c6b940cd802e0332019c01700650c3e00b844684bf097c7a9430b89f61dc2173c4cf0bad0b9621b828905c7153c54342d3993619f2160c2850a9e2a1c6af83d30a6d0aee1028cdc8563153c72e42a98a6e08ec894428b85de0b9a11dc58106aa08ec762409f86da3c54233404d813e33e4026852a84db175434f406789a616da032c5a912ee01942d48067098a25d2033c5a70b5225cc26785d7208501962d385a912e6410c4b884d10551018e6ce851680c30cbc52140258b0a1be200bc7c5004a005c09b82dd0515009600b826d004a1ee4246878300c60184766857f0f8d0186246802500c20bbc18587c70b16336c26e82bb0b421eea031c59b00c2019c03280631eea11f480485850561005e0308741002e0b0416a858f1db90b06030801705aa00947d6876c8577019c0318e5885732e5452b81f917190ac618582d28527133c1ee40c389a23d32060c49b076d0186149828b0f8a00943a882b10f42019403087c30b1a030415980c30bde07f40fb8ab081870a2c012829301821e0c15985830f420bcc32787c681830a4c01287a100ca018c06082ef05a616643e382f30f0503063e280250ea21e843e18e450e0e19ec2c682b10186030403280610bde07f40fb8ab1063600943c1829105ca0ad610287e2856300943e287c31a4e3912150c5a721fd0a4e16c828a84db018c033859b14d9005e031801704da019c8a3428b80c601840a8811f0e8109b6012876d1f5e1f12134cc8718ee14c4646426783fa2ae2130c58d0b1e21aa12dc5370a7a099489842599ca60ac212bc313221d0946187830d04b1093e17886770be63912126c0451a91090e004816f170906c60108240824b06c4092423b8956103c1aa423583023bd2118c59b08fa1614115d0e91a45080e34b846483db1144227803283d72c6c18e8b1d078e302a0dac3f7085106c62009200835b03fc577419995de4644295418d87c63be20c4c4390add05d62d285a91331059e5338a7d030229920b1c20f0a71054e0a9818703020634608415382a605fc0c48bea82a72f945f1414f89121214470411789963a6a086d08f21e1042e6ad8e8c8147196c7378a9e814338ac101404182ce2a642538462807b158429c402388223f82010c021007a008c086804113263f742da80a11416285c0af81171c422554336862f152e068c3e988488143285c0af85b308a6388408b86650cda255436986790c5e166c0854041807a008c08681ab008226340a78da50d122d8c0ba832680830284020815f007a028c33686c920fa3612051c10d0082057c01e80a1035600840118fdd0b66361c15082a5122e0a340e3859b02a61b2c362868f0c621b9c193832b02f60bbc1378091014608ec2438fa71bf620620a9c43f1b461162020c0a108a604340d58021007a008c7ee85b30a1a18b431486310c5e35d436386d30d1a361c19382ef029e169c81a85c50b5e137402089170efa102a020c0411c3d053e710898c814706ac5458f5109ba17444cc40a1821a06ac01e82eb0b6a02840a9887b029e20641708b7b02c6))) (q (q (ReplayFast.packedGroup 6 0xd6412f816d049e2bdc4ad81c50ec6053c68881cb22c90716255859f0e0e369436281c5192a19a424488a4849f05b412f852b084e256c127902f13da0cfe0a7901d1a2232548b282f70e9d093e0b6875f0a5507162d68d1f0eb505b60b681c512b614ac1b284e90b3e1c1469887071b4a134419f84dd0a323ef41df416d82da14ac213895b05da43540ed8e2f049e14ca0b6c52b02da07144ad859f0e0a34c43838da509a216b41b2833f09ba0efc28cc7011b510efe2958cf90c6a388439a41c58a561c6c57b416d8a560db41b28cf90c6a0b647e08767084e256c2cf87070e2219ec34781c520e643e477480b501723f8429b855d02da00cc1df8129029905b6295802d02da0bb42db845f1b29071629584271f820d943a88cf905b20cc40e290a70e5e14d431c41c58c6a071418b885d040a3ab439844278a9e175439c425f8a560d643a6875912b6167438387110d8a1a3c3aa84270bce1d8c4f6825f189214622f3c4ab04be179a213c7550a560b643a690bd0eb2256c2ce87110d1e1c1469887070d8a35a431a83590ed21dac3b6871d009241cc2b4856b084d1db629583590e9a1d644ad859d0e0e1b143b587690e221a3c3828d310abe1574213d1110a32129c21388bf0a8224e23b5c5ad08b61d6a3b4c7550ec70bb4149475b90aa150444a47558a560b643a6875912b6167438386c51ad233e431a83590ec627b43aa875b0ece41cc02485648ecf15a42b087388ec714ac3a6875fa17a176c39c85511fc2429a3adc75b0a82444442a475b912a293444b47598a9e17548b787388eaf317438c88808eab424462485a7146227dc04988fe8ea316142c1825b076e032c05c80c922621c7a3a6c75112b616743838da505b21d323a8c52b06ca153c2ea910d0a6d1d3e10f85ee8e9b0c5c2958cf91692339c41487010126361c4a0474b8aba15a429b8f5504811d0e7aa85368db72b3c6508ce5190a015c10b46bf8db6055a192c7110d1e1c1c33d886f10fa0c944424565a0661afa28cc9b911f21464506448d8aca276424688348e830f4439ec55f0a6d1ce629b805b0ade43247f0471995ae322c0fc81fd1956333c2b0916c80b7157c02d44698bbe11a2380c8290e02150438c473190ba1cc46d088708e6b21f44b6891912fe23541388541012635e45158a2d145e07e47758a28807b433401e4733a1d63212398c85d219621421d6cd4507591cbe29c85370426032c7f0472d8abe04822f0c1df0bf113f644d809310b113063a38ab503ee2b1a11acccf19ee31746788cfd19562d245ff824700be0fe411a440783be20221f0c59704ba101c390424f898213f44c5824f0bc109fe05b827f04c6137c11e83e10add1ca62ea854f0a7214dc39483b3016e10ec87247299f0642f410941e183c22342393c26f1a151c9626689fe8c7318e48534169819205a2390c5d50a9e1c84327455b8a7a14dc2ad8f828e472ddc004411b8a9e175408d856e8e433af42e6461396522cf45258b331642184c5a542c580720b1238fc1bf0a711c7629c808d215a00ca2e9c5d522160edc2e980c914e11a8626586a08553165c13682a88543150415046ed8b4a169c50f46338de6097c3764419838a18ca1d5c3ab08311c6e6a98e950a6d1c666d687008e2f31a46388391153918f631e8a4a8e17354c3408031214d1c0638082ff05ee2582380c90f05e6247237fcd070dfe34141c48d028dff0e141c78d088d972a4c3658c568403080435346f98aaa055a053c065139e029c47146ed8b4a169c5034239a2e608e2372c4cb0986281236dd0b109121b668bf906f05e60bdc48841a3834a068c4e046d7909206ac41346cb870e3162364c4c3099227c22f2c5e515251afe1af90a68d6f00bc26883b506f11ab61eb85b68ab3165c2ac904884573f0411546a7875e14f2243c84b141e121c510452587661492351c95b0b3d1a7e45084e1113d1a6e0ce831e8c5321cc430888d11260644445461b8c52186a31ec63d16a9188e311869b07260e5466b469b95920e3c56246238c462b2a0ffc7070e1a196432581ff0d2e17cc049885e8d2f238c0ef88ba8c93192481145f38be624aa33ec5c920460e1c004867d02de2db2340cd531fce14da33ecb7f070e2e0233bca5303ee2952248c4910ff6123c3fb4491892a12444574669910e22446d688928c931fbc0fc8b648c7b0e541c58b5081ef015c07b4639a0a20eda31acd290e3917ae26a8d5c827b32ac09e8bf08bc717ac2f146338a560d7c29e46298c522adc1c98cb48c530e541c78ab281ef33dc07b8ad684cf099c8098aa903f6320a133cc9f04ce31ea312caa919260e2c648462399b2337a30fc3d32059186e55c8cb7072232fa2f2c5e518b5186606986328bf317e455b8389156917e61c68395197117ce0ef89ce8be32ae465d838b197d17b66668ccb070e2b0a2f3cc49114906be06c81ae8aab15542f38cc715a9015e02b8ad507122b4a02bc38d00ad178e2f18cf08bcf406c1c18ad08bcb0e4462b45e395ae0e1c67b42cfa16e0b3a206c59b025e1032260c4c113e612f44fc45e1899a130c4d444858b1a162c24245d7891244422e8c1ab091e343a2e7c1c722c913a627487748a5b0d6429645c185a23bac12045bb9712445c2b74589899239020c4c5db031106d607181b4849f1634127410587ea04122bdc0e10af5) (ReplayFast.packedGroup 6 0x7fc0e7852b06b2029c013871b05de3f042cd812f013616147a2912921360c7429c409b8b363a0c2c3843d013612140e2901d1f9e15ca04dc9ed0b461c1c38887090d8a1a3c31984550ed6129c81487d70356026a10bc5990c9d07fe29590bd0e3604d4013859b025e44046fd41e18b0e077611d8536839f14ac81980a705da00f42ed90a7052642fa0d9c74709822a920b2c0b7019610ec54340a7804e3f0429580a702370d9423d40a78236029c013852b0916050416a812f0299046e01381b3004e0bec2959033026a35a42b280490a560d6401e826702c9029e295802703ba009c2ef852b217a06cc0e7871b02360ccc22380a683bb0db47e083650179073e02685df0a563f0485e8d69214e00f42b28e3100920cdc1838d71061214e48de80cc836714ac2e3804f179635b476f82b3057a39820b2c4ab0b4606cc38386c50ed5046e2ef8469007a029e85f90a68137424c4794027813605940e7893910ca14844a390bd004e14ac08d8cf9125a22fc2a081cb01263254515894b180a029c4a241cf82ca026c4a38fac82cb026c7d780270a560d640a0811b19f20594244892b09fe22ea0b2c1650e0e16742ba850c82cb1b14883411b8bba0bac14285c70c82083477c860f016a0b8c27940a78fc6073c14290cc813b03ac120409b8136009c175809d0b8e2cd432085dd050a0b44694907305ba16dc295820f19820d9422f8dc8813b026c10b8027013a171c2ee82850556029c247811b10c6219c20f844d03c221ba08dc2611f59029e08d8628813b085c01382eb10d2163c147859f0e0e19ec660823910f20814174815f0556229a04dc1dd013a059413780270512026c2478fc10ac214e410280a7039622ec471823111ce453c46540a783fe3914053409b82ca2e24013828903ba027410b839b0b3e1c1c6d2809b0a561c6c774856b049e230c2a0893c849f403447085e11201077610b809d04c214cc2cf870703ba123c032825e83bb0b6c18686ce813b085c04e81dd19aa230c45d84f71179077604e81dd042e168c19887070a82369420941dd8b1e30ac806409d84c216743838da5013a361c427409d84c2167438386b3042e14cc04e886910c621842a0841f1b460f3a04ec21702ca09842ce8707013a1acc299824f03ba16a42958359061a21d420f83ce861b16a443c409d9b4a3b8404e85ab0446097c295871b1dd615ac31e4165842e0c3419f816501370efc1e485710b1a163c29d809a8793167c3838da5201a404429d85791c5d0786295854f0a6e09b485f4165804e085c2ee833f0792168c38381e103ba059426487a70b1223342d3914311d1059619f83c903c2131c2d1870f0dd6107c1f584dd0b461c343528027042e0c3419f81651e21078610b88eb073613340f043c9867e0c3410b8330873716342c789528663168c6d38330867f0c3410b839b07920cfc7d788ba867f085c247833e879315040e583c9091e17cc31a804d18ea088459543c9927a27e486f900c87370c342d187071b4a13bc1cd88dd0d2e14ac31a804d04ce2ccc6da83c9197d0e6e2d187071b4a13bc38686a5042e0e6c27b88ed1c7622f227bc5a30e1a1a9420f852b0c6a14b21cdc8c311d624042958635009a077c1ac8267166601a41e4839a82cb14ac31a816506b20e6c0fc8c9c89df15048068413a142243a1f0ce0720190efe19f848f00ca0f146bc88ba867f3ebc46143318396403429d8f10861b085c1308533061a38bc192c5791c4d0c36130859f0e0e009c10b85330b56097c16d848f0a561c6c186841b207e016c6b78f4f09ba3ce43db430d8b3e1c146988a8705c6151419885bd0df61374177847f0efe37fc19b4165a07e1774295910900b6157c21d87b70a7202dc0b2802d04250b6e83c885684bf223442984eb110d093e7208d7910d2123c4304217804e14ac26a85df0a4e104c02d41cf8bbe44247e0854f05c6062402d830d09de189a0d9cc951c8216a443e414f85de3ab204dcd7912a6123c49940278a56053c10a802707720d9c16c86350042170404d824f062e1afc6428ca1159e1ccc0d98039039e18ec3038703167e183c6728395042d093e0a780270136008431a82d90a560d9c4ad874b0b3a16dc1eb825f0a6d026e295802106c6334c7e0809b0b2e082c106872081370ec43bc808b041e00cc0f68efb1e5a041c37040278a560f8404d802705b20c5c0a086bf1771009e0a7802101360f842958317042a3f0466083650472083c01982d90c6a1c6c4ad859f04be14dc12784d11e9e142475280f921f2047c01386da849f14ac38d8635062e3f8402d80b91dd2015c0ab86da813714ac04d824e84bf1c1469885450ac20904168907309ee0c9204dc14f0042026c1f0852b062e3f04660836509a2450c11c820f0a120b6c2d1863503b643e42b49073064a220442e8c54813714ac04d824f82820b645e1409b8a56053c0108cc106ca0b6404d85b708be2f0a04dc55d0ad214dc12083b70172026a0b6c54f02da0d3429b41dd80ca0f14720416d8a9e174c29b414f829e05b43bc84d30aba0bb42db416d8a56053c1b3816d1f0207744ad824f067e40ba127c16d0a56053c0ee83670c6a0b641ac90550e0e1c143628d31049e322c655871903ee3bac667424f9156441c43f88650d3e2f220eec54f0a6e0f5c17687d882db07740a7c52b0e36)) (q (ReplayFast.packedGroup 6 0x35d40d28a1b120e0a844ff41a5920e022c4ac90e11e6e05544ff8725174905ee2a086f282e34034459408b932e022c4ff817b120e150439285a91aaa05ec4838997052205c20bdc17b05aa2f2a0bdc9970522022c39289ff10963884332866d0cf218bc375828b02aa057c50d82ab141e43845108487034a43440bd80b285170a2c291408b932e1fa4045908306c614ac03d81c7084a286c353815f05750d8e3f4835906ce0d8c50783a7082a286a045c201120e22cc4cb81cb0a5a16d4045820519ba05540af8a1b0762194a045c8b3120e428433286d303961fa429e808b073a286c261815f09821294507843d0a6514b64598997120e428433286d3039608043f485270a5a081429e808b073a286c0af84c1094a283c21e853b89b214ce04f80bc8a5b22cc4cb81cb19ba057c50d85dd00cd149e26484c3144211a450d452382f2024c6b6890682e34044459403f807e05c2290c1fb00c1146644d81cb11dd142e2b082408a1328044be8dcb135912be257910a8a03007489a44f78bf217c226fd04d1099123679d81c720bd11e62c982ad0cea1bd212cc28f03be0964806425584aa049a237c1a51e2d100e17f854a850f1894553839507122a920b4ca3b147e07dc51e41579c3e25e2064c0ad019209740b481d30a52071c6a9808f068a055c2858e871ada0a342c28403050e104614f866f0e220d562cf831906a9100e2c2840f050f19f48a2816082af03240ab8287011e02b40e983450b06161412e85291aa6100c208856f0bb639fa208c4dd1ada354c2a285350822416401084df09de11648a284d502c20b842468bc28823008411e914505a205841708121089d103e4d189dd13d63d2c4bb44038b0a11ba0abc08f015a03240e9834502d2354c2078d6d02ad0d562c689e882af02e476785851e8e05841708d948193023c51c83b7019602e4064871f1f0628e41db80b9015a023c064871f0196084c14c8fc7217902b604780ad02ae035e6db83b7019602e406b415784aa0854056852904ba354c09381571bee100c143c561045214e20abc127042a02b4294825d02d2354c143841102ae33846728ce3071617ec5508b3e82af008405c8355050e055c2aa8aa1047a365429a86470312358423f4411850e049c10a85291d0e100e1c585e302ad0e2e6708ca119c62b3c664803b048e0e1c0fd900e84ab35b416c40d78192100a056c25d1aa6009c2958fe11a7202e42088ee91df202b42e382d9216213dc6748ca119c62b3c59f873301ae0e2c12a40ad8a5609747f080b91dd2008c0138169099a42f469c834d225a0d643768d53073a140422e845f08f237fc29185090a32148462f80ad01b1148607b89e28a3303dc4f545019fc202e477c8d3908822ba4280450981ee2742280c649210e090a0b4c169005e05aa0b4c169076d13fe469854112f910960e981d10065036621288c480eb036403a44f799122b546548cf51a0207e484544f381f239841e144ef8aba16da266d0970e5d132e50d894f03be22a2116c22d079b0ec43bc853d212e00b4224837885d30d9c1e6422d882e3cdc05d41738522057c2608173073a08b417444c182be387c6758f02896700842b68240895711b423981bc894f1c1c38286d51a62081a249c3f1077634d2242c03b00e2457c06c8c4687a70f4c2db423f841a08fa04ecfd5076d01fe744809d00fd119605b8ebe861f0c3c232447b87122b2222dcb4314820e1c5a0444f9346113c419445580b2017c569443582c204441a28434888f2fec09c838717f90ffe65283ff195911165e08bbb07062ef21b4cddd14ba0da2138c271044d090e1218b70884f1c8c89c83850b9105b62cd834502da00ca209c1d10a551036660830e877f166c1df417b878e05ea1bcc4d307620de2201cf830e3d0fa60cb8d7d1b0906e679d8026826b06e409a43dd899222ba1e7c5a50b5223521e4c4c9099623ca1dfc29b21e50ebe0b08444875b03340df83a99c6214da05dc0210176019a1cdc4cd0d9106762ea854f1f66193c2e6819d085d0dee1d78032864b1124192433b9baa0cea19fc5031c2a459a0cbc15f0b8905762ea854f0042097428087d904fe0c5205dc3b109a602ec22483a90ca63cb40cb833f07d2025c1bd81bf02b90cfe2b1815d085d0cce2a7824f04610cc63488e78840f1a541038f70864b1de4796854520f50c762ea8fb283b700840ed42618a820982015c40d0b0a00ac1d69144861b00841764309840a35ea171cee31aa6111a16dc28f0b4a3622130cd4f0ae20c9212fc4430d6d093e2ee8402847702c425940e181c21c4a11cc5ad1f39082e1428492840717642ac41ff8912115a0ecc1d91f9907a66d281cb0549073e8238376838b123c1f541a9899e2e7a0b6c13103d1026e2208202804f009c04d814b9f82046c29540a78ad2450a011c53d004614e204dc1cf0136008405380270a56050438d874b0b6e06a4149814b062205b20d4c1c509b611248a2414b804214ac2e082930296016c10582e10352123402b82050b1635ec4b889730b42203a0e7c1cf0136008485e809b014e14ac0e283590b820b8409a83dd0976168c38386c508b604547f89025172e29640fc8876839f009c841852b2322026c01085c1029704bc0a5409b814e073c04d81c58a5643e4170848b0ead026e0e7852b014e026c39484268137) (ReplayFast.packedGroup 6 0x2d4058850f015604dc09d8b9717e211c47478ca5068a017c1a181ce815702043cf86188153060c0008b31010208cc0808ca9019e016401b8cab00720df42fb86170c160bd40b78f8d183a12b45f840018466040465480cf01ca039c5578c99188a0c8c0c18cab0072000405540398a1e04fc707837c80270404654801300720fcc652846b1ef900e6655819f155e311409f81011952143c76580a9194631140cf8aaf0026040465480b100722e5c63b80df195e05c465283e517e211cc23684f282e302a410440df8006001c0008cab033e2abc0c28b31188a04fc0808ca90a1e039c64c80130466092c0da87df0d7a2fc4700847106ee3292055c05901be05c2054ccab033e2abc0c28b31188a04fc0808ca90a1e039c64c8013046602a424285fd0c0218dc36081b5195e0a5c05581af06420c8c65085cb157a415a0ecc3f1194d0616622819f155e00dc655801304660404654850f06fa1804360816f183a0764651821707720ef40c242178466040465480cf016a108c5cb83f104e907660cf8aaf195600dc119837d0c021b040808ca90a1e004c05a8493051506960ec8b96833f32ac0098233020232a406780b501ca2cc4622850f033e328c1e3816f172e30740ec8029194e126c1f883310745067e10b80e5166231146558013020232a40cf8ca305420ee41de8ca7069a12bc0d242a1820232a46228cab002615ec35d81058d5603945988c45172e02d4082816f093600a460e419f988a0394598810119520f1c7f6857a830b44bc6534105816a196c14540af8a5241ca054c0e5155e329411980cf007601c42fb81011952376c3284013820232a465680130a0e32aa009ccad015232940098b31188a020402f8101195208cc07080af020232a41fa8233020a2abc0758c99048a325c14b86bd1c0214d454f8ca6820b06140808ca907ea08cc06780b9020a1af436f842307720ef41e38ca71946139c7f04105806e08cc70682d2815f32bc622805f0466040465480af17ba1af435c819f0dba151c082419f8466380432b40af988a02040808ca904660382009c0a9194a32b40098ca701ca2abc0808ca9195a067c0578ca2833f124c35d86ab0ca902be65380e701ca040465480af0a522abc83982c518ed02be1a4810119520fd411990188027040465483f50466033c2148c4500be040465483f504661af435c8e01033e2dbc00940a9995a02bc1508ca701522cc40cfc0e7033d02a665680af0542329c0548aaf01d6067e64c824b048a067c65740a98542329c054810119520fd411980cf057617dc30086dd0d82398a15dcc45006e08cc16942a1820232a41fa823305421af435d8e0d0d560aec64c80e701d62cc46228aaf006e0b4e1be8caa8577040465482490496328465782090746126c24e819518390a8611981011952033c21183bd1662039c8c48c98815f04046548cad07ea02bc59880e5052e2abc6228101195208cc06782a1054704fc65542a180b21af435c8e0d0026000403842978466040465480cf085102be0578c4484133a5465140af995a0614040810119520fd411980cf052e182c05786b90936108c1dc83bd04110a5e11981010a3e1efa145cb9704eb07646534233820232a4655838f19460e2410bcca5017234fa104cd45194d07a674a8ca483b305bc60e80fb0c11067e29a8c96820304042af8cae820332ac07680e9166231140cf8ca3155e00dc1c9837d020206960b78c1c820317dc0778c99049603b4557805901d22cc40408c45019e069406f860b194206045f881011f11069620083fd194a354c653419f81de326412580ed155e01640748b31006e020462280cf1a8232942008cab071a0df42fb85ff1bb6037c3058663194206140bf8181195a30745f881a518ee08740cf907304e9069608080ed0162069461b859b058612ac1cf41a5820202c4239846d06ee0d0c1e1417788563a3c5cb41718d722ab20adc311019901ce25d815b00e61f6435040739f0227b425d815b00e61de42a28f210c9a1c520adc15b0a9205dc383817082ef07a428e41719c8a01ca0adc021079103fe71086650da619e478182331e11022e0d5868f0c620cac3938d32807f265c01f89c50116256417880fe8117022c177803f138a03fe07f8a210356407a045c08b042e289a0aac44306f1022e01f89c505e638845b18665035619e40458a2081ff03fc177803f138a265c1798ecd144d03fe4cb8e210cca19e4045c73b02aa057c8708a1a807f265c045895902b6289c17f859301fe22cc14b82eb042a00fc50d84691442361c3328d310ce219e437a85bf055a44f427181d8807f022c4ac80ff02b6289c0c8803f144217ac507415b8bba03fc175808b12b2056c50791431436057c16983d482b700fc1368a1a807f022c4ac80ff1b0e19b431786650cf21b4c1758527052e08543f2815f02ee10fc20a828b1e06128439d8179030a0fec17e803e81ff03fc0ad80f113fd056e0ad85a9132d056e483854102b628842648d55120e022c0b8895881ff022c4ac8a0f02b628842648907034a27fc0268541012600240cc80fd01fe379416d8a26834b056c51084c9011625643f4833313ce289c2c983cd143606942708d250e5608220d2c28f1aea1b1c1518dab21dd056e0d28a1b0bbe0a8426b80f1141e265c21f90e302b50a8604589591b0e)))) (q (q (ReplayFast.packedGroup 6 0x35b407b844e8123021c02d851e810f133c27680c7052501fe0e3802680d301a42af91170ac2000463f805790da224445180570a7d01de00881ab11ad01d61b083ae80e327240d58a2480bf08b44a7403b887e129a01cc1df000100de8828ad88053079403f4013851e0ab428a86728023282c0088faf1289004650580131366260c00885450052153c506402985e61c52008ca0b002626cc4c18029141a166429c8205006e14dc1ce8539040a004447987cf00e61de45348cd314060d140af85871e1210f46bf4037804e071c70f86651fbe19e40a7402993060c2429c40139306282c17d8e29141900464c18a0b141216342cf87071b4a4284450400d94fe30540fd8c16800f0d343e58d44800300045cb4003810e0fc41dd8d468003000c00680070eea00045f880f90006328c6558113155e0e4c009400780022fc40018ca31956003428280390bfa1b443ba8113155e0e4c24c800300022fc40068007194a1dd423880f915de14bc01340018006328c655800100220e4c0584013807202a2008ccab023a000c651800d0a0a00e40008c45049a2abc0a880110bfa1b4424b84530229004601d837c800f003400380030ee9001e0038b31002202dc5f84011823a00040038b311b7a0dc40018ca3001a00e423f84ed09ea0084014851b183a004c6544007800e003400180910865001e6558039000209ec5988007194e00445f8811300bd00460038ca707f2000413d8b310006328c1e08cab070a00e475a80a30d3a126c6ac8e8d1c363072003c00104f62cc41b8801117e2001c1ff8c4502de39d460e40119956000c65183850072044c55786450bee376c5b08cad0336069462240079956000c6518385001a141401c8eb50d3a35643688e8d0932307401380fb15dd000e0038ca9000632946558db5155e0e340038ca91b6a2abc3078b3100a600e432285f70bfa185c368801108a6046407c80fb00ea2fc2008ccab001a141401c8496800f000c6528cab007200041f98389006e1af435c8e0d000e329c0388b310c8a2abc03b8bf1188a0604008407187b209ea01bc003194a32ac3428c44800f32ac1c48dd68007014c655800d0a0a00e400080e100062abc6ee91910286114c5f88d411952147c05584970d9a16042768617005201d2001c0031a8232a2001c007166200dc0708cab001a141401c800307720ef46538d451d960fd42768cac800700e465583950c8a180436080d1001a141421183f507e232b46538bcd0005001e6558039000209ec30783d9077232a465383f101ca2abc06e839501be1af435d8e0d0d56001c03840e580a600046a440e18072000407980f901f62fc460e818701c22cc470586210d82037c7748aae81bf183c654800104f632ac006850501ba0e5406f40e181f6000e0018c1c81bf0ee41ec81d9084502de07c918e8023376c30b83770022382a003c0070749004e0858650801b00346558a33016e004c2b98001059a36f463b82231661004e0098cab001a2f2c80e852b195600340e382a50cca19c457781ad01fa0efc6f28d111dce40ba05bc48b00e63624658828d1b5e3442058c24d155d004e009800d232102be2b580ae815319148c78b3080271c6c652800d007203e407d8d6917e230741dc8e8d0c421b046558c450af632a41ef801280b33ba40a8400d807201646548cab001a02ac05880a902a220ba054c059195202a465540b180020932055c001071e0e546518aaf00a63522006ccab00b232a4000800d071e0e546518aaf08ba117c0a18368801b32ac02c8ca9001a3294229803908e232b428384970d523b94622400d9956016465480ab088232ac02c8ca907120dc45f8847f08fa13742cd8597188a143c00689e512620c0c1478478815702a4655805919520e242298039105e125c0a186d118022aba054c50f1889016600080f100b2328c0548ca7068e3a9c8468cad194a114c01c8cab070a0b5c62240a981e20004816405981e200047538ca51956014c01c903f08ca0e846538bb3166201646a48aae80eb3a3460e405f955e01661c6834907f240643224039988a04dc00082a3155e38645cb401382de2cc2000c0b1016a004c2c1818516620394000813702ee2e5c02584348003061459880e5155e039c64c8001195a31140808ca90466016464b8039045e41cc03a81930c01016602c8085048a038201cc013016e070c109400382de3112000c013020232a40018ca3000200e4557915f0bee18046ed86170d821944652847119562fc47468c1d020e31142878493179a329a01cc0e5166231145cb816f15323072000c001188a00e46528471195604ec5f840398006328c0728b31020232a41e38651020a1a62000c1370006328c009810119522abc01c8ca507e610ac0818ec719560b0c1ae8ca100022cc201cc4710279000e0808ca900060fdc1f981e9195d000e655805f00722abc001813f188900e600985830b0a3e7c00985830b0a0b0c081847108ee050c5cb400380be004c119810119522abc622850f00062fc4161810308e230dc652805318021b4424b84530231000e0808ca9188a000c31086c11559000e6228181002608cc0808ca9019e1a1c0918e8d054e000c60e8bf3064200e202fcc45194202a455780eb00920cdc65580a9155e03ac64c83230492060c0008b310102004c11981011952) (q (ReplayFast.packedGroup 6 0x9047a091470032166c2208049019a3ea423e8133056e0c6c07b400f9f8e034400c829b0532166c01084d109f2118c06185251f22003c194824081a33f0408d8fc705320c3a067c717072a048a066c9dd010e25dc23789e28193220c0d588ae812304c414d802d0b3602448c5406f83461b5a01bc59b226500be06480050c2a09b47f09102800b03247e080050a5609b43f1831d0452031a002cfc1019205043f180cd01d203bc07680cf0baa16641538fa704ba420c13680d10a9e077486182b31d5e0aa40008215005e03cc3658cf30bda092c13b86611c1a190c0f181e7000a00dc223806e805f0a9c0a7802f158630946278ccd17ea33440bf853102720492017c45503f6091c542816715a62b64041802e829f115422d8cf30bda020412581fb02ce00bc56941419aa61cf42ea8fc10c2a0e04018801f00f214ac0ea825706520c72064c2fb061a032209fc5af1b1219bc14882a510f6072c46940db8b1a167c383870d1b4a1bc406d829e827b165412c413b807215345c48338826b38840514129857219dc0fe81fb171500360068a8303ee2a02093c73715a9048e38b8a9b0726319a08cc28f208a0bdc80181f708f1038e70f80a281ab2d345aa83931491022659d80e301aa292203ac089231e01d413d400b810e048c38786eb0e0e0464408800b1036169440c80030146123c0e284eb093e13843fe880d102a0aac88888128247002c40d83191031046607888130016206c40c83190006028c01d83251029033630a825702b5002e40c80cd0015044e3848d751ce20a7a066c7090b3e163440b400b9032002c7d7880080172064066881505ce028c0898811004e131c00582610ff9002e2cb8449037a0c2c173873f0042074c17085d502da450c0d3800a8227033420b8814819b1a2c2cb873f0622044c08080cd1019044e40c88170b1a167c3838da50006028c25e85d50b4e126c4088027038e05ec3fe80210b6e136c084c29f051a3f1a043c1131066000c08481b900e6122c04341099066071c0f2810902320b844198107103a153c3f18fdf0a6e3e9c41882ef1aa6000401b858d03f617ba08cc11310660bec41a8e29101d044e083880505ba18d401c88308217063c1f44109906a417c40741078006041c24880f2820f1fec08387fb0ea61fc2083c58d0ff10416087825f068a1142080c7d5066503fe135827e81fb05246a540fb8992087410f900481e72244001888f111a1634262859f11121c1c6d280f310e5022e0e3808a81e702ac70f40eb898a25c2072c937000624c449a8319098a1c1c382892d1b4a1b5469881b9038e14a414f8f0b0afa081c49740e1a0ba2552014c02912aa22bc01f8595051e077c6b682ef055a19cc33d80e10a5219041028ead014503860148d6d007e25542ca88af03be0a3c17782ad0ce6369477081c70a55037e294818d0b8d00a606f858d005217741428b3501e632cc07580e5004e10ec75381d10a5238c4070840d06ae026a075c43704aa009c0e3916501d503ce06f825505de03ac2a287150b1a2dac81581df0a9e22c2075c2ef1262035c15581b9014625340e3915681cf1cb430d86231aa61482072c5dd05d63aec070c0d71f5a24c206fc9e112a6035c06ec5cf0371035e03981ff002100a614282eb05ba049c2a680d7005203744a989e1108e163c06f40dd81ba101c3fb40dd8b1a0374434888d01bf125408440dd83be24c424a90b881af049c2a6800081a317542a781e0819b193c793819c8197157c1f640c98baa153c3f187d90a6e0f4c1eb831d1f0a14aa063c0d72131031600f836d198212fc2958f830ab6032c1db40b78fc608140a7825c8163165c88d40ad853a40f2050c0a11c3d028e4c980a300e60312055c1c70371028e4c980a301e2009c0e38fc7051a0a7c33787111c8a2642054c4410a521182051c993122a163c4c98fad1229024617082ce810f115c415407d86b60c12034cd410a5500be200853116e9000e1648002805725dc8ab89dc8047057c07f4017803600bc77e8ede8007176c00b852b026a008c2cd82e3000614e429b8f851aa644240c4914d0902161c19780c88007008c171908302d6005c3ba81990a5604d47e0856100d21a043858d4506a643a4010853d1c9601f46ca855f0a8a0b8c0e387750562141417082b705663cac015815309ba033c3b78003081e44e4121838f0e45000e82c913916ca090c391805d04a60e3c4ef89d912f2000c260407d8bb60cf41598bca80d3005c2b085530aa20ac42ed802305c6420c2cd852b026a3f04034914d076e12042c38a39019a0324010909b05660d02034c52b1f82426483184248047005c2958135038e1dd41588fc100460c3416c8317052602b429e8537213208147c28e4b0a8a157c10a81d304a21424043906300d2109403e8129046a1afc37f871513a5021e2af8681053a3dfc28f4069862e1be41c54023802e14ac09a8023086210e42af85390a6e0b1c03480ad213a0cba034c4cf052643846ae8d671dfa3142011c5db0352176c8728581002e14ac2ed813505623f0418f80ad0a6e42642a8823b037d005e2ed808700b644842ed8529010e016c8728023004e1c6c1ac82b11f8242f40a084cd0042170404884f509e244b419485370482013c76f834f002e0c7c12a90b105b201a45674017a1d2451400b8eaf056e) (ReplayFast.packedGroup 6 0x13c29580491dd60b440d8404f9f4e445c0f98b890aae4312024c003004e14ac027800101c2018c1ac805d0baa01e4024856b03610126024805680c7000401f81df015e24d449f841f024d017601380031f96038401480f310da220c84380c9116a12d417b84e100c6132c24180210362029c451404f8a56009c0148003009e3be43079171017241cc69f80f301921d12029cd2700fd00a6029802900ce0bac0018f21001e136a029c28500a62a1c02e8f61012e14d42e3852907cd01760148b3500ba01d46b6405d850a014c2a88a8680a70a142ee855f00ba0ea40298bca80bb157c2ee82eb07a614da029c55f0052019c6b682bd0566027429b402980520952015c087115100a62ee82eb0b6e00a465980f7000614dc6dd861e80530bac790802901ee040406f402997960b742ee80ff0a6a157c03382eb166a000c209802902920b442e383e703a616dc18784da805300ac14280f701fe14d4132855f1f4e000c0148067064208546b681950a5608bc18f817d0c36014c311805d2292091c13c80ad0cbe107430280d5050605bc77b8c34805735b417780f701ca019c1758f211b76037c29581c722ca00aa07fc0f7050a0bac320823d01fe3b3c080cdbb1ad903fe1758285047a17742db83db0a7903be338840280cf177417585b71ada03fc03380f7166a03bc3208bcb0416074c0e880b503da14f418f83b5021903be5e58d6d01de0acc74140ef81de112407b8d6d1c3a177417585b701fe1a6c29a84b881df1774175800300ce32cc81f8bcb1966177417585b71ada03fc07b8b35215a14dc18f80ef0952074c08640f784da2cd411880490006357c17284da81df171c307852a81db177417580270b8e16dc1f1852a8133150404c40bb8176247c43f89b505b218d401c40bb805e26dc05d88d7136a258c43f8e4508161c1a05dc9b7137202ec0e3905f12c502ee0018011137203b427089b1136e02ec01340ed936e26e44da8e4520b21d2438385451b4a058c4b186d91c3e071c29585372106009c1b5835e81d337dc774852a81cf0d9429540dba20628e42a787e30baa165c12e802f221a098c080872081a3079487c852a819f123c008407f800601fa066c44b06a2451203fc5a30b3e15c418c802f00fe003c07881b9038e0334247890513fa3ef4089817a819b00bc1aa407f8b460c64817403580fe00d2062c07f0fa102c603f860c802b01fc00a40ad80fe37aa055c15720be232a046c8f1098a07c203ec59f0e0e369470f807d1301021e262889e80fb1314152818b1c0d016e4ef8a1f00b601f488881b9140d01f650f805b0b461c1c6d281c71c3e263a02dca1f091e000c50c40558a6a0f9a01bc289066d002e001884900aa20e4043803700b6209c04680ab05d60a1411e800b040a01f466e40ab9072131c3ff85410aee002a046c087006e015441c800300b6209c026800b1c3e199433c83d500fb057c42182ab107e122c03e403780b6209c0e3852b020e43e40e587ff050a171c320804f1f4e41cc16e80370251015604681c700b6209c2ee852b010e041c38d874121f2072c87287ff05d60a142338054811b002c0468e1f0cca1b4c1e680031092210c25e80ad09be02ac41f815f09463cec1ce9098815b016c08088268157000c424819710990236001884900b6209c2ee82eb00ce0b0475d8843109a20fc0058e1f0cca1b4c0cb405b80160234421832102be02ac0e3852b010e000c02d806f05c243e438d8744815731e466e82b51099023e170808e811b0234136884c811b002c3fd82f3052222dc3ff832105c2000c046808f822a01bc5bd408d85e616e4190800f03b60c5c16f806f18a902162d2827081070f446a985e2810313240d084e50a2501fe046807f0e0e167c2c6879080ff01fc04186af038e3cea03fc67b175e020c6d2878901021d7403f8ee1001e1d9203fc07f0119020632c808d015602040428224810719ec047862b0105023e5d7878c8107020c047408d80060232047c0810cb9023604180810fc21e545d7867f0c5e13240bc40899b760cda03ac3070859018669f847e8093003c0ae80210bb23aec8a180c5001e02b403080211f82176475d91430092080c1db80330a6e43f42208b5d23a2040c058406180423f042ec820322a209f419e405380a61c5c1c7812280ab0a1c27b81f703f2099c23d81b280a7033c54a40498062083c021400f9f8e0a6414d800f0092014c047803306a2451c08840539f8e0a6414d800f0092110429e808d0066014c1a591450221014e0248fc705320a6c29e808d0066081429b8545001e014c146859b054e11043ba906306e2015409b812f2282041426e8b5d00ea071c114822f03de00142af82cb20820b54708817d019a186c31182470112034428481eb01ce373c03040d1a0b2381438385a301b6123c51140cd8822103a03ac0551f8e14f4046804905320a6c019859b001e04148a087750a6e00842a7845900ea142a02acfc70536003c024811080a7014c29e808d00660d840b04053811e0dea024c00f00a60144025804909b212cc1f64049801e014401380530096043c02480210482184402285c705c201bc2b585e50199012601080a70481003e007871b1e81003e068800f00aa3d02007c0d1001e013c7a040438a72010c29e400f888203440dd8fc7004e003c5be8021047e))) (q (q (ReplayFast.packedGroup 6 0x1a943838da500fa035c2eb829511ea1d8447c88cf06fe01d4040905f039a0c040e4801501620dcc210806b0731009e0018027004a00ac01781b91b6e01c2017c0550e221a3c38786eb077201f40398573222223d446b8761002223e403b858d1516364467f8c950a2e0be413980350a85009e01381c71b6e009402a87071b4a0a7c14680831d621a040438043005e3924023804e810f3a0c0154083838e009402a87071b4a0a7c1468fc7005501f6015807f0e0e369403e81c7054901f60dc8083010e15fc012807d098a2292043c07d098a21da041c08f00fb00ac03f87071b4a000c09a40758e2a345c2a2807480f712c400940758ef2004a031c35b00c9016e02d8ff92009016e2d682391a6618b43178d750d1a0a9407d832a809f0484032403b89a6004a015c00500c614ac01581c700ca000c02e804f0b3a1c1c6d280d70076131403a403b8056005c031807b00260194001805d009e167401d805b00c614ac6db86810056005c03d801300ca000c02e804f0b3a1c3c37587051a621c1c36a80110d2a11347a8854507060e4429c85371c92392c1ce8047148a05bc5ef405b80c614ac6db86810056005c03d8013038e0194001805d009e16743828d310e0e1b146d2805b149a151400885391c92011c03a844d0836048203ac025010d018e032800300560174012804f0b3a1c1c3628da506b201d40098a4d00fa020c0e58063010f3b844a5406380560194001805d009e16741ac80750e0e1b140098a4d002201f404181cb094e15f4031408399aa22fa03ec013149a33544324075879a005a02dc02500262934008869500b622ac0e588f880b7009452680110d2a13ea00bc0270a52009c00280171c92011c6db86810006019409084651f05005e01380051b6e1a040328539002e034439640178a72157c29e80650056009c0028db70d023bb400b82cd0242016c0a3847f179a109a02dc027005600146db8681059a14e42af844500c900ae0328005037236dc29486810056016c78a8e491e16010a02dc5291b6e030c0218e49008e0484017c55f057e14da015c1b90a521ba2009c003002600ac4dd89bd0026131405d802500b606e403281c7091e10244b2402b8056285c0c5859f0056199c051402b80562634015802500b613144c081b900ca071c24783ef1a5a1c1c4898da5021100ae358802500b5004e0178003002600ac03f802911f61c1c6d288a72142028a017c075005600bc01382af018d00be017807500260804038cfc100e100be03a802b00ae016c2c5807d010e072c0174075802600ac02b805b0b16003c03e81c701d901c6220853a805f1314478402b80521f6c009898d005e000c7ee8a1700b623f445481cb214215dc33586650432192c698820100ca1a0407a800b005609bc1408289214a075c095833f062610bc0df83aa8057000c2ee910900560bbc03a85c30a8a093a015c61d0bba0b54032803701d20eb40df90e5010614da009c02b129e00a406d805b131a164c17f84cb002500ae02b805b0056009c0e3802922ca000c1cd894d118201c449d402b80ae00a402d802b091a3ebc489402b80ca000c02e8095051e459404681cb0056229a04ad111128501c6038808f891e0192038c5411891019e00183dc80cb019c032807100fe1c1c3848da5011e000c07990a1012a0f140bd896e812b0854012806700fe1c1c6d280f32142025c77e8003013a055404a409d80ce01fc3838da501e640442be90a112f2028c2538972812f000c03381b9012b03ac051408f804a000c033807100fe1c1c6d2800511c2131446f81b9038e02aa038c067004a039406e807100ce000c00288e1098a237a038c067004a03942c783e101e5019e033800511c9019e4bb808f126a009400189e300ce01c44ee408f80ce2774001802f13c627ac07981cb2142057c03cc6652002029466e4071832227aa033c00313c6132400288e501e6072c4bb85770a820f344e84063853e45943378d110be9017624480ce80af00a406d404f8b1e16344a385d7126501264368003115e3ca445a802581b6001602480250a5200a4001804f0fc60974114820d063a40fc0028314809f013c7e080490052009429481d103a6071c0018057007e01744be897712d626640d580630dce1bbc6d2868f053e0c9c146822b2161018e0d5841f093e2f44241898d1e16261a02ece1f0cd6199433686a50ce21bac02e89a3135a220c4e4841f01ea100c413892700c60fac26e906703da3d1c007837101760d6c1cb4063801e407202ece1f1b4a1a2433686eb00ba2804038832713d642c424f800f205d01762c88db1014a372a02bc029009e00940e8804903a6071c02a870f0dd61c1c6d291651c3e0a7c146822b01ca243c2e8890a809f00a401281c70006028c07186650cde19e438880b7009e015603f86a2809f0a4401f89c1144a41dc2c880a51b61012602780490aa63eaa027c0250a52013c114822f00aa14dc02b8567036d015e1e9856e80ab157c02a404f8a7214f42b084ef07b608f2024c0250a5216d46b38237019614e2012c049004a00840d8852b0ac215a43568536809300942958f3b07c60f6404a84ef0a6d00960108049001e000c0148027011e04bc02b852b0b6e1c6c012804e80af01242d9855d0ad2090400787430a55013e0078e8309b5012601482d90006) (ReplayFast.packedGroup 6 0x32c29586710dd6033420182cd014a00247d4822109ba02840768510800f0014003800d0006003c02180a309c203a43418d85073a1b0c29b8d31017e00fa007c00d0006008c008801702be01e4152400d8006009403f806b00ae01c4003817303960232005c0530102020c03f804916c5001e06680128003001c0008b7d15ba3cf42d8800b01be16d4002800d06b2009416c801900fe00d400780828033169c00c807d014a036c37b40198b4e006c01f81df201a19ac332864b0ce24294061826f05de0cf2007c19100a5002e000800b1e7a037c2d385b50b62001456e800d19f214a41ac803f004a2df4003814d023a006c007801900fe00d427081190276020200cc13d039600dc596400f80fa04f4041400b801a0d64002800115ba2df4003800b21f20b7479e80df0b4e006c0368a58801b3d04000c00d000202a2006c001000e006400e8ed5000a003c16c801f00c2003402c401f81720162007c0011daa1c6c00c801d000a3cec001802500023b541ac80bb0036177467c810f026e00fc003847f003e052419a832d001a42342dd81f504ce06cc00780f701e601940698a75156e031456d400d8006009405a80b901ca003200fc02502a23bac0448d48803b0064003800b1f860b7408f40199e7600641b6852a803300fc003863f0032039c010821b01f200cc29583590006009405d801d0382382400d89d720e603742b58aa301d6322200ec0f902220064003821b01f214ac1b784750042009405d800306b2039c019803f028a04b417686350832084418f83370ac203ec00dc0c9005500660038019028a0b7200cc01906ce001c07c836d000a4554256801b18c60444096801d062e02c43e6401d8bba0cea00dc007043603e400c836506da00cc00081c100363a3c34981430b6e17742b49073004d006e2c1812d2265006676a8001800e117c2958b7909b200148aa802501be13542da85b108a61bf40188501000203f434090990036013a000c5a709760b6418b80b10002338459f80d501ae0f2c06c400f801e29140758b4e801f03dc0798a48800f001c2cd800f0882052c0de81d4800f0db4295800f003a001c2ee801f08823e2c06f84d9214e030401e8e30800f001c00e8019003e0db4308809b001600e40228051009601bc01d841b016e0b84064806d152500ee037836d05c2315c62d8a9300d203d462c4039800e0db400c801d003e026c308803a800f001c01c8b7d007701bc0ac40398072001c04840398222001e01c859b0882451c078800f1e82001c12d40398882166c0078fc1017a02bc12d4037806a024c052402d815a390a00bc0870396005a015c02f0dee00aa00dc405018100360668013015a009401f802d0c6a000c385800d08a6006c01b80850a56071c02f82a5012a199403a805501de029201bc1a7059a3b7a006c0cd002602b4012802d0176003404780870132029a006c03f004a1c2c066809f1daa00ec0068d4921f236ec79e8149006e0172006c0cd00263b54012802d0c6a02ec006803905b20cd4294874701e6099a01cc00101ba00e40fd8035044e0292006ced5005a18d400680dd21b5003676a863501c20b6419a8dff00c2010429481f502de003201dc0cd1daa00fc016870b0026013431a8f3d00c63aac023803a80c7037457c404785b20cb419a8dff0c2614a40798746807718d4520805d0a520cd40b4402d804a02ec06680030056019c009802f018e032402385410d6a005c1ac80df1da9004e071803b214e004c03d802d20e1011e015802f018e03242a080630d69006e00d81990c6a021429581c7008e02b402f8095014a077c52a80f5173902560318057011e021c2d2809880bf017c0ef8b9a810b0d6429480850396021c2b9850d051e00d2042c05f03be2e2a02fc0ad1a2231cc047405d8c6a00fc013802505b2037401c803500be029402e8085012903ee06e826881c31544070853680cb0dd403240f78712019207ac38700c903ce1c6806481db0e44032406d80da0192075c39500c903a6241806481cb126c2814013896e004a071c3b1002503861d9801281bf134400940cd8892004a061c5951b0502de26c90d8807b001401e40af819a0582056c0af015a13a42618012815f02dc0568f37018502b605780ad05d201ca024c1ab0101009e024802681bb072c01c803481b7107c03240d981b2136404780570322010a06cc075014a064402a405b8356016a00ac0150c05019e00a806680bf005402f4049802a0122005c0150015035e00a813e81ab0054070406f802a01ba068c01509fd033e00a80d8807f005401f40cb802a1462064c015210d031e00a84fc8187005437240bb802a05d205bc015022d02c600a90b0815f00547ee40ad802a3f2a055c01512d5029e00a89ee814b005449f409d802a23ba04bc01513f5025600a8926811f00544a4408d802a22d2043c01511ed020e00a89028103005446c407f802a242203ec01512a901de00a89c880eb00545004071802a2662035c0151449017600a895c80af00545094055802a25f2029c01511a5010e00a8986806b0054462402f802a226a015c01510b1009e00a8882802f228c00ac00500fa00540e58026802b005400b402780a600aa00ac02b040201c4013805700560f3c03f870900ca000c1dc80730de617a4371807300ba01fc38786eb0e1a)) (q (ReplayFast.packedGroup 3 0x9400380290176000c039800501ad001e003802500ee169400280ad0b5e19bc71080aa800f009405680070006002400580bb00b5002e012800a801302b40028e430145001e01280bb015a001400386f30b5e35d415280210115001e002802d0006028a002c005001215040128003010601fc04380530016042c71086651a620334003852b06b203a40594007800e0014001800d0a8a14e47c281651f05003601280050012150403f803f0b2216fc2de80cf09ba1c2c7d44009800e00140018097004a01d405380d10216001c0028003012e029c074809d009a009403a85ad01a20054710803f0e160d64332866d005e) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26561 : (runProg 6 (evenMask 217) (s26561,get4 s26561 0) p26561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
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
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h10 h14 h26 h28 h30 h64 h78 h80 h84 h90 h93 h107 h108 h114 h116 h117 h120
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u114 Z2693 114) 116) 120)
  have u124 := (R u120 (R u116 (R u114 Z2703 114) 116) 120)
  have u100 := (R u120 (R u116 (R u114 Z2704 114) 116) 120)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s26561 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4799 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5752 u124 124),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1996 7),Z7265,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3359⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5120 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1217 120),Z6766,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u107 Z2241 107),Z7515,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3596⟩,⟨⟨(R u65 Z424 65),(R Z5293 u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1568,(R Z6887 u10 10),Z1568,Z1568⟩,⟨(R u107 Z2446 107),(R Z7762 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3833⟩,⟨⟨(R u7 Z710 7),(R Z5543 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1814 u100 100) u115 115),(R (R Z7075 u10 10) u80 80),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,(R u121 Z2956 121),(R Z4370 u93 93)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4828,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1092,(R (R Z5845 u115 115) u124 124),Z1092,Z1092⟩,⟨Z2048,(R Z7333 u28 28),Z2048,Z2048⟩,Z3430⟩,⟨⟨(R u7 Z304 7),(R Z5150 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),Z6793,(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨Z2318,(R Z7588 u28 28),Z2318,Z2318⟩,Z3651⟩,⟨⟨Z514,Z5435,Z514,Z514⟩,⟨Z1606,(R Z6913 u108 108),Z1606,Z1606⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z7823 u108 108),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3878⟩,⟨⟨(R u14 Z762 14),(R Z5591 u100 100),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1876,(R Z7102 u10 10),Z1876,Z1876⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4867,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1128 u118 118),(R Z6721 u28 28),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z7407 u80 80) u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3500⟩,⟨⟨(R u71 Z327 71),Z5214,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1376,(R Z6825 u108 108),Z1376,Z1376⟩,⟨(R u62 Z2356 62),(R Z7629 u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3696⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z5463,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨(R Z1658 u80 80),(R Z6993 u28 28),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u62 Z2792 62),(R Z4002 u100 100)⟩,⟨⟨(R u65 Z851 65),(R Z5636 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1931,(R (R Z7132 u10 10) u28 28),Z1931,Z1931⟩,(R Z3234 u64 64),(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5090 u84 84) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z6744 u10 10) u108 108),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z7457 u80 80) u108 108),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,Z3547⟩,⟨⟨(R u7 Z343 7),(R Z5251 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u124 124),Z6856,(R (R (R Z1446 u84 84) u90 90) u124 124),(R (R (R Z1446 u84 84) u90 90) u124 124)⟩,⟨Z2404,(R Z7733 u28 28),Z2404,Z2404⟩,Z3754⟩,⟨⟨Z615,(R Z5510 u93 93),Z615,Z615⟩,⟨Z1743,(R Z7052 u10 10),Z1743,Z1743⟩,(R u120 (R u116 Z2911 116) 120),Z4213⟩,⟨⟨Z935,(R (R Z5688 u100 100) u115 115),Z935,Z935⟩,⟨Z1965,(R (R Z7167 u10 10) u108 108),Z1965,Z1965⟩,Z3318,(R Z4667 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4806,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1046 u53 53),(R Z5769 u115 115),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2012 71),(R Z7274 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3378⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5128 u84 84) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1228 120),(R Z6775 u108 108),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2256,(R Z7526 u28 28),Z2256,Z2256⟩,Z3615⟩,⟨⟨(R u65 Z431 65),(R Z5312 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1585,(R (R Z6891 u10 10) u28 28),Z1585,Z1585⟩,⟨Z2461,Z7777,Z2461,Z2461⟩,Z3860⟩,⟨⟨(R u7 Z719 7),(R Z5550 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1823,(R (R Z7081 u10 10) u80 80),Z1823,Z1823⟩,Z3018,(R Z4379 u93 93)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4837,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1103,Z5955,Z1103,Z1103⟩,⟨(R Z2055 u56 56),(R Z7353 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3451⟩,⟨⟨(R u7 Z314 7),(R (R Z5170 u84 84) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1355,(R Z6802 u108 108),Z1355,Z1355⟩,⟨Z2326,(R Z7592 u28 28),Z2326,Z2326⟩,Z3661⟩,⟨⟨(R u107 Z523 107),Z5442,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z6942 u80 80) u108 108),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u116 (R u114 Z2602 114) 116),Z3882⟩,⟨⟨(R u14 Z773 14),Z5600,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1899,(R Z7110 u10 10),Z1899,Z1899⟩,(R u62 (R u57 Z3131 57) 62),Z4444⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4887 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1137 7),Z6726,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z7419 u80 80) u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3506⟩,⟨⟨(R u71 Z331 71),(R Z5222 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1386,Z6834,Z1386,Z1386⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z7688 u28 28),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3713⟩,⟨⟨Z586,(R Z5471 u124 124),Z586,Z586⟩,⟨(R u1 Z1672 1),(R (R Z6997 u28 28) u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2848 u53 53) u56 56),(R Z4042 u124 124)⟩,⟨⟨(R u26 Z866 26),(R Z5652 u124 124),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1940,(R Z7145 u10 10),Z1940,Z1940⟩,Z3256,(R Z4512 u100 100)⟩⟩,⟨⟨⟨Z141,(R Z5095 u84 84),Z141,Z141⟩,⟨(R u71 Z1174 71),Z6750,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R Z7464 u80 80) u108 108),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,Z3566⟩,⟨⟨(R u71 Z364 71),Z5260,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1472 u30 30),Z6862,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2426 u43 43),(R Z7740 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3760⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z5516 u93 93) u115 115),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1756,(R (R Z7058 u10 10) u28 28),Z1756,Z1756⟩,(R u120 (R u116 Z2922 116) 120),Z4318⟩,⟨⟨Z943,(R (R Z5701 u100 100) u115 115),Z943,Z943⟩,⟨(R Z1974 u118 118),(R (R Z7192 u28 28) u80 80),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3325,(R (R Z4704 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4815 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1062 117),(R Z5782 u115 115),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2019 71),(R Z7298 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3386⟩,⟨⟨Z247,(R (R (R Z5136 u84 84) u100 100) u124 124),Z247,Z247⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z6782 u80 80),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2260,(R Z7548 u108 108),Z2260,Z2260⟩,Z3620⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5421 u93 93),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1597,(R Z6895 u10 10),Z1597,Z1597⟩,⟨(R Z2475 u64 64),(R Z7791 u108 108),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3864⟩,⟨⟨(R u7 Z725 7),(R (R Z5567 u93 93) u115 115),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1831,(R Z7090 u10 10),Z1831,Z1831⟩,(R u57 Z3029 57),(R (R Z4403 u93 93) u115 115)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4844 u100 100) u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1110,(R Z6063 u28 28),Z1110,Z1110⟩,⟨(R u120 Z2064 120),(R (R Z7358 u28 28) u108 108),(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3458⟩,⟨⟨(R u71 Z318 71),(R Z5177 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1365 u28 28),Z6809,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2342 u125 125),(R Z7601 u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3670⟩,⟨⟨(R u107 Z535 107),(R Z5447 u100 100),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1639,(R Z6961 u28 28),Z1639,Z1639⟩,Z2632,(R Z3903 u84 84)⟩,⟨⟨Z811,Z5609,Z811,Z811⟩,⟨(R u117 Z1905 117),(R Z7121 u10 10),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u126 Z3202 126),Z4467⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5059 u84 84) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1145 7),(R (R Z6733 u10 10) u80 80),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),(R Z7437 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3521⟩,⟨⟨(R u7 Z335 7),(R Z5228 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1392,(R Z6840 u28 28),Z1392,Z1392⟩,⟨(R u126 Z2380 126),(R Z7696 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3729⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z5487,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u65 Z1698 65),(R Z7018 u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u120 (R u117 Z2854 117) 120),(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R u114 Z897 114),(R (R Z5661 u100 100) u124 124),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1951,(R Z7151 u10 10),Z1951,Z1951⟩,(R Z3260 u125 125),(R Z4570 u115 115)⟩⟩,⟨⟨⟨Z163,(R (R Z5102 u84 84) u93 93),Z163,Z163⟩,⟨Z1193,Z6756,Z1193,Z1193⟩,⟨(R u107 Z2233 107),(R (R Z7479 u80 80) u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3572⟩,⟨⟨(R Z386 u80 80),Z5269,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1554,(R Z6870 u108 108),Z1554,Z1554⟩,⟨(R u107 Z2432 107),(R (R Z7744 u28 28) u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3789⟩,⟨⟨(R u14 Z656 14),(R (R Z5522 u93 93) u100 100),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1765,(R Z7063 u10 10),Z1765,Z1765⟩,(R u57 Z2938 57),Z4332⟩,⟨⟨(R (R Z967 u84 84) u115 115),Z5725,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R u7 Z1981 7),(R Z7217 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3337,(R (R Z4754 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4824 u93 93) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1079,Z5822,Z1079,Z1079⟩,⟨Z2024,(R Z7310 u28 28),Z2024,Z2024⟩,Z3424⟩,⟨⟨(R Z294 u78 78),(R Z5141 u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u121 Z1276 121),(R Z6787 u80 80),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2267 u43 43),(R Z7578 u28 28),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3644⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5430 u93 93),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1602 u93 93),(R Z6900 u10 10),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2482,(R Z7808 u108 108),Z2482,Z2482⟩,Z3874⟩,⟨⟨(R u71 Z748 71),(R (R Z5586 u93 93) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1843 u52 52),(R Z7098 u10 10),(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u121 Z3057 121),(R Z4417 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4857 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1124 u118 118),(R Z6716 u80 80),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u120 Z2076 120),Z7383,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3489⟩,⟨⟨(R u71 Z322 71),Z5209,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1372,(R Z6814 u108 108),Z1372,Z1372⟩,⟨(R Z2347 u125 125),Z7613,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3689⟩,⟨⟨Z551,Z5454,Z551,Z551⟩,⟨Z1654,(R Z6978 u108 108),Z1654,Z1654⟩,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R Z3978 u84 84)⟩,⟨⟨(R u65 Z840 65),Z5616,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,(R (R Z7128 u10 10) u28 28),Z1924,Z1924⟩,Z3211,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5071 u84 84) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z6738 u10 10) u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2161 u10 10) u58 58),(R (R Z7446 u28 28) u80 80),(R (R Z2161 u10 10) u58 58),(R (R Z2161 u10 10) u58 58)⟩,Z3528⟩,⟨⟨(R u7 Z339 7),(R Z5245 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z6847 u28 28),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R u126 Z2391 126),(R Z7708 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3739⟩,⟨⟨(R u14 Z603 14),(R (R Z5501 u115 115) u124 124),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1712,(R Z7040 u10 10),Z1712,Z1712⟩,(R u117 Z2865 117),(R (R Z4172 u84 84) u115 115)⟩,⟨⟨Z919,(R Z5671 u100 100),Z919,Z919⟩,⟨Z1957,(R Z7158 u10 10),Z1957,Z1957⟩,(R u126 Z3294 126),(R Z4630 u115 115)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z5108 u84 84) u93 93),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1206 u56 56),Z6761,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R u107 Z2237 107) u108 108),Z7494,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3589⟩,⟨⟨(R u65 Z415 65),Z5276,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1562,Z6882,Z1562,Z1562⟩,⟨(R u107 Z2438 107),(R Z7753 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3823⟩,⟨⟨(R (R u14 (R Z677 u10 10) 14) u30 30),(R (R Z5531 u93 93) u100 100),(R (R u14 (R Z677 u10 10) 14) u30 30),(R (R u14 (R Z677 u10 10) 14) u30 30)⟩,⟨Z1788,(R (R Z7071 u10 10) u80 80),Z1788,Z1788⟩,(R u57 Z2944 57),(R Z4350 u115 115)⟩,⟨⟨Z973,(R Z5733 u115 115),Z973,Z973⟩,⟨(R u7 Z1990 7),(R Z7244 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3352,(R (R Z4763 u84 84) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4800,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z996 u28 28) u52 52),Z5761,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1997 7),Z7266,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3372⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5125 u84 84) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1222,Z6768,Z1222,Z1222⟩,⟨Z2253,(R Z7518 u108 108),Z2253,Z2253⟩,Z3609⟩,⟨⟨(R u65 Z427 65),(R Z5296 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1571,(R Z6888 u10 10),Z1571,Z1571⟩,⟨Z2451,Z7769,Z2451,Z2451⟩,Z3854⟩,⟨⟨(R u7 Z713 7),(R Z5544 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1819,(R (R Z7076 u10 10) u80 80),Z1819,Z1819⟩,(R u121 Z2957 121),(R (R Z4374 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,(R Z5846 u115 115),Z1095,Z1095⟩,⟨Z2052,(R Z7339 u108 108),Z2052,Z2052⟩,Z3433⟩,⟨⟨(R u7 Z306 7),(R (R Z5155 u84 84) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R Z6796 u28 28),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58)⟩,⟨Z2319,(R Z7589 u28 28),Z2319,Z2319⟩,Z3653⟩,⟨⟨(R Z515 u43 43),Z5436,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1614,(R Z6922 u28 28),Z1614,Z1614⟩,⟨(R Z2504 u80 80),Z7824,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3879⟩,⟨⟨(R u14 Z770 14),(R (R Z5596 u100 100) u124 124),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1893,(R (R Z7103 u10 10) u108 108),Z1893,Z1893⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4424 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4881 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1129,Z6723,Z1129,Z1129⟩,⟨(R u121 Z2115 121),(R Z7412 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3501⟩,⟨⟨(R u71 Z328 71),Z5215,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1379,(R Z6829 u28 28),Z1379,Z1379⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z7643 u28 28),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3707⟩,⟨⟨Z574,Z5465,Z574,Z574⟩,⟨Z1659,(R Z6994 u28 28),Z1659,Z1659⟩,(R (R (R Z2795 u50 50) u53 53) u56 56),Z4010⟩,⟨⟨(R u65 Z854 65),Z5637,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1934,(R (R (R Z7133 u10 10) u28 28) u108 108),Z1934,Z1934⟩,(R Z3235 u64 64),(R (R Z4494 u100 100) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5091 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1169 71),(R Z6745 u10 10),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z7458 u80 80),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,Z3550⟩,⟨⟨(R u7 Z344 7),(R (R Z5253 u100 100) u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1461,Z6857,Z1461,Z1461⟩,⟨Z2409,(R Z7734 u28 28),Z2409,Z2409⟩,Z3756⟩,⟨⟨Z625,(R Z5511 u93 93),Z625,Z625⟩,⟨(R u114 Z1744 114),(R Z7054 u10 10),(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u120 Z2912 120),(R Z4234 u115 115)⟩,⟨⟨Z938,(R (R Z5691 u100 100) u124 124),Z938,Z938⟩,⟨Z1968,(R Z7173 u80 80),Z1968,Z1968⟩,Z3319,Z4670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4812,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1049 u53 53),(R Z5772 u124 124),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2013 71),Z7278,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3382⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5130 u84 84) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1229 u84 84),Z6776,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2257,(R (R Z7527 u28 28) u108 108),Z2257,Z2257⟩,Z3616⟩,⟨⟨Z436,(R Z5418 u93 93),Z436,Z436⟩,⟨Z1586,(R Z6892 u10 10),Z1586,Z1586⟩,⟨Z2463,(R Z7778 u108 108),Z2463,Z2463⟩,Z3861⟩,⟨⟨(R u7 Z720 7),(R Z5559 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1825,(R Z7082 u10 10),Z1825,Z1825⟩,(R u57 Z3019 57),(R Z4382 u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4839 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1104,Z6047,Z1104,Z1104⟩,⟨(R Z2056 u56 56),(R Z7355 u28 28),(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z3452⟩,⟨⟨(R u7 Z315 7),(R Z5171 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1358,Z6805,Z1358,Z1358⟩,⟨Z2332,(R (R Z7593 u28 28) u108 108),Z2332,Z2332⟩,Z3663⟩,⟨⟨Z525,(R Z5443 u100 100),Z525,Z525⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6946,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),Z3883⟩,⟨⟨(R u14 Z774 14),Z5601,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R u117 Z1900 117),(R (R Z7114 u10 10) u108 108),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u62 Z3181 62),(R Z4462 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4896 u115 115) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1139 7),(R Z6727 u108 108),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z7424 u28 28) u80 80),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3512⟩,⟨⟨(R u71 Z332 71),(R (R Z5223 u93 93) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1388,(R Z6835 u108 108),Z1388,Z1388⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z7689 u28 28),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3715⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z5472,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u65 Z1689 65),(R Z7005 u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2849 u53 53) u56 56),Z4046⟩,⟨⟨(R u26 Z875 26),(R Z5655 u100 100),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1943,(R Z7146 u10 10),Z1943,Z1943⟩,Z3257,(R Z4534 u115 115)⟩⟩,⟨⟨⟨Z160,(R (R Z5097 u84 84) u115 115),Z160,Z160⟩,⟨(R u71 Z1175 71),Z6751,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2226 107),(R (R Z7470 u80 80) u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3568⟩,⟨⟨(R u71 Z366 71),Z5261,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u126 Z1541 126),Z6864,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2427 u43 43),(R Z7741 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3762⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z5519 u93 93) u124 124),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u114 Z1757 114),(R Z7059 u10 10),(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R u120 (R u116 Z2923 116) 120),Z4320⟩,⟨⟨Z954,(R (R Z5707 u100 100) u124 124),Z954,Z954⟩,⟨(R Z1975 u118 118),(R Z7193 u80 80),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3326,(R Z4706 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4816 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1070 u93 93),(R Z5788 u124 124),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2021 71),(R (R Z7303 u80 80) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3388⟩,⟨⟨(R u14 Z267 14),(R (R Z5137 u84 84) u100 100),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z6783 u28 28) u80 80),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2261,(R Z7557 u108 108),Z2261,Z2261⟩,Z3633⟩,⟨⟨(R Z488 u78 78),(R Z5423 u93 93),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1598,(R Z6896 u10 10),Z1598,Z1598⟩,⟨(R Z2477 u64 64),Z7798,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3866⟩,⟨⟨(R u71 Z742 71),(R (R Z5570 u93 93) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1833,(R (R Z7091 u10 10) u108 108),Z1833,Z1833⟩,(R u57 Z3031 57),(R (R Z4414 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4847 u100 100) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1113,(R Z6411 u28 28),Z1113,Z1113⟩,⟨(R u120 Z2070 120),(R Z7366 u108 108),(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3469⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5185 u84 84) u115 115) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1368,Z6810,Z1368,Z1368⟩,⟨(R Z2344 u125 125),Z7605,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3672⟩,⟨⟨(R u107 Z538 107),(R (R Z5449 u100 100) u115 115),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1643,(R Z6967 u108 108),Z1643,Z1643⟩,(R Z2634 u52 52),Z3915⟩,⟨⟨(R u1 Z814 1),Z5610,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1911 117),(R Z7122 u10 10),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u126 Z3203 126),Z4468⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5061 u84 84) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1146 7),(R Z6734 u10 10),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,(R (R Z7440 u80 80) u108 108),Z2136,Z2136⟩,Z3522⟩,⟨⟨(R u7 Z336 7),(R (R Z5233 u93 93) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1393,(R Z6841 u28 28),Z1393,Z1393⟩,⟨(R u126 Z2382 126),Z7698,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3733⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z5489 u115 115),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u65 Z1700 65),Z7022,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u120 (R u117 Z2855 117) 120),(R Z4150 u84 84)⟩,⟨⟨(R u114 Z909 114),(R Z5662 u100 100),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1952,(R Z7153 u10 10),Z1952,Z1952⟩,(R Z3261 u125 125),(R Z4582 u124 124)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5103 u84 84) u93 93) u100 100),Z164,Z164⟩,⟨Z1199,Z6757,Z1199,Z1199⟩,⟨(R u107 Z2234 107),(R (R Z7485 u80 80) u108 108),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3574⟩,⟨⟨Z387,Z5270,Z387,Z387⟩,⟨Z1557,(R Z6874 u108 108),Z1557,Z1557⟩,⟨(R u107 Z2433 107),(R Z7747 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3810⟩,⟨⟨(R u14 Z667 14),(R (R Z5524 u93 93) u100 100),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1768,(R (R Z7064 u10 10) u108 108),Z1768,Z1768⟩,(R u57 Z2940 57),Z4340⟩,⟨⟨(R (R Z968 u84 84) u115 115),(R Z5727 u115 115),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨(R u7 Z1984 7),(R Z7223 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3339,(R Z4755 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4825 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1086,(R (R Z5830 u115 115) u124 124),Z1086,Z1086⟩,⟨Z2030,(R Z7316 u108 108),Z2030,Z2030⟩,Z3425⟩,⟨⟨(R Z295 u78 78),(R (R Z5146 u84 84) u124 124),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u121 Z1277 121),(R Z6788 u80 80),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,Z7581,Z2295,Z2295⟩,Z3645⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5431 u100 100),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1603 u93 93),Z6909,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2488,(R Z7812 u108 108),Z2488,Z2488⟩,Z3875⟩,⟨⟨(R u71 Z749 71),(R Z5587 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1844 u52 52),(R Z7099 u10 10),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u121 (R u107 Z3060 107) 121),(R Z4418 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4858,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1125 u118 118),Z6717,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2078 u100 100),(R Z7384 u108 108),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3491⟩,⟨⟨(R u71 Z324 71),(R Z5210 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1373,Z6815,Z1373,Z1373⟩,⟨Z2348,(R Z7614 u108 108),Z2348,Z2348⟩,Z3690⟩,⟨⟨Z553,Z5456,Z553,Z553⟩,⟨(R Z1655 u80 80),Z6987,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z3990⟩,⟨⟨(R u65 Z843 65),Z5625,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1925,(R (R Z7129 u10 10) u28 28),Z1925,Z1925⟩,Z3231,(R Z4482 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5072 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1161 71),(R Z6740 u10 10),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2162 u10 10) u58 58),(R (R Z7448 u28 28) u80 80),(R (R Z2162 u10 10) u58 58),(R (R Z2162 u10 10) u58 58)⟩,Z3531⟩,⟨⟨(R u7 Z340 7),Z5246,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1443 u90 90) u124 124),Z6851,(R (R Z1443 u90 90) u124 124),(R (R Z1443 u90 90) u124 124)⟩,⟨(R Z2396 u78 78),(R Z7714 u108 108),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3741⟩,⟨⟨(R u14 Z605 14),(R Z5502 u115 115),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1723,(R (R Z7043 u10 10) u28 28),Z1723,Z1723⟩,(R u117 Z2866 117),(R (R Z4182 u84 84) u124 124)⟩,⟨⟨Z922,(R Z5680 u100 100),Z922,Z922⟩,⟨Z1959,(R (R Z7159 u10 10) u108 108),Z1959,Z1959⟩,(R u126 (R u120 Z3304 120) 126),(R Z4644 u124 124)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z5113 u84 84) u93 93) u124 124),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1207 u56 56),Z6763,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z7497 u108 108),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3591⟩,⟨⟨(R u65 Z418 65),Z5285,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1563,(R Z6884 u10 10),Z1563,Z1563⟩,⟨(R u107 Z2439 107),(R Z7754 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3824⟩,⟨⟨(R (R u14 (R Z678 u10 10) 14) u30 30),(R Z5535 u93 93),(R (R u14 (R Z678 u10 10) 14) u30 30),(R (R u14 (R Z678 u10 10) 14) u30 30)⟩,⟨(R Z1789 u43 43),(R (R (R Z7072 u10 10) u28 28) u80 80),(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u57 Z2946 57),(R Z4362 u124 124)⟩,⟨⟨Z976,(R Z5736 u124 124),Z976,Z976⟩,⟨(R u7 Z1992 7),(R Z7249 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3353,(R (R Z4766 u84 84) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4801 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,(R Z5766 u124 124),Z1023,Z1023⟩,⟨(R u71 Z2007 71),Z7267,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3373⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5126 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1223 120),(R Z6769 u28 28),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2254,(R Z7522 u28 28),Z2254,Z2254⟩,Z3613⟩,⟨⟨(R u65 Z428 65),Z5297,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1578,(R Z6889 u10 10),Z1578,Z1578⟩,⟨Z2454,Z7771,Z2454,Z2454⟩,Z3858⟩,⟨⟨(R u7 Z714 7),(R (R Z5546 u93 93) u115 115),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1820,(R (R Z7077 u10 10) u80 80),Z1820,Z1820⟩,(R u121 Z2963 121),(R (R Z4376 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4831,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1101 u30 30),(R Z5852 u124 124),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2053 u56 56),(R Z7343 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3437⟩,⟨⟨(R u7 Z308 7),(R Z5156 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),Z6799,(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨Z2320,(R Z7590 u28 28),Z2320,Z2320⟩,Z3656⟩,⟨⟨(R Z518 u43 43),(R Z5438 u115 115),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6928 u108 108),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2505 u80 80) u108 108),(R Z7827 u108 108),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,Z3880⟩,⟨⟨(R u14 Z771 14),(R Z5597 u100 100),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R Z1894 u53 53),(R Z7106 u10 10),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u62 (R u57 Z3125 57) 62),Z4432⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4882,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1132 7),Z6724,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),(R (R Z7413 u28 28) u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3503⟩,⟨⟨(R u71 Z329 71),(R Z5220 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1384,Z6831,Z1384,Z1384⟩,⟨(R u62 Z2360 62),(R (R Z7648 u28 28) u108 108),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3708⟩,⟨⟨Z575,Z5466,Z575,Z575⟩,⟨(R u1 Z1663 1),(R Z6995 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2825,Z4022⟩,⟨⟨(R Z859 u113 113),(R (R Z5645 u115 115) u124 124),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1936,(R Z7138 u10 10),Z1936,Z1936⟩,Z3254,(R (R Z4506 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5092 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1171 71),Z6748,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z7461 u80 80),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3563⟩,⟨⟨(R u71 Z361 71),(R (R Z5256 u100 100) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1469 u30 30),Z6858,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2411,(R Z7736 u28 28),Z2411,Z2411⟩,Z3757⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5513 u93 93),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u114 Z1746 114),(R Z7055 u10 10),(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R u120 Z2914 120),(R Z4315 u93 93)⟩,⟨⟨Z940,(R Z5692 u100 100),Z940,Z940⟩,⟨(R Z1971 u118 118),Z7179,(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3322,(R (R Z4701 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4813 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1053 117),Z5773,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2016 71),(R Z7294 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3384⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5131 u84 84) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1235,(R Z6779 u80 80),Z1235,Z1235⟩,⟨Z2258,(R Z7530 u28 28),Z2258,Z2258⟩,Z3618⟩,⟨⟨Z470,(R (R Z5419 u93 93) u100 100),Z470,Z470⟩,⟨Z1588,(R Z6893 u10 10),Z1588,Z1588⟩,⟨Z2467,(R Z7787 u108 108),Z2467,Z2467⟩,Z3862⟩,⟨⟨(R u7 Z722 7),(R (R Z5564 u93 93) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1827,(R Z7084 u10 10),Z1827,Z1827⟩,(R u57 Z3020 57),(R Z4383 u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4841 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1107,Z6051,Z1107,Z1107⟩,⟨Z2058,(R Z7356 u28 28),Z2058,Z2058⟩,Z3454⟩,⟨⟨(R u7 Z316 7),(R (R Z5173 u84 84) u115 115),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1363 u28 28),Z6807,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2334,(R Z7594 u28 28),Z2334,Z2334⟩,Z3665⟩,⟨⟨(R u107 Z526 107),(R Z5444 u100 100),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1633,(R Z6949 u28 28),Z1633,Z1633⟩,Z2625,Z3885⟩,⟨⟨Z777,(R Z5606 u124 124),Z777,Z777⟩,⟨Z1902,(R (R Z7118 u10 10) u28 28),Z1902,Z1902⟩,(R u62 Z3191 62),(R Z4464 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4903 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1141 7),Z6730,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z7430 u80 80) u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3517⟩,⟨⟨(R u71 Z333 71),(R Z5224 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1390,Z6838,Z1390,Z1390⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z7690 u28 28),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3725⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z5481,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u65 Z1692 65),Z7011,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2850 u56 56),(R Z4130 u84 84)⟩,⟨⟨(R u26 Z878 26),(R Z5656 u100 100),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1949,(R Z7147 u10 10),Z1949,Z1949⟩,(R Z3258 u125 125),Z4560⟩⟩,⟨⟨⟨Z161,(R (R Z5100 u84 84) u124 124),Z161,Z161⟩,⟨Z1177,Z6753,Z1177,Z1177⟩,⟨(R u107 Z2228 107),(R Z7474 u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3569⟩,⟨⟨(R u71 Z367 71),(R Z5263 u115 115),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R Z6865 u108 108),(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨(R u107 Z2428 107),(R Z7742 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3763⟩,⟨⟨(R Z651 u93 93),(R Z5520 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u114 Z1758 114),(R Z7060 u10 10),(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R u120 Z2924 120),(R Z4322 u100 100)⟩,⟨⟨(R Z964 u84 84),Z5710,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1976 u118 118),(R (R Z7198 u80 80) u108 108),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3328,(R Z4730 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4818 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,(R Z5818 u115 115),Z1076,Z1076⟩,⟨(R u71 Z2022 71),Z7307,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3390⟩,⟨⟨Z270,(R Z5138 u84 84),Z270,Z270⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z6785 u80 80),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2262,(R Z7563 u108 108),Z2262,Z2262⟩,Z3635⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z5424 u93 93),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1600 u93 93),(R (R Z6897 u10 10) u108 108),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2478 u64 64),(R Z7799 u108 108),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3868⟩,⟨⟨(R u71 Z745 71),(R Z5571 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1836,(R Z7096 u10 10),Z1836,Z1836⟩,(R u57 Z3033 57),(R (R Z4415 u93 93) u124 124)⟩⟩,⟨⟨⟨Z35,(R Z4848 u100 100),Z35,Z35⟩,⟨Z1116,(R Z6435 u108 108),Z1116,Z1116⟩,⟨Z2071,Z7372,Z2071,Z2071⟩,Z3471⟩,⟨⟨(R u71 Z320 71),(R (R Z5192 u84 84) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1369,Z6811,Z1369,Z1369⟩,⟨(R Z2345 u125 125),Z7607,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3675⟩,⟨⟨Z540,(R (R Z5452 u100 100) u124 124),Z540,Z540⟩,⟨Z1650,(R Z6972 u28 28),Z1650,Z1650⟩,(R u117 Z2761 117),(R Z3955 u115 115)⟩,⟨⟨(R u1 Z817 1),(R Z5612 u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 Z1914 117),(R (R Z7124 u10 10) u108 108),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u126 Z3209 126),(R Z4469 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5063 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1148 7),(R Z6735 u10 10),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2157 u58 58),(R (R Z7444 u28 28) u80 80),(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3524⟩,⟨⟨(R u7 Z337 7),(R Z5234 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1426,(R Z6843 u28 28),Z1426,Z1426⟩,⟨(R u126 Z2386 126),Z7705,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3735⟩,⟨⟨Z599,(R Z5492 u124 124),Z599,Z599⟩,⟨(R u65 Z1703 65),(R Z7027 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u120 Z2859 120),(R Z4162 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5665 u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1954,(R (R Z7154 u10 10) u108 108),Z1954,Z1954⟩,(R u126 (R u120 Z3292 120) 126),Z4588⟩⟩,⟨⟨⟨Z166,(R (R Z5104 u84 84) u93 93),Z166,Z166⟩,⟨Z1203,Z6759,Z1203,Z1203⟩,⟨(R u107 Z2235 107),Z7490,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3575⟩,⟨⟨(R u1 Z398 1),(R Z5272 u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1558,(R Z6878 u108 108),Z1558,Z1558⟩,⟨(R u107 Z2434 107),(R Z7749 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3811⟩,⟨⟨(R (R u14 (R Z675 u10 10) 14) u30 30),(R (R Z5525 u93 93) u100 100),(R (R u14 (R Z675 u10 10) 14) u30 30),(R (R u14 (R Z675 u10 10) 14) u30 30)⟩,⟨Z1771,(R (R Z7068 u10 10) u80 80),Z1771,Z1771⟩,(R u57 Z2941 57),Z4342⟩,⟨⟨(R Z969 u115 115),(R Z5730 u124 124),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u7 Z1986 7),(R Z7238 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3341,(R (R Z4756 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4826 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1088,(R Z5831 u115 115),Z1088,Z1088⟩,⟨Z2035,(R Z7322 u28 28),Z2035,Z2035⟩,Z3427⟩,⟨⟨(R Z297 u78 78),(R Z5147 u84 84),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z6789 u80 80) u108 108),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2310,Z7583,Z2310,Z2310⟩,Z3647⟩,⟨⟨Z493,Z5432,Z493,Z493⟩,⟨Z1604,Z6911,Z1604,Z1604⟩,⟨(R Z2501 u108 108),(R Z7814 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3876⟩,⟨⟨(R u71 Z751 71),(R Z5588 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1871,(R Z7100 u10 10),Z1871,Z1871⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4420 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1126 u118 118),Z6718,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2083,(R Z7398 u80 80),Z2083,Z2083⟩,Z3495⟩,⟨⟨(R u71 Z325 71),Z5211,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1374,Z6817,Z1374,Z1374⟩,⟨(R u62 Z2351 62),(R Z7619 u108 108),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3691⟩,⟨⟨Z555,Z5457,Z555,Z555⟩,⟨(R Z1656 u80 80),(R Z6988 u108 108),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z3994 u93 93)⟩,⟨⟨(R u65 Z845 65),(R Z5630 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1928,(R (R Z7130 u10 10) u28 28),Z1928,Z1928⟩,(R Z3232 u64 64),(R Z4484 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5088 u84 84) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1163 71),(R Z6741 u10 10),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2171,(R (R (R Z7449 u28 28) u80 80) u108 108),Z2171,Z2171⟩,Z3545⟩,⟨⟨(R u7 Z341 7),(R Z5247 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R Z6852 u108 108),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨Z2401,Z7717,Z2401,Z2401⟩,Z3750⟩,⟨⟨(R u14 Z606 14),(R Z5508 u124 124),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1734,(R Z7047 u10 10),Z1734,Z1734⟩,(R u120 (R u116 Z2909 116) 120),(R Z4199 u93 93)⟩,⟨⟨Z924,(R (R Z5685 u100 100) u124 124),Z924,Z924⟩,⟨Z1961,(R Z7162 u10 10),Z1961,Z1961⟩,(R u126 (R u120 Z3305 120) 126),Z4648⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z5114 u84 84) u93 93),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1210,(R Z6764 u80 80),Z1210,Z1210⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z7502 u28 28),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3593⟩,⟨⟨(R u65 Z421 65),(R Z5290 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1564,(R Z6885 u10 10),Z1564,Z1564⟩,⟨(R u107 Z2440 107),(R (R Z7755 u28 28) u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3825⟩,⟨⟨Z705,(R (R Z5540 u93 93) u124 124),Z705,Z705⟩,⟨(R Z1790 u43 43),(R (R Z7073 u10 10) u80 80),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u57 Z2947 57),(R Z4364 u124 124)⟩,⟨⟨Z982,Z5737,Z982,Z982⟩,⟨(R u7 Z1993 7),(R Z7250 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3355,(R Z4770 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4802,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1044,Z5767,Z1044,Z1044⟩,⟨(R u71 Z2010 71),(R Z7268 u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3375⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5127 u84 84) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1224 120),Z6772,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2255,(R Z7524 u28 28),Z2255,Z2255⟩,Z3614⟩,⟨⟨(R u65 Z430 65),(R (R Z5305 u115 115) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1584,(R Z6890 u10 10),Z1584,Z1584⟩,⟨Z2459,(R Z7772 u108 108),Z2459,Z2459⟩,Z3859⟩,⟨⟨(R u7 Z716 7),(R (R Z5549 u93 93) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1822,(R (R (R Z7078 u10 10) u80 80) u108 108),Z1822,Z1822⟩,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R Z4377 u93 93)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4836 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1102 u30 30),(R (R Z5868 u115 115) u124 124),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2054 u56 56),(R Z7349 u108 108),(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3446⟩,⟨⟨(R u7 Z309 7),(R Z5165 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1341,Z6801,Z1341,Z1341⟩,⟨Z2325,(R Z7591 u28 28),Z2325,Z2325⟩,Z3658⟩,⟨⟨(R Z519 u43 43),(R Z5441 u124 124),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6940 u80 80),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z7829 u108 108),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,Z3881⟩,⟨⟨(R u14 Z772 14),Z5598,(R u14 Z772 14),(R u14 Z772 14)⟩,⟨(R Z1897 u53 53),(R (R Z7108 u10 10) u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u62 (R u57 Z3130 57) 62),Z4440⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4884 u115 115),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1135 7),Z6725,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),(R Z7418 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3505⟩,⟨⟨(R u71 Z330 71),Z5221,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1385,Z6832,Z1385,Z1385⟩,⟨(R u62 Z2362 62),(R Z7669 u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3710⟩,⟨⟨Z580,(R Z5468 u115 115),Z580,Z580⟩,⟨(R u1 Z1666 1),(R Z6996 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2843,(R Z4030 u115 115)⟩,⟨⟨Z864,(R Z5646 u115 115),Z864,Z864⟩,⟨Z1937,(R (R Z7141 u10 10) u108 108),Z1937,Z1937⟩,Z3255,(R Z4510 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5094 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1172 71),(R Z6749 u80 80),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2187 u122 122),(R Z7463 u80 80),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3564⟩,⟨⟨(R u71 Z363 71),(R Z5257 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1470 u30 30),(R Z6859 u108 108),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2423 u43 43),(R (R Z7737 u28 28) u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3759⟩,⟨⟨(R Z647 u78 78),(R Z5514 u93 93),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u114 Z1755 114),(R Z7057 u10 10),(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R u120 (R u116 Z2921 116) 120),(R Z4316 u93 93)⟩,⟨⟨Z942,(R (R (R Z5700 u100 100) u115 115) u124 124),Z942,Z942⟩,⟨(R Z1973 u118 118),(R Z7184 u108 108),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3323,(R (R Z4702 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4814 u93 93) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1056 117),(R (R Z5781 u115 115) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2018 71),(R (R Z7297 u28 28) u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3385⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5133 u84 84) u100 100) u115 115),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z6780 u80 80),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2259,Z7547,Z2259,Z2259⟩,Z3619⟩,⟨⟨Z481,(R Z5420 u93 93),Z481,Z481⟩,⟨Z1589,(R Z6894 u10 10),Z1589,Z1589⟩,⟨Z2472,Z7788,Z2472,Z2472⟩,Z3863⟩,⟨⟨(R u7 Z723 7),(R Z5565 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1829,(R (R Z7085 u10 10) u28 28),Z1829,Z1829⟩,(R u57 Z3022 57),(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4842 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,Z6059,Z1108,Z1108⟩,⟨(R u120 Z2059 120),(R Z7357 u28 28),(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3456⟩,⟨⟨(R u7 Z317 7),(R (R Z5176 u84 84) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1364 u28 28),(R Z6808 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2336,(R Z7596 u28 28),Z2336,Z2336⟩,Z3668⟩,⟨⟨(R u107 Z529 107),(R Z5446 u100 100),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1637,(R Z6955 u108 108),Z1637,Z1637⟩,Z2630,Z3886⟩,⟨⟨Z783,Z5607,Z783,Z783⟩,⟨(R u117 Z1903 117),(R Z7120 u10 10),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z4466⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5058 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1143 7),(R Z6732 u10 10),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),(R (R Z7434 u28 28) u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3519⟩,⟨⟨Z334,(R Z5225 u93 93),Z334,Z334⟩,⟨Z1391,(R Z6839 u28 28),Z1391,Z1391⟩,⟨(R u126 Z2377 126),(R (R Z7693 u28 28) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3727⟩,⟨⟨(R Z596 u108 108),(R Z5486 u124 124),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u65 Z1694 65),Z7017,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u120 (R u117 Z2853 117) 120),(R Z4131 u84 84)⟩,⟨⟨(R Z887 u50 50),(R (R Z5658 u100 100) u115 115),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1950,(R (R Z7148 u10 10) u108 108),Z1950,Z1950⟩,(R Z3259 u125 125),Z4564⟩⟩,⟨⟨⟨Z162,(R Z5101 u84 84),Z162,Z162⟩,⟨Z1182,(R Z6754 u28 28),Z1182,Z1182⟩,⟨(R u107 Z2232 107),(R (R Z7475 u80 80) u108 108),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3570⟩,⟨⟨(R u71 Z370 71),(R Z5266 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1553,Z6869,Z1553,Z1553⟩,⟨Z2430,(R Z7743 u28 28),Z2430,Z2430⟩,Z3764⟩,⟨⟨(R u14 Z654 14),(R (R Z5521 u93 93) u100 100),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R Z1760 u100 100),(R Z7061 u10 10),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u120 (R Z2928 u118 118) 120),(R Z4324 u100 100)⟩,⟨⟨(R (R Z966 u84 84) u115 115),(R Z5715 u124 124),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z1977,(R Z7211 u108 108),Z1977,Z1977⟩,Z3333,(R Z4732 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4821 u93 93) u115 115),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1077,(R Z5821 u124 124),Z1077,Z1077⟩,⟨(R u71 Z2023 71),Z7309,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3422⟩,⟨⟨Z289,(R Z5140 u84 84),Z289,Z289⟩,⟨(R u57 Z1248 57),(R Z6786 u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2264 u43 43),(R Z7568 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3642⟩,⟨⟨(R Z490 u90 90),(R (R Z5429 u93 93) u124 124),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1601 u93 93),(R Z6898 u10 10),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R Z2480 u64 64),Z7800,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3873⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5579 u93 93) u115 115) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1839 u52 52),(R (R Z7097 u10 10) u28 28),(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u121 (R u107 Z3056 107) 121),(R (R Z4416 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4852,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1119,(R Z6713 u10 10),Z1119,Z1119⟩,⟨(R u120 Z2072 120),(R Z7379 u108 108),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3472⟩,⟨⟨(R u71 Z321 71),(R Z5208 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1370,Z6813,Z1370,Z1370⟩,⟨(R Z2346 u125 125),(R Z7608 u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3677⟩,⟨⟨Z546,(R Z5453 u100 100),Z546,Z546⟩,⟨(R Z1653 u80 80),Z6977,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z3967 u124 124)⟩,⟨⟨(R u1 Z823 1),(R Z5615 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1919,(R Z7127 u10 10),Z1919,Z1919⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R Z4470 u100 100)⟩⟩,⟨⟨⟨Z88,(R Z5066 u84 84),Z88,Z88⟩,⟨(R u7 Z1149 7),(R Z6737 u10 10),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2159 u10 10) u58 58),(R (R Z7445 u28 28) u80 80),(R (R Z2159 u10 10) u58 58),(R (R Z2159 u10 10) u58 58)⟩,Z3525⟩,⟨⟨(R u7 Z338 7),Z5237,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z6844 u28 28) u108 108),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u126 Z2388 126),Z7707,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3737⟩,⟨⟨(R u14 Z602 14),Z5493,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R Z1706 u113 113),(R (R Z7038 u10 10) u80 80),(R Z1706 u113 113),(R Z1706 u113 113)⟩,(R u120 Z2860 120),(R (R Z4170 u84 84) u115 115)⟩,⟨⟨Z917,(R (R Z5670 u100 100) u124 124),Z917,Z917⟩,⟨Z1955,(R Z7155 u10 10),Z1955,Z1955⟩,(R u126 Z3293 126),Z4624⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5105 u84 84) u93 93),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1205 u56 56),(R Z6760 u108 108),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z7491 u28 28),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3579⟩,⟨⟨(R u1 Z402 1),(R Z5275 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1560,(R Z6880 u108 108),Z1560,Z1560⟩,⟨Z2435,(R (R Z7750 u28 28) u108 108),Z2435,Z2435⟩,Z3816⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R (R (R Z5530 u93 93) u100 100) u124 124),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R Z1787 u43 43),(R (R Z7069 u10 10) u80 80),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u57 Z2943 57),Z4344⟩,⟨⟨Z971,Z5731,Z971,Z971⟩,⟨(R u7 Z1987 7),Z7241,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3351,(R Z4761 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4827,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1089,(R Z5837 u124 124),Z1089,Z1089⟩,⟨Z2041,(R Z7328 u108 108),Z2041,Z2041⟩,Z3428⟩,⟨⟨(R Z298 u78 78),(R Z5149 u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z6792 u80 80),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2316,(R Z7584 u108 108),Z2316,Z2316⟩,Z3649⟩,⟨⟨Z499,Z5433,Z499,Z499⟩,⟨(R Z1605 u93 93),Z6912,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z7819 u108 108),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,Z3877⟩,⟨⟨(R u14 Z761 14),(R Z5590 u100 100),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1873,(R Z7101 u10 10),Z1873,Z1873⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4421 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4866 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1127 u118 118),Z6720,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2089 57),(R Z7400 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3498⟩,⟨⟨(R u71 Z326 71),Z5212,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1375,(R Z6819 u28 28),Z1375,Z1375⟩,⟨(R u62 Z2354 62),(R Z7623 u108 108),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3694⟩,⟨⟨Z564,(R Z5462 u124 124),Z564,Z564⟩,⟨(R Z1657 u80 80),(R Z6992 u28 28),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R (R u117 (R Z2771 u113 113) 117) u125 125),(R Z3996 u93 93)⟩,⟨⟨(R u65 Z849 65),Z5631,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1930,(R (R Z7131 u10 10) u28 28),Z1930,Z1930⟩,(R Z3233 u64 64),(R Z4485 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5089 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1165 71),(R Z6743 u10 10),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2180,(R Z7456 u80 80),Z2180,Z2180⟩,Z3546⟩,⟨⟨(R u7 Z342 7),(R Z5248 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1445 u84 84) u124 124),Z6853,(R (R Z1445 u84 84) u124 124),(R (R Z1445 u84 84) u124 124)⟩,⟨Z2403,(R Z7723 u108 108),Z2403,Z2403⟩,Z3753⟩,⟨⟨(R u14 Z609 14),(R (R Z5509 u93 93) u100 100),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R Z1735 u50 50),(R (R Z7049 u10 10) u108 108),(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R u120 (R u116 Z2910 116) 120),(R Z4206 u100 100)⟩,⟨⟨Z926,(R Z5686 u100 100),Z926,Z926⟩,⟨Z1963,(R (R Z7163 u10 10) u108 108),Z1963,Z1963⟩,(R u126 Z3306 126),(R Z4666 u124 124)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z5117 u84 84),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u120 Z1212 120),Z6765,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z7512 u28 28),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3595⟩,⟨⟨(R u65 Z422 65),Z5291,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1566,(R (R Z6886 u10 10) u80 80),Z1566,Z1566⟩,⟨(R u107 Z2444 107),(R (R Z7759 u28 28) u108 108),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3830⟩,⟨⟨(R u7 Z707 7),(R Z5541 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1791 u43 43),(R (R Z7074 u10 10) u80 80),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R u57 Z2948 57) u58 58),Z4368⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z5745 u115 115) u124 124),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1995 7),(R (R Z7253 u28 28) u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3357,(R Z4782 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26561 ok26561)
