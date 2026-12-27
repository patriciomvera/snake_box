import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s25940 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117019160754192486) (lf 90117) (lf 90117)) (node (lf 56628540153895) (lf 9150611991234194735176) (lf 56628540153895) (lf 56628540153895)) (lf 114912724033677) (lf 3383707)) (node (node (lf 1155211) (lf 136347495645208) (lf 1155211) (lf 1155211)) (node (lf 11879702695) (lf 792708308187611144) (lf 11879702695) (lf 11879702695)) (lf 14430134423) (lf 3309873)) (node (node (lf 14161207443) (lf 1026920777309929512) (lf 14161207443) (lf 14161207443)) (node (lf 2039993) (lf 6272586620770541846548) (lf 2039993) (lf 2039993)) (lf 1876195) (lf 3359091)) (node (node (lf 88521223397517) (lf 9150548925446248644652) (lf 88521223397517) (lf 88521223397517)) (node (lf 8412670170696942895236) (lf 7969759141945038684196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1949904) (lf 819749693805658123))) (node (node (node (lf 1204363) (lf 125351036780568) (lf 1204363) (lf 1204363)) (node (lf 26940786663433) (lf 9150548947436481200212) (lf 26940786663433) (lf 26940786663433)) (lf 16040714443) (lf 3260687)) (node (node (lf 385035) (lf 7822194192156302082076) (lf 385035) (lf 385035)) (node (lf 11879702701) (lf 972852293282758664) (lf 11879702701) (lf 11879702701)) (lf 8120901717) (lf 3342661)) (node (node (lf 30238650343447) (lf 954875276826345512) (lf 30238650343447) (lf 30238650343447)) (node (lf 11732412989545260630046) (lf 8191048005539336503318) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 125909316706469) (lf 3441021)) (node (node (lf 6375596059) (lf 918834385582129206) (lf 6375596059) (lf 6375596059)) (node (lf 1646665) (lf 855785095410728998) (lf 1646665) (lf 1646665)) (lf 1859795) (lf 954863185889493046))) (node (node (node (lf 4630814725) (lf 1026920777309929496) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 9150621013826612281444) (lf 1417261) (lf 1417261)) (lf 6107603027) (lf 3162395)) (node (node (lf 1187857) (lf 85767947239452) (lf 1187857) (lf 1187857)) (node (lf 12416491669) (lf 8781316788803793485836) (lf 12416491669) (lf 12416491669)) (lf 1558297154224275530) (lf 3490133)) (node (node (lf 18143619768341) (lf 136347495645224) (lf 18143619768341) (lf 18143619768341)) (node (lf 13624713411) (lf 6493974574551758274586) (lf 13624713411) (lf 13624713411)) (lf 1108016365720846502) (lf 9328607256)) (node (node (lf 2214830105) (lf 9150620988537844842550) (lf 2214830105) (lf 2214830105)) (node (lf 14564270217) (lf 101166479114282) (lf 14564270217) (lf 14564270217)) (lf 7986667575) (lf 125351036928011))) (node (node (node (lf 79790579942186610048679940) (lf 954875276826345496) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96768634470564) (lf 828747002958528520) (lf 96768634470564) (lf 96768634470564)) (lf 14295916693) (lf 3227943)) (node (node (lf 11879456905) (lf 1035913683048022044) (lf 11879456905) (lf 11879456905)) (node (lf 135802102669479) (lf 828753600296828940) (lf 135802102669479) (lf 135802102669479)) (lf 14967029966) (lf 3490145)) (node (node (lf 85232590831888008332066826) (lf 1026915279751823404) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926681079912863791333380) (lf 8191210137324945391642) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15235375275) (lf 85771235835932)) (node (node (lf 12013887651) (lf 1117010363385823290) (lf 12013887651) (lf 12013887651)) (node (lf 59928820162635) (lf 107764488405060) (lf 59928820162635) (lf 59928820162635)) (lf 136905708208312) (lf 1117009265149542484)))) (node (node (node (node (lf 155655) (lf 900805692213133336) (lf 155655) (lf 155655)) (node (lf 88859811120685952419553286) (lf 8486457149184428113996) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 5436465227) (lf 3260681)) (node (node (lf 1155085) (lf 774704900767809564) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 936849886690279432) (lf 12819226795) (lf 12819226795)) (lf 16577650839) (lf 3522871)) (node (node (lf 1220629) (lf 112155286781992) (lf 1220629) (lf 1220629)) (node (lf 11584834534455804051482) (lf 6272613642368306118676) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 15504007363) (lf 3375481)) (node (node (lf 88521223348365) (lf 8486529189186280128556) (lf 88521223348365) (lf 88521223348365)) (node (lf 15503794371) (lf 792723701350400036) (lf 15503794371) (lf 15503794371)) (lf 1704112) (lf 954857688331354156))) (node (node (node (lf 1597587) (lf 918828887084204056) (lf 1597587) (lf 1597587)) (node (lf 57727649128485) (lf 8486529211176512684116) (lf 57727649128485) (lf 57727649128485)) (lf 1712209) (lf 3195157)) (node (node (lf 81605370723245044590002182) (lf 8486276978811053899804) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450157) (lf 6051198665889813790732) (lf 1450157) (lf 1450157)) (lf 5973286937) (lf 3342667)) (node (node (lf 84023517438318590189256710) (lf 1035940071326973992) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819308721) (lf 6272631657866327261206) (lf 12819308721) (lf 12819308721)) (lf 125909249589412) (lf 3359103)) (node (node (lf 10805829787) (lf 954863182601158710) (lf 10805829787) (lf 10805829787)) (node (lf 57730333745221) (lf 972878685722574886) (lf 57730333745221) (lf 57730333745221)) (lf 991349) (lf 1026920777309929483))) (node (node (node (lf 13221568645) (lf 116553870163992) (lf 13221568645) (lf 13221568645)) (node (lf 33538124898317) (lf 7231754255613330292744) (lf 33538124898317) (lf 33538124898317)) (lf 14295916739) (lf 3326235)) (node (node (lf 5435957261) (lf 900805693421453340) (lf 5435957261) (lf 5435957261)) (node (lf 11946721428) (lf 6051225687487578062860) (lf 11946721428) (lf 11946721428)) (lf 1745101) (lf 3490135)) (node (node (lf 48930482233367) (lf 819749694074175532) (lf 48930482233367) (lf 48930482233367)) (node (lf 1728707) (lf 8191075029336124031002) (lf 1728707) (lf 1728707)) (lf 66527500755017) (lf 117657073008664)) (node (node (lf 88521290514576) (lf 1026930672914726970) (lf 88521290514576) (lf 88521290514576)) (node (lf 119311039013001) (lf 101166881767472) (lf 119311039013001) (lf 119311039013001)) (lf 16577781975) (lf 136347495383047))) (node (node (node (lf 79791760605869320014209030) (lf 1035940071326973976) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1433647) (lf 6493992579054663139336) (lf 1433647) (lf 1433647)) (lf 14295802005) (lf 3457321)) (node (node (lf 14027202705) (lf 9150620974244193681436) (lf 14027202705) (lf 14027202705)) (node (lf 105015642742935) (lf 7969786150348663422988) (lf 105015642742935) (lf 105015642742935)) (lf 122609909481630) (lf 3391845)) (node (node (lf 85772310036618) (lf 900814489514475564) (lf 85772310036618) (lf 85772310036618)) (node (lf 125907571876035) (lf 855785095008075808) (lf 125907571876035) (lf 125907571876035)) (lf 15168258218) (lf 1116978478823964700)) (node (node (lf 10773096719422698307588) (lf 1035953265466703930) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 59928820162629) (lf 114361558171728) (lf 59928820162629) (lf 59928820162629)) (lf 892989) (lf 1117010363385823243)))) (node (node (node (node (lf 286739) (lf 94560953106456) (lf 286739) (lf 286739)) (node (lf 100067236438178) (lf 1035940071327088716) (lf 100067236438178) (lf 100067236438178)) (lf 7449731147) (lf 3195149)) (node (node (lf 81000834017446539126980612) (lf 954848888546983964) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 1071957875511640072) (lf 16040583343) (lf 16040583343)) (lf 48934106603593) (lf 3522875)) (node (node (lf 10182981044251920580612) (lf 125351036928040) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4094124077) (lf 828753600833699860) (lf 4094124077) (lf 4094124077)) (lf 1876069) (lf 3473785)) (node (node (lf 720662262378037388) (lf 100061598400566) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15503843523) (lf 101166076461092) (lf 15503843523) (lf 15503843523)) (lf 974899) (lf 1035922479140667403))) (node (node (node (lf 872488965) (lf 1026915279751708696) (lf 872488965) (lf 872488965)) (node (lf 10920940888539839889416) (lf 1035945568885227606) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 14027448525) (lf 3162391)) (node (node (lf 1695889) (lf 819740900128636956) (lf 1695889) (lf 1695889)) (node (lf 1499315) (lf 828743704692031500) (lf 1499315) (lf 1499315)) (lf 136903762043081) (lf 3178833)) (node (node (lf 100615985488019) (lf 1035944469373550632) (lf 100615985488019) (lf 100615985488019)) (node (lf 104465954111648) (lf 972878684648833046) (lf 104465954111648) (lf 104465954111648)) (lf 13208400242012188368994) (lf 3506559)) (node (node (lf 10671579287) (lf 963870381855916086) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852041) (lf 7674728331454972461094) (lf 48933703852041) (lf 48933703852041)) (lf 8121147495) (lf 1116992771199516683))) (node (node (node (lf 11074183301) (lf 126450682773528) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238059478307651620) (lf 5903624711100845686792) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1744981) (lf 3490077)) (node (node (lf 3288604689) (lf 9150503880653881835548) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503578662) (lf 7010456379322219577356) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 6376087639) (lf 3440987)) (node (node (lf 48929945329673) (lf 819749696221659180) (lf 48929945329673) (lf 48929945329673)) (node (lf 1613893) (lf 738675008263716890) (lf 1613893) (lf 1613893)) (lf 66527500738601) (lf 136347495104523)) (node (node (lf 2886000675) (lf 1026932871938015290) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 936853188446388286) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2039929) (lf 1035937872303685643))) (node (node (node (lf 13422895236) (lf 1035944469373550616) (lf 13422895236) (lf 13422895236)) (node (lf 7449485359) (lf 6494001586253917896712) (lf 7449485359) (lf 7449485359)) (lf 103367511432038939215151126) (lf 3326251)) (node (node (lf 1812111379) (lf 94564040146984) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 101164465848332) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6376005665) (lf 3424615)) (node (node (lf 18143888236557) (lf 8412634126500250615852) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377215173) (lf 1071957877122252832) (lf 125908377215173) (lf 125908377215173)) (lf 1957999) (lf 9328607272)) (node (node (lf 15369281699) (lf 7896161336625625464904) (lf 15369281699) (lf 15369281699)) (node (lf 12249124496039062568972) (lf 1071978769453793374) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 210014640652350) (lf 126450683035659)))) (node (node (node (node (lf 1138821) (lf 112155286634520) (lf 1138821) (lf 1138821)) (node (lf 1035927981531652258) (lf 9150621000632472748108) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 14966989007) (lf 3326221)) (node (node (lf 7527046280383705464964) (lf 1116978477548240924) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215841098488869093392) (lf 882780300735184904) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 8120901719) (lf 3178821)) (node (node (lf 14295474325) (lf 954873077803057192) (lf 14295474325) (lf 14295474325)) (node (lf 34638576148527) (lf 5903651740395191353366) (lf 34638576148527) (lf 34638576148527)) (lf 107598678076773038304280644) (lf 3219847)) (node (node (lf 4228128799) (lf 900819987072614454) (lf 4228128799) (lf 4228128799)) (node (lf 126457663258818) (lf 7010528451209908797478) (lf 126457663258818) (lf 126457663258818)) (lf 13651122103079349665842) (lf 100064886734902))) (node (node (node (lf 1409392645) (lf 918834384642424856) (lf 1409392645) (lf 1409392645)) (node (lf 10994520702000933650442) (lf 9150621006130030886998) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 14027399313) (lf 3293463)) (node (node (lf 1433759) (lf 900805692213379100) (lf 1433759) (lf 1433759)) (node (lf 12282388627) (lf 7674512144379207122956) (lf 12282388627) (lf 12282388627)) (lf 136354006221000) (lf 3342673)) (node (node (lf 117658348609682) (lf 1035945568885194792) (lf 117658348609682) (lf 117658348609682)) (node (lf 12349472928) (lf 8191210135125922136086) (lf 12349472928) (lf 12349472928)) (lf 15504007335) (lf 9328459800)) (node (node (lf 14966579351) (lf 1035927976699183158) (lf 14966579351) (lf 14966579351)) (node (lf 14564270277) (lf 999890383721447462) (lf 14564270277) (lf 14564270277)) (lf 974935) (lf 116557561364538))) (node (node (node (lf 73735) (lf 963880277192015896) (lf 73735) (lf 73735)) (node (lf 97318390292621) (lf 828744803935240200) (lf 97318390292621) (lf 97318390292621)) (lf 12544308436063486623764) (lf 3277089)) (node (node (lf 10805715085) (lf 963856088204754972) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957911) (lf 828750301761896460) (lf 101717107957911) (lf 101717107957911)) (lf 778327) (lf 3318163)) (node (node (lf 10330573015638421438472) (lf 918828887084318764) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 55531042054213) (lf 765696606027989018) (lf 55531042054213) (lf 55531042054213)) (lf 13282196222757367775272) (lf 819740903416971292)) (node (node (lf 15235063971) (lf 1026937269984591930) (lf 15235063971) (lf 15235063971)) (node (lf 13758980291) (lf 909834889216999492) (lf 13758980291) (lf 13758980291)) (lf 1693419988130267224) (lf 963886877818667092))) (node (node (node (lf 106507) (lf 1035945568885194776) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 7969741112153366380552) (lf 4228243495) (lf 4228243495)) (lf 16577667287) (lf 3178801)) (node (node (lf 12013707411) (lf 100059450884136) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 5682272796012252938260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 193519952724000) (lf 3285391)) (node (node (lf 10478020867438799962124) (lf 8412670155297269645356) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 125907840311429) (lf 828753601907441700) (lf 125907840311429) (lf 125907840311429)) (lf 1958095) (lf 125351036780555)) (node (node (lf 1026915284114751620) (lf 9150548940839411433544) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758980293) (lf 972885278631592004) (lf 13758980293) (lf 13758980293)) (lf 3318163) (lf 1035953265466703883))))) (node (node (node (node (node (lf 155653) (lf 85764591550488) (lf 155653) (lf 155653)) (node (lf 56628540203047) (lf 9150620998433449492552) (lf 56628540203047) (lf 56628540203047)) (lf 14027432077) (lf 3178761)) (node (node (lf 1269899) (lf 1035953265466703896) (lf 1269899) (lf 1269899)) (node (lf 12819243183) (lf 855785093397463048) (lf 12819243183) (lf 12819243183)) (lf 16577716439) (lf 3359031)) (node (node (lf 12013756563) (lf 1035927976698888232) (lf 12013756563) (lf 12013756563)) (node (lf 34638710399003) (lf 828747003763834900) (lf 34638710399003) (lf 34638710399003)) (lf 15369789635) (lf 3391859)) (node (node (lf 10805813403) (lf 1026915279752085548) (lf 10805813403) (lf 10805813403)) (node (lf 8412670172895966150788) (lf 765702103586127908) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1949872) (lf 819749699509993516))) (node (node (node (lf 1335435) (lf 126450682626072) (lf 1335435) (lf 1335435)) (node (lf 57727649128487) (lf 1026937269984641108) (lf 57727649128487) (lf 57727649128487)) (lf 1827023) (lf 3293455)) (node (node (lf 385055) (lf 7895981168451274506268) (lf 385055) (lf 385055)) (node (lf 11879702701) (lf 5534689831825006821388) (lf 11879702701) (lf 11879702701)) (lf 5973385241) (lf 3162443)) (node (node (lf 47832447000599) (lf 963882476215304232) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292335) (lf 828750302432985110) (lf 12819292335) (lf 12819292335)) (lf 15369781444) (lf 3473789)) (node (node (lf 4228112407) (lf 8412634131997808754742) (lf 4228112407) (lf 4228112407)) (node (lf 48933703852101) (lf 882806693175001126) (lf 48933703852101) (lf 48933703852101)) (lf 1859763) (lf 963870381587218443))) (node (node (node (lf 9463472261) (lf 1116992771199516696) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 101164465954828) (lf 26941055131685) (lf 26941055131685)) (lf 5704933395) (lf 3195163)) (node (node (lf 1140957193) (lf 1026906483658801180) (lf 1140957193) (lf 1140957193)) (node (lf 12349489316) (lf 5682272791614206427148) (lf 12349489316) (lf 12349489316)) (lf 1558297154224275482) (lf 3359063)) (node (node (lf 13745439023113) (lf 1035953265466703912) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161584323) (lf 828750302701420570) (lf 14161584323) (lf 14161584323)) (lf 66527500755045) (lf 112159514787864)) (node (node (lf 10625473221738958618640) (lf 918844280247222330) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 119311039013061) (lf 972870984980430890) (lf 119311039013061) (lf 119311039013061)) (lf 16712130791) (lf 125353654517818))) (node (node (node (lf 79791760533807327459983364) (lf 963882476215304216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96768634470540) (lf 828750301493461000) (lf 96768634470540) (lf 96768634470540)) (lf 14564368581) (lf 3260711)) (node (node (lf 14026940553) (lf 1116978477548650524) (lf 14026940553) (lf 14026940553)) (node (lf 135802102669463) (lf 7453232280287582666764) (lf 135802102669463) (lf 135802102669463)) (lf 122609909481630) (lf 3514795)) (node (node (lf 85232590957989897410068490) (lf 1035922479140782124) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97926681115941660810297348) (lf 972862188887408666) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15973761226) (lf 1026906486276390940)) (node (node (lf 15235113123) (lf 125351037190202) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921869) (lf 936859785516154954) (lf 44535388921869) (lf 44535388921869)) (lf 136905708208312) (lf 117657073041494)))) (node (node (node (node (lf 548871) (lf 85767946993688) (lf 548871) (lf 548871)) (node (lf 88859811120685952352403462) (lf 9150539935839179931724) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 6376005711) (lf 3293449)) (node (node (lf 42334217805837) (lf 85765799608348) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452267) (lf 972878683709308936) (lf 16040452267) (lf 16040452267)) (lf 9076798002144061571222) (lf 3359035)) (node (node (lf 46731190542357) (lf 116553870164008) (lf 46731190542357) (lf 46731190542357)) (node (lf 11584834534455803985946) (lf 828750302298767380) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 15504007331) (lf 3408249)) (node (node (lf 10805813397) (lf 9150611975841031946284) (lf 10805813397) (lf 10805813397)) (node (lf 15503843529) (lf 855785095276511268) (lf 15503843529) (lf 15503843529)) (lf 974965) (lf 963864887586111532))) (node (node (node (lf 1597603) (lf 954857684640038936) (lf 1597603) (lf 1597603)) (node (lf 57727112224777) (lf 9150611997831264501844) (lf 57727112224777) (lf 57727112224777)) (lf 5436465229) (lf 3227925)) (node (node (lf 1187979) (lf 9150359765465805717532) (lf 1187979) (lf 1187979)) (node (lf 1450129) (lf 6124985642184786214924) (lf 1450129) (lf 1450129)) (lf 8120901657) (lf 3391821)) (node (node (lf 84023517546404981246148614) (lf 1117004865827602472) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819308705) (lf 828753600967917590) (lf 12819308705) (lf 12819308705)) (lf 15369535652) (lf 3383707)) (node (node (lf 10805829783) (lf 8412670160794827784246) (lf 10805829783) (lf 10805829783)) (node (lf 48933166948361) (lf 999900283486847014) (lf 48933166948361) (lf 48933166948361)) (lf 958565) (lf 1026920779927552054))) (node (node (node (lf 10000375941) (lf 117653516009496) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 7453115184498247565320) (lf 26941055082509) (lf 26941055082509)) (lf 14295916691) (lf 3375389)) (node (node (lf 2214731785) (lf 8412616103305648078876) (lf 2214731785) (lf 2214731785)) (node (lf 12349374612) (lf 6125012663782550487052) (lf 12349374612) (lf 12349374612)) (lf 1745053) (lf 3539287)) (node (node (lf 48929945346057) (lf 7379517379178834346028) (lf 48929945346057) (lf 48929945346057)) (node (lf 1859779) (lf 6125057707475405668378) (lf 1859779) (lf 1859779)) (lf 66527500754985) (lf 6039994379)) (node (node (lf 1335331) (lf 1117002666804314170) (lf 1335331) (lf 1335331)) (node (lf 972891882211803272) (lf 972874283515314224) (lf 972891882211803272) (lf 972891882211803272)) (lf 16577781943) (lf 136347495383051))) (node (node (node (lf 9664798852) (lf 1117004865827602456) (lf 9664798852) (lf 9664798852)) (node (lf 3288719403) (lf 828752500516749320) (lf 3288719403) (lf 3288719403)) (lf 972894631594852500) (lf 3162411)) (node (node (lf 7674638256168252833928) (lf 94561892663336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802505322663) (lf 882806691430170636) (lf 135802505322663) (lf 135802505322663)) (lf 122609909481630) (lf 3424613)) (node (node (lf 86871821664394) (lf 7822338316140471222316) (lf 86871821664394) (lf 86871821664394)) (node (lf 125907840311491) (lf 972878685319921696) (lf 125907840311491) (lf 125907840311491)) (lf 7315693645) (lf 100059182333963)) (node (node (lf 10773348921001831055364) (lf 1117018059967332410) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535388872717) (lf 999917876880851032) (lf 44535388872717) (lf 44535388872717)) (lf 208914994790460) (lf 1117010364661170262)))) (node (node (node (node (lf 548883) (lf 100059182333976) (lf 548883) (lf 548883)) (node (lf 126455515504802) (lf 1117004865827717196) (lf 126455515504802) (lf 126455515504802)) (lf 7449862223) (lf 3244301)) (node (node (lf 95118293082253) (lf 85767947091996) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781505959783715651750) (lf 7453367386077380771848) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 66526426882133) (lf 3244351)) (node (node (lf 10537312403) (lf 126450682773544) (lf 10537312403) (lf 10537312403)) (node (lf 4094124061) (lf 855785094202769428) (lf 4094124061) (lf 4094124061)) (lf 59930162520133) (lf 3506553)) (node (node (lf 1302559) (lf 1026920777309962294) (lf 1302559) (lf 1302559)) (node (lf 15503909059) (lf 855774096133701668) (lf 15503909059) (lf 15503909059)) (lf 811091) (lf 1116987273641295883))) (node (node (node (lf 1409359877) (lf 1116987273641295896) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 1117010363385856086) (lf 1400875) (lf 1400875)) (lf 14027448521) (lf 3211543)) (node (node (lf 1302667) (lf 8412535038512355262492) (lf 1302667) (lf 1302667)) (node (lf 1466531) (lf 7010429357724455305228) (lf 1466531) (lf 1466531)) (lf 136903762026697) (lf 3211601)) (node (node (lf 118209782145171) (lf 1117009263874179112) (lf 118209782145171) (lf 118209782145171)) (node (lf 12752191664) (lf 999900282413105174) (lf 12752191664) (lf 12752191664)) (lf 108203214782563847118798886) (lf 3539327)) (node (node (lf 12819095707) (lf 8412679167994082541622) (lf 12819095707) (lf 12819095707)) (node (lf 57729796874249) (lf 7969876236634862157862) (lf 57729796874249) (lf 57729796874249)) (lf 8121147479) (lf 1116992772475125814))) (node (node (node (lf 13221666949) (lf 136347495383064) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238057828838834188) (lf 7969660047360073564168) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 46734814781461) (lf 3522845)) (node (node (lf 5436088337) (lf 954848888949997596) (lf 5436088337) (lf 5436088337)) (node (lf 11437512784544503578646) (lf 7969687071156861091852) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6376087631) (lf 3473755)) (node (node (lf 48930482233353) (lf 8412535047308448284716) (lf 48930482233353) (lf 48930482233353)) (node (lf 55531042021443) (lf 6272640667264605274138) (lf 55531042021443) (lf 55531042021443)) (lf 57731139051561) (lf 136348770959384)) (node (node (lf 11208532131) (lf 1035940071326974010) (lf 11208532131) (lf 11208532131)) (node (lf 12175202411205714526218) (lf 999903583229689918) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 13872496543863466164312) (lf 1026932874555457612))) (node (node (node (lf 13422952585) (lf 1117009263874179096) (lf 13422952585) (lf 13422952585)) (node (lf 3154468903) (lf 828753600028393480) (lf 3154468903) (lf 3154468903)) (lf 14564384979) (lf 3391789)) (node (node (lf 1812127763) (lf 1026915279751708712) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 7453340366678639755276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 5973352481) (lf 3457383)) (node (node (lf 15944730714125) (lf 8486421102795223040044) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111478853765) (lf 972865487422292000) (lf 117111478853765) (lf 117111478853765)) (lf 7449927759) (lf 117653515862027)) (node (node (lf 11611185285) (lf 954873078205808712) (lf 11611185285) (lf 11611185285)) (node (lf 114912724082885) (lf 972881980096708670) (lf 114912724082885) (lf 114912724082885)) (lf 210014640521278) (lf 136347495645191)))) (node (node (node (node (lf 1204357) (lf 116553870016536) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 963886874530332756) (lf 26940786663461) (lf 26940786663461)) (lf 16040730831) (lf 3162383)) (node (node (lf 7527046286980976582794) (lf 6715389547731715719196) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1369121227842879504) (lf 7674755336560062316552) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 5973401625) (lf 3195205)) (node (node (lf 14295408773) (lf 1026930672914726952) (lf 14295408773) (lf 14295408773)) (node (lf 4228341815) (lf 6051225692985136201750) (lf 4228341815) (lf 4228341815)) (lf 107598678076773038304280612) (lf 3375485)) (node (node (lf 6375612447) (lf 8412616117599299239990) (lf 6375612447) (lf 6375612447)) (node (lf 126458200129730) (lf 828759099599880230) (lf 126458200129730) (lf 126458200129730)) (lf 2023651) (lf 918834384642424843))) (node (node (node (lf 2483134469) (lf 954863182198259736) (lf 2483134469) (lf 2483134469)) (node (lf 11745468587) (lf 1035953265466703962) (lf 11745468587) (lf 11745468587)) (lf 941365585509941392) (lf 3424537)) (node (node (lf 1695903) (lf 918820090991296540) (lf 1695903) (lf 1695903)) (node (lf 12416606373) (lf 7969660049559096819724) (lf 12416606373) (lf 12416606373)) (lf 136354006204616) (lf 3375445)) (node (node (lf 117659959222418) (lf 1117010363385823272) (lf 117659959222418) (lf 117659959222418)) (node (lf 1597507) (lf 972859989864153110) (lf 1597507) (lf 1597507)) (lf 16577847527) (lf 94567328481304)) (node (node (lf 14966841503) (lf 1116992771199811638) (lf 14966841503) (lf 14966841503)) (node (lf 13490495625) (lf 7010555475006696325162) (lf 13490495625) (lf 13490495625)) (lf 974903) (lf 117657073008698))) (node (node (node (lf 188423) (lf 109957203165208) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 7969669054559328321544) (lf 95119232770189) (lf 95119232770189)) (lf 12544308436063486509076) (lf 3195173)) (node (node (lf 11879456909) (lf 8412679153700431380508) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091751) (lf 7010483400919983849484) (lf 105015777091751) (lf 105015777091751)) (lf 778319) (lf 3375457)) (node (node (lf 1269787) (lf 954857684640153644) (lf 1269787) (lf 1269787)) (node (lf 55531042086981) (lf 882806692369694746) (lf 55531042086981) (lf 55531042086981)) (lf 16040878283) (lf 85771235573788)) (node (node (lf 11476983971) (lf 1035944469373550650) (lf 11476983971) (lf 11476983971)) (node (lf 927853687049044106) (lf 936856486981271620) (lf 927853687049044106) (lf 927853687049044106)) (lf 136905775325369) (lf 1026937272601968724))) (node (node (node (lf 221195) (lf 1117010363385823256) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 747672311913824264) (lf 7449468967) (lf 7449468967)) (lf 14564384919) (lf 3211569)) (node (node (lf 14161191059) (lf 900819985864507432) (lf 14161191059) (lf 14161191059)) (node (lf 1515703) (lf 5903633724897170210836) (lf 1515703) (lf 1515703)) (lf 1859683) (lf 3309935)) (node (node (lf 10478020865789331144716) (lf 8486457131592242069548) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8412670172896167502018) (lf 7969741127546529169444) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1958063) (lf 125353654517800)) (node (node (lf 1368103) (lf 1026930672914874440) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 972888577166475338) (lf 112713566560397) (lf 112713566560397)) (lf 3449251) (lf 1035953267949748324))))) (node (node (node (node (node (lf 286725) (lf 774704900767711256) (lf 286725) (lf 286725)) (node (lf 88858040197222780681601030) (lf 954875277229064268) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 936861435992506508) (lf 3211529)) (node (node (lf 1400971) (lf 1117018059967332376) (lf 1400971) (lf 1400971)) (node (lf 16040468655) (lf 882806691161735176) (lf 16040468655) (lf 16040468655)) (lf 14967038103) (lf 3408183)) (node (node (lf 14161240211) (lf 1116992771199516712) (lf 14161240211) (lf 14161240211)) (node (lf 34638576050203) (lf 7010456383720266088468) (lf 34638576050203) (lf 34638576050203)) (lf 15369789603) (lf 3424627)) (node (node (lf 86322065875085) (lf 1035922479141044268) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670172896167501956) (lf 828759099465662500) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 15973613744) (lf 94567328596012))) (node (node (node (lf 1597579) (lf 136347495235608) (lf 1597579) (lf 1597579)) (node (lf 57727112241161) (lf 1035944469373599828) (lf 57727112241161) (lf 57727112241161)) (lf 1958095) (lf 3326223)) (node (node (lf 647199) (lf 774704903854850076) (lf 647199) (lf 647199)) (node (lf 1450159) (lf 5682263784414951669772) (lf 1450159) (lf 1450159)) (lf 66526426865689) (lf 3195211)) (node (node (lf 47832447049751) (lf 112156226453544) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819292319) (lf 7969714098252183502870) (lf 12819292319) (lf 12819292319)) (lf 15369781412) (lf 3506557)) (node (node (lf 6375596055) (lf 8486421108292781178934) (lf 6375596055) (lf 6375596055)) (node (lf 57729796874309) (lf 909828290939273254) (lf 57729796874309) (lf 57729796874309)) (lf 1728691) (lf 100061598367755))) (node (node (node (lf 10000343173) (lf 109955995090968) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 999883787524096026) (lf 26941055131661) (lf 26941055131661)) (lf 6107619411) (lf 3244315)) (node (node (lf 2214731789) (lf 1035913683047759900) (lf 2214731789) (lf 2214731789)) (node (lf 12349489300) (lf 6124994649384040972300) (lf 12349489300) (lf 12349489300)) (lf 1558297154224209946) (lf 3408215)) (node (node (lf 48929945346069) (lf 1117018059967332392) (lf 48929945346069) (lf 48929945346069)) (node (lf 15235326147) (lf 7010483408616565243930) (lf 15235326147) (lf 15235326147)) (lf 57731273498697) (lf 116557561364504)) (node (node (lf 10805829789) (lf 954873077803057210) (lf 10805829789) (lf 10805829789)) (node (lf 114912455598217) (lf 855785096081817648) (lf 114912455598217) (lf 114912455598217)) (lf 16712130775) (lf 126450682773515))) (node (node (node (lf 79791760605864921497911300) (lf 112156226453528) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 95119165653132) (lf 7969714090555602108424) (lf 95119165653132) (lf 95119165653132)) (lf 14564368533) (lf 3309863)) (node (node (lf 11879587985) (lf 8486529180390187106332) (lf 11879587985) (lf 11879587985)) (node (lf 105015642841255) (lf 7010528436916257636364) (lf 105015642841255) (lf 105015642841255)) (lf 14967029918) (lf 3539297)) (node (node (lf 711654513434574986) (lf 1116987273641410604) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 97926681115943860034904068) (lf 828753601639006240) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 15973761194) (lf 1035913683047514123)) (node (node (lf 1351717) (lf 126450683035706) (lf 1351717) (lf 1351717)) (node (lf 59928551710789) (lf 972891881070067792) (lf 59928551710789) (lf 59928551710789)) (lf 16711876792) (lf 1035945568885194763)))) (node (node (node (node (lf 155659) (lf 1026906483658555416) (lf 155659) (lf 155659)) (node (lf 127005875298467) (lf 8412679180088710447180) (lf 127005875298467) (lf 127005875298467)) (lf 7449747535) (lf 3326217)) (node (node (lf 80999653353768227677749252) (lf 900805692213231644) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 999900281473581064) (lf 12819226791) (lf 12819226791)) (lf 1777753) (lf 3391803)) (node (node (lf 10182728842672787832836) (lf 117653516009512) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11584825526706189451290) (lf 7010483405318030360596) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1859779) (lf 3424633)) (node (node (lf 10805813389) (lf 9150620983040286703660) (lf 10805813389) (lf 10805813389)) (node (lf 15503909065) (lf 882806693040783396) (lf 15503909065) (lf 15503909065)) (lf 958547) (lf 94567328858156))) (node (node (node (lf 873787397950750852) (lf 963864884028997656) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 57727649128457) (lf 9150621005030519259220) (lf 57727649128457) (lf 57727649128457)) (lf 5436448841) (lf 3277077)) (node (node (lf 1302673) (lf 819740897981153308) (lf 1302673) (lf 1302673)) (node (lf 1466419) (lf 6272559594774731063308) (lf 1466419) (lf 1466419)) (lf 119311441764553) (lf 3457357)) (node (node (lf 84023517546408279848181766) (lf 116554273030184) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12819243169) (lf 8191102048734865047574) (lf 12819243169) (lf 12819243169)) (lf 1892455) (lf 3408255)) (node (node (lf 12819112095) (lf 8486457137089800208438) (lf 12819112095) (lf 12819112095)) (node (lf 57729259970569) (lf 101166210678822) (lf 57729259970569) (lf 57729259970569)) (lf 958549) (lf 1035927976698888203))) (node (node (node (lf 11074117765) (lf 6040272920) (lf 11074117765) (lf 11074117765)) (node (lf 33538393350157) (lf 7674476113383164837896) (lf 33538393350157) (lf 33538393350157)) (lf 14430134467) (lf 3391773)) (node (node (lf 3288473609) (lf 9150485866255372320796) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 6272586616372495335436) (lf 1499191) (lf 1499191)) (lf 1679517) (lf 3359067)) (node (node (lf 18143619751945) (lf 7527091331768779194412) (lf 18143619751945) (lf 18143619751945)) (node (lf 14161633475) (lf 6272631660065350516762) (lf 14161633475) (lf 14161633475)) (lf 57731273269289) (lf 9328869400)) (node (node (lf 2617548835) (lf 963882476215304250) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 882809992917844030) (lf 1663051) (lf 1663051)) (lf 16577650871) (lf 136348770959418))) (node (node (node (lf 109960827576452) (lf 963886874261880856) (lf 109960827576452) (lf 109960827576452)) (node (lf 3288719399) (lf 7969732104954111623176) (lf 3288719399) (lf 3288719399)) (lf 1761367) (lf 3195179)) (node (node (lf 1204243) (lf 918828887084204072) (lf 1204243) (lf 1204243)) (node (lf 135802505322647) (lf 909828289194442764) (lf 135802505322647) (lf 135802505322647)) (lf 6376071249) (lf 3457381)) (node (node (lf 1286173) (lf 7896125292435443646508) (lf 1286173) (lf 1286173)) (node (lf 125908377182403) (lf 999900283084193824) (lf 125908377182403) (lf 125908377182403)) (lf 7315693613) (lf 100064886702120)) (node (node (lf 10773348923201055662084) (lf 1117019159478976570) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 12248998395249496195084) (lf 118759604682840) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 7449862207) (lf 125351037190155)))) (node (node (node (node (lf 548899) (lf 3892641816) (lf 548899) (lf 548899)) (node (lf 126456052375714) (lf 8486529206778466173004) (lf 126456052375714) (lf 126456052375714)) (lf 14027448523) (lf 3260685)) (node (node (lf 6346382602072256233604) (lf 1026906483658653724) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450033) (lf 7674728314962298044424) (lf 1450033) (lf 1450033)) (lf 48934106603545) (lf 3350935)) (node (node (lf 14295408787) (lf 136347495383080) (lf 14295408787) (lf 14295408787)) (node (lf 4094009373) (lf 7674755343157132083220) (lf 4094009373) (lf 4094009373)) (lf 57731139018789) (lf 3539321)) (node (node (lf 2214846491) (lf 1116992771199549494) (lf 2214846491) (lf 2214846491)) (node (lf 15503909071) (lf 972867686445547556) (lf 15503909071) (lf 15503909071)) (lf 811059) (lf 1116987274916986924))) (node (node (node (lf 2483101701) (lf 100059450884120) (lf 2483101701) (lf 2483101701)) (node (lf 10994466657705893576714) (lf 8486529212276024311894) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 14027432137) (lf 3227927)) (node (node (lf 1433739) (lf 8486322014807327686684) (lf 1433739) (lf 1433739)) (node (lf 1466515) (lf 7231790286609372577804) (lf 1466515) (lf 1466515)) (lf 119311374647496) (lf 3244369)) (node (node (lf 118209782210711) (lf 117653784674344) (lf 118209782210711) (lf 118209782210711)) (node (lf 12752191648) (lf 101165136936982) (lf 12752191648) (lf 12752191648)) (lf 13208400238713586335782) (lf 85771235328007)) (node (node (lf 14966579355) (lf 9150548930943806783542) (lf 14966579355) (lf 14966579355)) (node (lf 57730333745161) (lf 7969930279830390702118) (lf 57730333745161) (lf 57730333745161)) (lf 8121147447) (lf 109960491499578))) (node (node (node (lf 13221798021) (lf 918844280247222296) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238059478307602444) (lf 5682272789415183171592) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 48933972254741) (lf 3178785)) (node (node (lf 5436219409) (lf 8412670146501176623132) (lf 5436219409) (lf 5436219409)) (node (lf 11437512780695877238806) (lf 6125039685380314759180) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 778331) (lf 3490139)) (node (node (lf 10330573015638421454868) (lf 9150404810258172526636) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 46734412161093) (lf 828753601236353050) (lf 46734412161093) (lf 46734412161093)) (lf 66527500509225) (lf 85771235426332)) (node (node (lf 11476967587) (lf 1117004865827602490) (lf 11476967587) (lf 11476967587)) (node (lf 12175256455500821782538) (lf 104465953521726) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 1693419988264583272) (lf 1035940071326973963))) (node (node (node (lf 109960827576452) (lf 117653784674328) (lf 109960827576452) (lf 109960827576452)) (node (lf 4228243499) (lf 7231871349203642138632) (lf 4228243499) (lf 4228243499)) (lf 14967054551) (lf 3457325)) (node (node (lf 10134659219) (lf 1035922479140667432) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 855760901994168332) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 193520355442768) (lf 3309929)) (node (node (lf 18143888187405) (lf 9150503889449974857772) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907571875973) (lf 6272640672762163413028) (lf 125907571875973) (lf 125907571875973)) (lf 1648378493358686254) (lf 6040125451)) (node (node (lf 15369347237) (lf 9150539933640156676168) (lf 15369347237) (lf 15369347237)) (node (lf 14027432139) (lf 7969930296323065118788) (lf 14027432139) (lf 14027432139)) (lf 210014103650366) (lf 136347495645195)))) (node (node (node (node (lf 1335429) (lf 117653515862040) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 8412679184486756958292) (lf 22542605918217) (lf 22542605918217)) (lf 1695947) (lf 3211535)) (node (node (lf 7527046286980775231620) (lf 774704901707366428) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1369121227842846736) (lf 7969930263337716285448) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 66526426882073) (lf 3227973)) (node (node (lf 954848892909928580) (lf 1035937872303685672) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4228309039) (lf 828747003898052630) (lf 4228309039) (lf 4228309039)) (lf 107598678058756990325784612) (lf 3391869)) (node (node (lf 2080595991) (lf 9150485880549023481910) (lf 2080595991) (lf 2080595991)) (node (lf 126458200178888) (lf 7969786164642314584102) (lf 126458200178888) (lf 126458200178888)) (lf 2023635) (lf 918834388870463542))) (node (node (node (lf 4630618117) (lf 963870381587218456) (lf 4630618117) (lf 4630618117)) (node (lf 11611234467) (lf 1117018059967332442) (lf 11611234467) (lf 11611234467)) (lf 1728595) (lf 3490073)) (node (node (lf 1695919) (lf 954848888547131420) (lf 1695919) (lf 1695919)) (node (lf 12416606357) (lf 8191020978444014092300) (lf 12416606357) (lf 12416606357)) (lf 52232909905947) (lf 3391829)) (node (node (lf 117659959279767) (lf 125351037190184) (lf 117659959279767) (lf 117659959279767)) (node (lf 5033730115) (lf 6125039693076896153626) (lf 5033730115) (lf 5033730115)) (lf 16040911015) (lf 100059182202891)) (node (node (lf 8191210140627843104918) (lf 8486529194683838267446) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14564335817) (lf 7969786166841337839658) (lf 14564335817) (lf 14564335817)) (lf 7986798679) (lf 6040272907))) (node (node (node (lf 319495) (lf 1035937872303685656) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 8191029983444245594120) (lf 97318390243469) (lf 97318390243469)) (lf 119311307530389) (lf 3162407)) (node (node (lf 14026940557) (lf 9150548916650155622428) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091735) (lf 7969714092754625363980) (lf 105015777091735) (lf 105015777091735)) (lf 778271) (lf 3408225)) (node (node (lf 50031738724379) (lf 963864884029112364) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042021381) (lf 936849887898239002) (lf 55531042021381) (lf 55531042021381)) (lf 16040878251) (lf 954848892238331932)) (node (node (lf 12013854883) (lf 1117009263874179130) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 972885284000301124) (lf 1679437) (lf 1679437)) (lf 16712122584) (lf 1035944469373550603))) (node (node (node (lf 352267) (lf 125351037190168) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 828759097586614280) (lf 7449600047) (lf 7449600047)) (lf 14967038163) (lf 3244337)) (node (node (lf 10403111059) (lf 963870381587218472) (lf 10403111059) (lf 10403111059)) (node (lf 16711622839) (lf 7969669061156398088212) (lf 16711622839) (lf 16711622839)) (lf 6913040483) (lf 3342703)) (node (node (lf 10478020867438799912972) (lf 9150539918246993887276) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 7822338331541218279556) (lf 747687705076613156) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040911023) (lf 126453166161960)) (node (node (lf 30239321546787) (lf 1117002666804461640) (lf 30239321546787) (lf 30239321546787)) (node (lf 13758980237) (lf 972891875701358672) (lf 13758980237) (lf 13758980237)) (lf 3514795) (lf 1117018061242564708))))) (node (node (node (node (node (lf 548869) (lf 85765799510040) (lf 548869) (lf 548869)) (node (lf 88859811084653856798556166) (lf 8412670172889455689804) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1695823) (lf 3227913)) (node (node (lf 1663115) (lf 1117019159478976536) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 909828288926007304) (lf 11745452199) (lf 11745452199)) (lf 135804653068439) (lf 3424567)) (node (node (lf 7748434236364146507923) (lf 109955995090984) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11584834534455804051498) (lf 7969687075554907602964) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1892579) (lf 3252619)) (node (node (lf 10537361549) (lf 1116987273641672748) (lf 10537361549) (lf 10537361549)) (node (lf 14430052547) (lf 7969786163542802956324) (lf 14430052547) (lf 14430052547)) (lf 15973613744) (lf 918828891312324652))) (node (node (node (lf 1335443) (lf 94561892663320) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 1117009263874228308) (lf 26940786647049) (lf 26940786647049)) (lf 16040845519) (lf 3178773)) (node (node (lf 647215) (lf 8412490002516081475612) (lf 647215) (lf 647215)) (node (lf 11879686289) (lf 5903624713299868942348) (lf 11879686289) (lf 11879686289)) (lf 8120901705) (lf 3244363)) (node (node (lf 84022336846697872777953286) (lf 1026932871938015272) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015575691422) (lf 8191075027137100775446) (lf 105015575691422) (lf 105015575691422)) (lf 125909249589412) (lf 3539325)) (node (node (lf 6375858207) (lf 9150503894947532996662) (lf 6375858207) (lf 6375858207)) (node (lf 44535120437257) (lf 936849888703545382) (lf 44535120437257) (lf 44535120437257)) (lf 135255098540210) (lf 100064886997046))) (node (node (node (lf 11074084997) (lf 112155286781976) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 5460866824533992112136) (lf 24741897609229) (lf 24741897609229)) (lf 14430150867) (lf 3277083)) (node (node (lf 3288473613) (lf 1116978477548388380) (lf 3288473613) (lf 3288473613)) (node (lf 101167016476820) (lf 7453160222693544607756) (lf 101167016476820) (lf 101167016476820)) (lf 1558295504352788506) (lf 3424599)) (node (node (lf 18143619768329) (lf 1117019159478976552) (lf 18143619768329) (lf 18143619768329)) (node (lf 1663171) (lf 7969714100451206758426) (lf 1663171) (lf 1663171)) (lf 57731273498665) (lf 117653515730955)) (node (node (lf 10805813393) (lf 109957203165242) (lf 10805813393) (lf 10805813393)) (node (lf 119310502109321) (lf 999900284157935664) (lf 119310502109321) (lf 119310502109321)) (lf 16712130743) (lf 126453166161978))) (node (node (node (lf 79791760605869319544422404) (lf 1026932871938015256) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 96768634421388) (lf 6125057697579801018376) (lf 96768634421388) (lf 96768634421388)) (lf 119311307415701) (lf 3326247)) (node (node (lf 14027071633) (lf 9150611967044938924060) (lf 14027071633) (lf 14027071633)) (node (lf 105015642841239) (lf 7969759128750899150860) (lf 105015642841239) (lf 105015642841239)) (lf 14966964382) (lf 3375461)) (node (node (lf 86871888846986) (lf 7527172396562072010796) (lf 86871888846986) (lf 86871888846986)) (node (lf 117111478853827) (lf 7010528447911373914144) (lf 117111478853827) (lf 117111478853827)) (lf 15973564586) (lf 1116978477548142603)) (node (node (lf 55528357437477) (lf 136347495645242) (lf 55528357437477) (lf 55528357437477)) (node (lf 42336231399437) (lf 999913478834339920) (lf 42336231399437) (lf 42336231399437)) (lf 958573) (lf 1117010363385823239)))) (node (node (node (node (lf 286731) (lf 1116978477548142616) (lf 286731) (lf 286731)) (node (lf 127005875364007) (lf 1026932871938129996) (lf 127005875364007) (lf 127005875364007)) (lf 6375989323) (lf 3178765)) (node (node (lf 81000833945388945089052676) (lf 918820090991149084) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 101164197412872) (lf 16040452263) (lf 16040452263)) (lf 5973401685) (lf 3506491)) (node (node (lf 83418980732527781374738436) (lf 6040272936) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11584834533905444192282) (lf 7969714097152671875092) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1859747) (lf 3449251)) (node (node (lf 10537312397) (lf 900819985864540214) (lf 10537312397) (lf 10537312397)) (node (lf 14430101699) (lf 972878685588357156) (lf 14430101699) (lf 14430101699)) (lf 974931) (lf 1026915282369413164))) (node (node (node (lf 1089541) (lf 94564040146968) (lf 1089541) (lf 1089541)) (node (lf 10920940892388331929636) (lf 1026938369496268886) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 12396576851988690042896) (lf 3326229)) (node (node (lf 1433745) (lf 7527091322972686172188) (lf 1433745) (lf 1433745)) (node (lf 3959873587) (lf 6493920523659648335884) (lf 3959873587) (lf 3959873587)) (lf 136903762043093) (lf 3490125)) (node (node (lf 84023517546408279781031942) (lf 1026937269984591912) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416589985) (lf 855785094336987158) (lf 12416589985) (lf 12416589985)) (lf 61029942616103) (lf 3441023)) (node (node (lf 14966595743) (lf 9150539923744552026166) (lf 14966595743) (lf 14966595743)) (node (lf 57730333810761) (lf 1071957877524906022) (lf 57730333810761) (lf 57730333810761)) (lf 991351) (lf 1116992771199516679))) (node (node (node (lf 13221601413) (lf 125351036928024) (lf 13221601413) (lf 13221601413)) (node (lf 90671650296583557193433100) (lf 5534689829625983565832) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 14430134419) (lf 3440925)) (node (node (lf 5435957257) (lf 8486421093999130017820) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 828747003226963980) (lf 34638307581975) (lf 34638307581975)) (lf 14228750492) (lf 3391835)) (node (node (lf 48930482233365) (lf 7822239236948668891180) (lf 48930482233365) (lf 48930482233365)) (node (lf 15235375299) (lf 7010501423015074758682) (lf 15235375299) (lf 15235375299)) (lf 66527500738633) (lf 126450682494987)) (node (node (lf 2885984291) (lf 112156226453562) (lf 2885984291) (lf 2885984291)) (node (lf 50033081294923) (lf 909831590682116158) (lf 50033081294923) (lf 50033081294923)) (lf 1117028512710705334) (lf 954873077803057159))) (node (node (node (lf 109960827576452) (lf 1026937269984591896) (lf 109960827576452) (lf 109960827576452)) (node (lf 4228259887) (lf 738665112659066888) (lf 4228259887) (lf 4228259887)) (lf 52232775720983) (lf 3309867)) (node (node (lf 1543675923) (lf 954857684640038952) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 936849886958714892) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6376071201) (lf 3506533)) (node (node (lf 18143888236565) (lf 918828888023990316) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907840344261) (lf 101165808025632) (lf 125907840344261) (lf 125907840344261)) (lf 7315497005) (lf 3892641803)) (node (node (lf 11611185315) (lf 918844281186779208) (lf 11611185315) (lf 11611185315)) (node (lf 12249124497688531386380) (lf 122058139566174) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 210014640652382) (lf 125353654517850)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109955994943512) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 126456052433063) (lf 9150611993433217990732) (lf 126456052433063) (lf 126456052433063)) (lf 1712335) (lf 3293453)) (node (node (lf 7526974222789667537028) (lf 1035913683047612444) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11215841098488869093392) (lf 7969876220142187741192) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 5973401673) (lf 3547567)) (node (node (lf 10537312389) (lf 918844280247222312) (lf 10537312389) (lf 10537312389)) (node (lf 1564735) (lf 972858890352525332) (lf 1564735) (lf 1564735)) (lf 59930162274341) (lf 3187075)) (node (node (lf 2214846487) (lf 7822320307239519846454) (lf 2214846487) (lf 2214846487)) (node (lf 117661570236610) (lf 828755801064947750) (lf 117661570236610) (lf 117661570236610)) (lf 679987) (lf 100059450884107))) (node (node (node (lf 4630585349) (lf 900819985864507416) (lf 4630585349) (lf 4630585349)) (node (lf 10994520700901422022666) (lf 9150611998930776129622) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 14027432081) (lf 3277079)) (node (node (lf 1695883) (lf 9150404801462079504412) (lf 1695883) (lf 1695883)) (node (lf 12282388643) (lf 7453151215494289850380) (lf 12282388643) (lf 12282388643)) (lf 136354006221012) (lf 3293521)) (node (node (lf 100066162565266) (lf 1026938369496236072) (lf 100066162565266) (lf 100066162565266)) (node (lf 12752126112) (lf 1071957876451164182) (lf 12752126112) (lf 12752126112)) (lf 16040911075) (lf 85771235328024)) (node (node (lf 12819095703) (lf 1026920777310224438) (lf 12819095703) (lf 12819095703)) (node (lf 14027399365) (lf 972868785957175334) (lf 14027399365) (lf 14027399365)) (lf 974951) (lf 112159514787898))) (node (node (node (lf 7231862348606289805445) (lf 954873077803057176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390292645) (lf 5903633718300100444168) (lf 97318390292645) (lf 97318390292645)) (lf 12544308436063486623812) (lf 3244321)) (node (node (lf 9731940489) (lf 9150539909450900865052) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957927) (lf 6272613637970259607564) (lf 101717107957927) (lf 101717107957927)) (lf 6376087583) (lf 3539291)) (node (node (lf 10330573015638421454856) (lf 900814488306401324) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 55530505183301) (lf 7010528444612839030810) (lf 55530505183301) (lf 55530505183301)) (lf 13282128667113555558440) (lf 774704907143184412)) (node (node (lf 12013838499) (lf 963886874261880890) (lf 12013838499) (lf 12013838499)) (node (lf 12175256455500754599946) (lf 1071961177267748926) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1693419988264583256) (lf 1117004867103031372))) (node (node (node (lf 1138699) (lf 1026938369496236056) (lf 1138699) (lf 1138699)) (node (lf 7449468971) (lf 7674593206973476683784) (lf 7449468971) (lf 7449468971)) (lf 122610110881943) (lf 3506477)) (node (node (lf 10403094675) (lf 1116987273641295912) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 972854492306014220) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 193520355442720) (lf 3342697)) (node (node (lf 10478020867438799962132) (lf 954857685043019820) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 125908377247941) (lf 6494001601647080685604) (lf 125908377247941) (lf 125908377247941)) (lf 1958119) (lf 9328869416)) (node (node (lf 15369281669) (lf 963880277460566088) (lf 15369281669) (lf 15369281669)) (node (lf 114912724082829) (lf 936856481612562500) (lf 114912724082829) (lf 114912724082829)) (lf 3227907) (lf 136348770959450)))) (node (node (node (node (lf 1597573) (lf 6040125464) (lf 1597573) (lf 1597573)) (node (lf 57727112241189) (lf 8486466160781729382484) (lf 57727112241189) (lf 57727112241189)) (lf 14966972619) (lf 3244303)) (node (node (lf 647185) (lf 7527046286976412385308) (lf 647185) (lf 647185)) (node (lf 1369121227708629008) (lf 936823496263729160) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 5973385289) (lf 3260741)) (node (node (lf 1237015) (lf 1117002666804314152) (lf 1237015) (lf 1237015)) (node (lf 4228309023) (lf 7010456384819777716246) (lf 4228309023) (lf 4228309023)) (lf 107598678076771388835266596) (lf 3416479)) (node (node (lf 4228112411) (lf 7822338321638029361206) (lf 4228112411) (lf 4228112411)) (node (lf 126458200178882) (lf 792724800862027814) (lf 126458200178882) (lf 126458200178882)) (lf 2023603) (lf 954863182198259723))) (node (node (node (lf 4630683653) (lf 100061598367768) (lf 4630683653) (lf 4630683653)) (node (lf 783720904639398026) (lf 1117019159478976602) (lf 783720904639398026) (lf 783720904639398026)) (lf 5839167571) (lf 3522841)) (node (node (lf 927837191354318986) (lf 963856087936090140) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12013838485) (lf 666609717644263436) (lf 12013838485) (lf 12013838485)) (lf 52232909840411) (lf 3424597)) (node (node (lf 963870386419851410) (lf 126450683035688) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1614019) (lf 6272613645666841002010) (lf 1614019) (lf 1614019)) (lf 16577781927) (lf 100064886702104)) (node (node (lf 1318945) (lf 9150611981338590085174) (lf 1318945) (lf 1318945)) (node (lf 14027399305) (lf 999900283755282474) (lf 14027399305) (lf 14027399305)) (lf 7986798647) (lf 9328869434))) (node (node (node (lf 1122313) (lf 1117002666804314136) (lf 1122313) (lf 1122313)) (node (lf 792728653582860428) (lf 6051225685288554807304) (lf 792728653582860428) (lf 792728653582860428)) (lf 14295916741) (lf 3211559)) (node (node (lf 10805715081) (lf 1026906483659063324) (lf 10805715081) (lf 10805715081)) (node (lf 101717107859607) (lf 7969732107153134878732) (lf 101717107859607) (lf 101717107859607)) (lf 6376087639) (lf 3440993)) (node (node (lf 85231410240267290920763402) (lf 94564040261676) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 97926090784102505085681668) (lf 999900282681540634) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16040681643) (lf 963856091493089308)) (node (node (lf 15235080355) (lf 1026938369496236090) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921925) (lf 999906881764573252) (lf 44535388921925) (lf 44535388921925)) (lf 16712122552) (lf 1117009263874179083))) (node (node (node (lf 614411) (lf 126450683035672) (lf 614411) (lf 614411)) (node (lf 11879702699) (lf 7969786148149640167432) (lf 11879702699) (lf 11879702699)) (lf 122609976631447) (lf 3260721)) (node (node (lf 12013723795) (lf 100061598367784) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 6125012668180596998164) (lf 16711622839) (lf 16711622839)) (lf 15504023779) (lf 3482023)) (node (node (lf 88521223397525) (lf 8412679162496524402732) (lf 88521223397525) (lf 88521223397525)) (node (lf 8412634141899923931268) (lf 7010528450110397169700) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040730801) (lf 136348770959400)) (node (node (lf 56628003282983) (lf 8486529204579442917448) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027432133) (lf 999917871512141912) (lf 14027432133) (lf 14027432133)) (lf 3547567) (lf 1117019159478976523))))))
set_option maxRecDepth 524288 in
private def p25940 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x57e03d80f102de057a6bac50d005919d637f86748c0f181c383867d053935ce137829c9ae306ac09b4d6f8962347e2e285dc995b086c14c469384823292330c19f00ba0b3c68f41e9848607a2190c27900ba067c1908cad0cc21c1c34946a98d2a1aa2320c7170c8135b603c80c7049600ec0464d6b835602fa6b4c1d303f119b633682389acf011c0374621884a02fa054c621015135960238c3898bb011c62e4d4581d235126b1c0e91ac3106405f4cef877601ba03ac04900e91ac60218cee8c5b1be4316461b81521ac430d4d5f852233e2381c0590e053576110829c9ab716a43444cd599aa02a26acc27319591a9638c86a49aaf021413f80be9aab11ec09c4d5380b202a430d87170c0601940028c5a9aa303940e44cd78152335c0944d4f850202fa6a3c19f00f6351a6a6c72d0bdd352e236872a9a930b3c3324d4781e60b3c3954d45882e02fa6a1c087082a03a405f4d418a2207e269fc03101211c0e11087031959187e30f80a88d631c5c358842e8c3f187c67880648c4b18940544d3d80b2051c0944d3b99e21ad2657c61b0151316e65782068e07316c14e45998e3e1c0c2cc4d3984da0a7269bc059043a00d40304d35837e34ce154833686430c141904d3199e219f2697c33f072d34b60a380cb044209b43324cbf80b200dc1d680628ccb016466e86d90cca08140088005197d337602c860b0c72337266accd5041134ae07a82c49a5306e423b81388d3b1c1c34e4d2781ea32c230ec61d0151349667981c2999b074c6664d2380b2030c04680631a4333c43094d1f81e6049a68ec44509a2130a68dcd07045e19a43884d078b52341a68cc72d0d1b1c7c3464d1789aa17ca673c045187119be35c86950c31185e33786d90c2d097604080db04ba339a68ac2810421344e2ea8d118bd61c2c38f871c8cd31bfc3344d0f88ea1382686c4d50985175e2d48441094a175a2fec5fd0d81342e1408c9c9a13318c27b4cc5851e3312683c5af0ba9341639686cf8e3e1b3a386c70f0e19188e31180a88d931b2437187308d7b1c7c35e4d038b7213642f94d0183660c9a67fc543183133f60d8816a99f70abc18d8308994b036465246298c521c643024cf9883602fa662c53d042d32c60db8cb08cdb02a4662866c8cd71c5c3354cf78cf20a7267ac7070cc133ce32b8cf18e0e181a677c0d700d533b60a381c28e57016c0548cd7025d1a2e395868a99d702ec193467b8cda19ec14c4c1d808a01b2308c7190c211c062cc85eb183a1c02674c5f30e5317ac60e8728996b166465a86e699cf013404a4ce58e3219b266accd50cc1337e02e8cde99c706540b880a9011e186c38b860e99c3187c0544cdf83a2081a66ec0610006049a33dc7190cf5336e022806a99b3021c20a80be99a7334c05446358e0e18d266bc63519ab1c1c30f4cd38c42314409346818152188c14d85f98bf21a02652c08103123292318c7170c61334602d80350196051c667c061194f02a46538602999b0a3416d82108c8f1be43234cbb876e0dfa32eccbb0cb9332e0ce812699931c5c32e46438e32190a663c0a90c86331638c861c82cf020c0b34cc383663042660c0f5026d18de31b86f90cc532fe0938061197b18c465dc7170c0532e638c8628996f011c0354cb58e561c02659c5f90cc932c616e8136995f199405485f90c450f1e1e3807082d7020c0b54cad83a208120b5c0fd02d532ae14b8ca9815219e4653c7170c3532960258094994702b4650c0af064d327e1468c9d83a6084264dc3010bbd32661468c9783a6084a614c04918513046041816a8d1316bc60845ff8bfe1a2264ac4af0bc1324e0ee81df0b4d324625985dc8baf116436085d70bfb17f43894c8f838213da646c15d02ed180638486010e52322e2d785f29913171c643c2ff0bbd32160df833899070ac41624c818b8e0bfc2f04c7f989600b263ec4f70b5a10fc36f86bf08b131ee300872918f316ec2f946838e561a0a63bc0bd09d131d635e871f0db931ce2d485d68e0b1c142cc46bf8e1e1afa366c6cd0e56192a638c1030b4d18f62fe863c98df01440fc468f8daa1b8c3474c6d8e561b322fdc5fb0d0e0b4a361c72b0d8531ae15582a5017d17062e0849b18d3048c2384c67851208fa632c4f518c71c3438786de98c3006c014837c98bf121423e810698bb03840354c31868e30c262dc65d0e2e19e2623c0ad0162139a2f1cc470bc5316621181b918af12142714c55816202ec0e44c53873217241cb406d81be01b2628c6f90c6d313e05b802c989b17ac375870f0e41312e0eb81d90b4d312620e8396988f17142704c45884e02fa621c59b0b42122a620c1af09c530fe2e185e2987b037c61dc1ab039130e606f806a986f037c1e3806c986b03d408e4c3381c201ba618c087083a0f6a617c1af0391309e0438341184d30b620b83b709cb0cfc1cc44e189ca02ec2704c2b882e0efc1cc4c2981c60f140364c2787e610541ed4c25882e0efc1cb4c23889a113c2d282c3184307dc0f8802c983f16d425585d6983b1cac38d4c1b83b608fa60cc5a90baa146c60bc70b0dd31c7c3744c158bd619d437f8722982714f46024c118baa303e2f88c0d8e12302e3958728981316a42aa84a70bb1301e2d485b50bad112e224844b005930160ed82870431300e2688c01888a13022e9c5a90ba5) (q (ReplayFast.packedGroup 6 0x1d9403d80790e9e38940bd474f85fe1d9470886530dca193c35f863b091a0bfc3b284c50ffe13dc27c84d90fca12c43a787d10216116c1d381588cef0bfc3b284c50ffe01ec03c86770bd21eb424684af0fca1d3c26c81c1191e05e432686dc8f5b19dc1f684c90faa15ac3fc87918a02383a33bc6ad0e4619dc356807900fa16ac3fc85010a4a07940fa82530f211ab63e282ff85fe1fc403d807f1c161b4435f84cb0fba110435687f9098a1ffc1f68d6f0bba1f942cd848f0a461b4e1a884568d5b1fc403f807b1c161b4c35684cb0fba01e426687d50ad6387a17fc7f1098a1ffc03d807f091a135470586d10daa1b3c36387310dba13dc0df8e290fba12bc3f2874f088a340c2e083170f5a0bfc19a4e2989aa123403f807b1c161b3c36e84f70da21b1c26287ff0882381471487e51c57171464d4e29891a16e423881410e9d10b61a38398870b37b422d437b86f6007c1c243ed8fa20fb421687dc9c4f0d041be4ded8d821c8a216c07b00fe10b46f64e2582161d3a216c7f10da21afc24f84c50ffe110422b835106b21fe4291859b0bb90fb603d807f00f21fc426487d5085a382c36986ad07de0fb42b583511b521fe2711c4d509ed388635e86e90a32164c22b4e1f86b60fc270ec07b00f238440bc4ded9bda1fc270dc5cd05e538661b88e17888e11aa3e2c76506261f1270ac5010ac5384e32887229c2307043a744c5898a12ac3a74e0f86e2148a262c4c50fe13836282802c898b16bc03d807f09aa37d42624e0b89aa1312704cc8f0e9d381e360871318e5381603d807f1bda1104701c6d11c031afc22c4dff8b5e31ca6fec70d08b2163c6394dfb8a0a140c0164df9855216226fbcd1d1beb37c43684df3837e0cd26f8c70d18e537be157831b061d37b622084c69bd701fc20886a29bd3020406c80be96730cfc1dc83969643013c04b4b1f963e067459c4b1f96422c7c0d28b609643068c0cf81a716412ce60d0819f167135860d780e71ac1379e318860e9bcb05d40464de3806e033411683ad00c9378628385629bbf031c1f3803d0121377602180969bb7040c0b24dd9836204da6ebc1a3059e049a0bfc0f7035205fc0b24dd583f20acc1624d93867e12146c94dd3819200f41f580908cf7090c0e7867a9ba30f240394dcf88de04ba16cc47b077a04ec16c8d8e9b9b11ec09d4d758a1e35d2171c0f505c5372e29683a10739372601480f901f60e7c6e3c5370a76169a171c48502710b6616c82e31b8b0d2c1a485a69b17012c6c5466d80fa09d4182866c8cbb19741034661859e198431b82049b87105c1cc4dc1877e01ca6dfc3bd073936f637c86d1098136ee15882c29b730f040374db788460e7a6dac1b7017d36ce01883a707d636c60318daf9a42023a6d6c1b9026d36ae00d806a9b5314042914da7881a186a6d2c27719c1368e14181bb1ac536860dd8c449abf06dc6af4d9f827200a41cb4d9d84da14bc2ba4c45852231126cdc423090a0e726ccc5010ad1365e31586129b2b18dc1044d5581ea35526c9c423072d13ae0dd84ea892333c431586350922018a6c8c3eb011d363e20b83969b1b105c21d4d8b81ba063c20180969b131a2c38d4d87867e0df26c2c2cd064d360e015837e9b03312c0fc4d7f88aa043a6bec33f073d35ee236852d073d351e678806489cb10942724d3f819a0ec462d4d3d85221882696c4350b1119ee135867b0469348e626851e99c7037420080988923043c248812899ab0d141a185a699a306843514caf80c232f46654c5b881a10ba393c7230dc213d2392c0e708751c7e0a38cca85ef173417842ef85de167c17b471d80ba316a38cc05d19a91c5e0628ce28e0709b4381470f832e3342383c2791a8d1c1603c8d228dff065c69e46fd832e34b237dc0791a7d019602c806480c30164030406780b2019a031c05900c501a602c80688a3b16ac28e451f8b56147a102c05d0409024603c8090846f01f411b423580fa08d20b0c07b02c1058e03d8162811b01e404643d380fe0f4a105c05d0415081e02e820684130174104412f80b604ba094c05b025104ae02d812a825b016c096412780b6049a1e8c07f07a10f5603f83d4811f01e4047445b8b5a116a22cc5ad08b108e603e823887af01fc1eb45d58b5217522ecc5a90bb1115e2d684568a3316ac28c451b8b56146a37cc70f0e091bc638786f08d8f1c3c36346878e1e1a1a31dc70f0c751bae38786ea8dc71c7c38e46ab8e3e1aaa339c71f0ce5193638f864c802f1c1c00b462b8e0e18aa351c717195d1a5e38b86a28d231a5c34846538d2e194a31fc6970c7d1b8637186e08dab1b8c36a46c18dc61b02357c6e30d5d194637186508de71bfc37946ad8dfe1ab2376c6ff0dd91a5634a86fc8def1a5437b46b98d2a1ae2350c6950d411b6636c86fa8deb1b6437a46598df2196234dc7190d35196e38c865a8bd71c9c2f547238e4a17aa38ec71d0bd51c6e38d85ea8e431c8c2f545f78e4217aa00bc5f7002d349606580591a49356602e8d58999703cc02d8cca82bf06540af4c958b8a3252633c08518cd0f6e04383da813b020404e40998102026211fc085047d306e0428c1a812f020404b40958102025204dc08101350596041816482d3020c0b44d798b861772624c347189130ce0238c32986f012461b4d259a4a01826bbc1ab1981) (ReplayFast.packedGroup 6 0x20c34481bf0e9a0642344c087010213e4266879d0f4e110434484568e9b042458c87a68baf09943a687a702ba05b405980ab0106175c39f474d84ca1cec3da85a906221ee42b686e30e16307c2f58691055e0c6c184815d0e991ee60438081010a020c6cc87db0fde13240ae87d301162b3a3dac73b062216a4043808509421d0c3da85b518e61c2c38486e3181615b42b38ad10ae217c23dace5f167e042c39f478f8aee160a3c6c6e30f131c2c2ec4783862216a43898723180e397a3abcb0b160605c4558468987d60f7c57645d7839207045a14265860209942eb86891cc61cee3c187b50eae0c4c2da85a90e761e24264878d0f0e05743c787ab8bd61a4467d478f810e02143c7473b8eae1eac252873a8f57381c39d810b0f551ed63c185b509961e242508c730e161af43da818b16091ed60408083032204243d5cac90f191e3e2b58d990f1d1dee04080851cd11d6e5668adb060a2be2344c5d71cc61e122ebc30104ca396405a80230d121e6410887710eb61ddc265870b0f721af43b885b5010e0204041877709421c4c37087410f7e11042eb8457021206440df832b099a13e43db83df07d62bcc56382cf15c51d6e3b687710b521d6c18a8d110eef16d46038c090baa12643da854b0f760e343e3476d810e02142b687559b321f0a344c6890e87021c0428d988d131a2404280870acd1a263fd8e59060209943a185a90ae22b2c3aa86890482008c00c81f9016a0844055808501061db40f387630f5601ac3f7815d14aa2d4a3b6c08517051d5618887550eda1dec157856d15ea0c340ae877695eb16a46c44ae58b520c6c3444acb8482008c00c81f9016a0844059832715962b442a8831b0ed92b4618d87aa95970204042808316fe2e645ab8ae50496087c5dd8755065e05c45b347fb9cb20c0413280230482021c0408019010a2c241948d990ace07e42bb8acb060a2b443bec7fb0ef6150c3be47fb8a9615443fd4ad195ea091c5c94acb8482008c00c81f9016a0844040808315861db43d5855103ce2d42561cac3048e2bfc5a74ac395862b2c1678ad095f302040418af915b52c2618082650e8602d40598b0915ad2d366f885f6961302cc05581c895af0c9c19b4acd810a2b3456b817102e62c2256bcacd01020214556816f15ad1d0e5a684cd0e852d3618885a90ade132c3a284a1169717dc5a0c70d1bfd2c160438019010a008c5824b3f8b52128439185f70d8237f23a2c5a90e8a1e846888c1e8e870c442d487430f3a307c38685f71653021c042856d1ca92c6e5bf8b29059e2dd258cc4a31593110422c4a5f887e125422c42659cb21f3452f82650ed205743fb426584ca0204042808315921e54131832f05820642132c2650f2a132c26687e10fae1fdc2d6844116322c6c084875309460b2422b85a306a20d6c29487fc9637110422c84a30ea52c662b783111bd9297e3d980b50046084452f8e630f290996040808504c9297e3bf8b191592020c57f8a5e959309040438019010a008c5644a5f8482021c00c80850046297c564cd9903f1297e3bf80ab0102006404280830ea601ac58c8ac9169e2c6c5a68a5f048a0ca4195814716812c66043808503ce36643fe4aff96960b3c58d4a55859e295410e8b1a95f32bfc1678af9163205d45614b3d8062018257fc08101062cf457f817515952c0639086ed0a312b36040808501062b3459f8175160139a60fa82649ccf021c0428e630eae0c446cc85670ec615c42b68e658e5217c2731c081010a0aa41314e559b321f4a582cd990ad207e42d182c895b702040418adb16092c362da8e6295b73954586817315b52d1634686848bf717ec3974b05960a2d12731c2d318e61c562ff87149cbf021c042856d1cbd398601880631a421bea72fcd990f55397625087a09cb717f422c45e18b8a178272cc021016604da37cc6f90e5d380670085f69caf37b422b4b05960a05d45684e5582de05c45594add82e62b72729c28703b6084a728ccbd024d117e72781d31a2a172c0fc84ff0a460cb415885a7058a0bcc22f818b1869393e1408c969233013c04c4357925e24841ab891883c307840f185a69c9b1b3c36e84f69c9701f413586229c9303cc63e4e4780fe103c3514e45845a2eb2721c279034e3382579c3df07d62bca720c0db04b2026271fc1b302c938f62db85f09c77039471cc1ad017d38de0728be5835e02fa5eecbdd074e2f9271ac425073938ce13f8e329a8309046a04e3384ae38c60ea823e9c5f0f8c1ef8ab49c5b2aec0a58aa29c5334142614e2581ce036455c4e1f8a7a086269dcd3b085d387637087229c23033c2048c7c9aff00fc6bf4e09810a0a2405f4df3851a0842314c3ab08aa18a40314cd781de03cc55246298c52043a63ec05b19ad1ffe02a802c8ff314243f8c5cb0b4d1f9613581cf048608d23eec0bd0162084c00e806e885b107421647d583160cd23e8c31b180e30342f947c585060c9a3b2cc0b0bdd131626c84c50eca1eb618b8df28ecb123c63e474f89fa146a356c43f091e1162262c43f098919de27b86518dc21cc2262c48f1a0611641f6c6bf0e5d0bfe154833882f71ab40bd86510e9d05ee33b87dd0b5a05ec356872282f719dc3ee85e902f61d3c32986e507da0bfc3b284c50ffe35bc3f284d9091e38223a7c2ff1c3a1d920bdc5e905fe))) (q (q (ReplayFast.packedGroup 6 0x3af636386d09d7707040bb4eb98ae2160a744c4d51d113ade14085829d6b012c06d8094969716a45a54eb38b92169a698c5cb1a613ac62b686e29d5f10fc51949439286174a750c5ef1d4213d2756c56b06b6395a755c49f06b2115a754c4411cad3a4e1ad8e208ddf3a4c3774ea789b217ba67fc4fd0b6233fa706c52b0a4a0de47064e998ae23a62752c5cb05e9395e2d68e569d4710d42c04ea188523a7e2b885809d3b10a42b885849d37013404e4e99852a161a357cc1504a50fc604587230d5e0fc274bc04d012d3a5606e8096982f305c2ec4e938d82116a73cc4151cf13a462478a369d1f136439d4e8d989a146a4a1c70b0d9e300a2a4c5550a92250a465c15d11953a2e2dc84df19d13a2626c8a2e9cbf16cc72f4e8781c601ba742c44d00590d3e1a783410a4537d62d784a11bea39fa739ce730e5d3a0e1b7874c9d0306c407e81649437135426c8a1a9cd3128c7344e7f88821cda73ec44f0b4d39ee26a8b2897bb2f7454546db98da1b6a73cc4210b0939de250845a9ceb0a9c1334c6398c61762300c60118e539ce3868d069ce306a405f4e6f85521612736c6e30e16341a735c70b0ba539a624f848f10b1399e24c886c9cbf12645a647d18b761f42336c19f0cd9044601f81108edb150c3b64b8581a22e123dac0790f69390e06a829c9b930174721466184f21982646c4251b911c0e0668702988b02046224b678626323201dc03b16cd1ece0d087b29b9f06946e74d918192364271dc2831c75379601c8de49b6703246d94d7381a235ca382c0310e09381e0ee8e0699bf102466f4c95836a32525c1c039170539760d581389c3f0a3c70f4dd981fa376237dc0c30df5307e2d48c1e820b06d40824c1b850e306a72cc427051602fa72ac42308ea2ce2724c48f08ad389e2a381e70ada1d3a70ec281042d044622a81109c0f0b5c10a4dfd83a608526f8cd2100c937b62808524968f051c5854add884e06ec27347a183a21e82569cad315ba2d1a6eec5cd0b960e6a6ccc35b06b2245a082c1051821311606b8c449b2f18dc0964d8981ae37726a3c1d503f134c62d38cd50a17142c01647658b5e1d92688c33f1b1d337e19e83df07a1010602083a50a2a0d8264ac41f09cd303607e8cb09813007c1cb4bc18ad614623b6c5b109fa1db42ea4b8582ea2e125ddc181012d2e662208456972717bc6068c72971b1af422b4ad382ea05bc5694b85849602325c1c175018a023a5bfc5cd05f12bd601c80c515e92dd616786fc96cf092c04845fd8bfa17625abc5b318e52d4e0c581c896a30334110826d0d4631f4301800300c12d3e0e8871c967f09cc66f4b298c02341a54dccf5040d293654d83e714991d962e987650e112a0627f852494f72a0453d471780f61c5a58dc4fd0a312c2e13c8d489613132425d4af582ea2bd2581c631024d2bfe2d785ee95f306747244af5811e365c0874af3806e018c578c36115c71a6c3024adb887e115a53fc21b043a29fa568cd3105312b3634d835e94b32a2c0a48a589597082c31b812e958f051c5b64ac38eca1b6a540c21b15011fee3fd85c094ab088410e8b848ff71b0c36d47e3803a08423edc26d0e391f660e6827b040d1f5e6a386b48f0b010c3c243c780920f1a3e9c01f004a00ac225846a8f8f1a7435347c3989e0e623ddc42507311ee61a083da8f6b09c40638ce08f6712fc0b147a7833a03cc09747a184e6082a3ccc101090204fa3c5c1a3025d1e1606b806e8ce308d433887838d2a15d23bfc139004202fa3bbc213004602fa3b6c70b0dd214623afc4470ebb17342d34755808a01c228fc1ad1c11114e2c984530a3d1d3627f85228e93149429180551c4d1d1615a811505911cde26a84c08cbb0da41ba802c8baf398c12442658cba0192124c2650bae1cdc3e685a90f321e143b68087010a1dc43bb870b0dc609242a88754849302040428bc104922bc239bc2650e6d175e2eb874904ca1d1426487f70f2a1d3426587688e9b1f5c04080830116057456747458bae1d243a687950e8a396405a80b3010e020400c80850046020c26687f70ed205746cc87fd03f20c9c108877f03ce2b0c58d47598a4a168c161474d84ca175c3a48087010a36643bf87d70fc21e54012801900461ff41c181f906b6079c5c6474984ca1d6c3c187a10eb2132c3c587d906221d343a4875d08821f8a3a4c4a30e911d762d6808101061cec39181bf0d82064408484588eb31e843c182650eb232543ae875e8eb31e0c13287590ebe1d6e2e285de8eb31d643a28e59016a02cc05580210032072408e83270eb51d7605b80b301061f8c271875c8f4309943c187a10bbd1c0627e85ab0e011e862e284d50fc51e762e185de8f0711b43a28265016e02d405984e3064e136418d8bd28ec7048c599475d82ba2d7a3acc0b5004608423a2c5d704ca1cdc3d9473f8b4a0b1239dce1d09ed1cde2ef8689810e02142cd85688baf1cec13285d70d121cfc18885a9010e02142658737183e1c2c371856d1b321d8a39fc2650d121cfc188874509421d623a2c087010a1d142b68d990fb51d6618885a9180e1c2c371874d8ade1334594473f84ca1a243ae84a10f061b8436085b50b521d7404380810ec2133c220845706a2101421484f9037e0cd418b8e668d130c442d48e5f0eb2132c72e87a10e461b04370873f0102) (ReplayFast.packedGroup 6 0xa7230cc6a10c3137460718dd0919313544644f9983b60a1c1084f3b81fa3cea7cbca29094229027cac41d068e0e7a7c9cd691ebf0ac417d805105891bde29787d90cce1bdc2ab4ee18826103427a4e9f81ea04ea643c1b702792d060668ad100c925c6204842e92cf12645a047878216116a2aac78711da3a7c6438f5f12ea15442aa897112ce2a043a681f706a20da41b88f1912d60b140848829094a3b8422d4f5f990e1e7474f4c879d3e23b4643894d060225d42a8855512e2259c3a6837106a225ac41484a5183e1c2c35e8b9912dd3a7e4768c87129a25cc2a5854d0a8e25d44b38971060235bc4b685df0bca166c24684b30a4625ac41484d9078610fc0918e9f1df1321e6438c8912e9321e476854b0aa225cc4b88a810b9623b47c9896d190e25d42a8855512e2259c3a6835106e23d7c4b54f9391da0ac43c38c8912ea15444b884ff1db5396e21f84931cb53e4608c8c828df31be42f94f8f8b4a167c2454f8d895612844154f8b92fa128c4194f898a0e15027c3ce790af2158a7c2c5711cdd3e0e14483269f030bec6414f7f86261b8a7bec5a9062639b27bdc2fb1b753de602a8ae68d1f1a3c2614f5f89263d7c6ff45fb8b7617ec63c4e0781aa10ba30fc0590c3d190e01980f102de032c0b0864300c501061ef804093e3381c1cf89f100560b8410a4f77810a0a1c05f4f75876e364a6d8c3ab07ce36c20f1c23f03c6158a314c0330c513dce0ce81289ee3007c1ed4f6f8a0215927b6c0cd00c93dae30480629ed316e42fd8d02958f2ccc5638a8c9ecf0f342b14d1d82ba34727b2c2af05a133ce06581c319e6018a626cc4d17813d8e06780d302ad3d8615485829ebf1c2c56dc6bd15b53d761b8874c9eb714f47884b8580722e12721c2711c853d5e0a08f56988b06ec622403b818e00ea6f2c0c51bc93d6607a8e5c892305142484cd380b6334a7abc1971e713d561d3803700c53d4e331860900c200141034af980f62be2758c5ab1d61194627a86510be53d46022806e9e9f039c67c4f4d850a38da73ac4d518f1024e0498e749e973cbc2454f499e2a3c8a794c57d0b0d035e06b80989dff140c1b685228c87190c3024ed58b5e3bfa764c4d51d9139f60d68190977b173476a4b8183ee3ca23fcc2b10ff12bf62bb856495d3172473e4ae7810e2bf256fcadf177a2ba41238b8695bf2b7c121824b15cd2b7e56f824517013c067808c489e8f3c041cb4f4584fe0a142b24f438a022a042bb8f419c66159279fc27f047d3cf602480709dbb02b476e4f3b836204e23a4c4cb0e91364601e8d908e9337b40fa8ded099a14043a48f2c95fb0d040164a5b8b461492529ca5b161e294c0a38afc9e7303bc0944f378552099a79ac291064d2c96250884894b7299452d814d164929960a0814314c93cce17a82f1036e04e276dc75d1e463b6a734c5f318f239a2271c0ad09c512f63468599097a0c2277fc5b91dfd3cc614682129e5f108c1cc478d8b521e32796c5011c2a15a40ea8f208ebb0ac43ae4ef59b861eec2c34eaf9dea3abc5134997932e12844ce4f178b123c5c2c14f2998423c647944f2b8b963c542d34f2982260b12793c56f04a929f619f8f1894ab29f45358a5516f13c9617a81010b4d3c8e2e68e7c9e4315a478fc57b047d3c7629285a30a0614141648f1b822600b278cc2b3056a00b278ac2b71e29338e0278ce29e1f02ec1cc4a7d9e1e29f278bc41b08753c5615c802c9e27106421d4f11851e084a42bc4a10956215a607c5af181d3b7e5e18bf3060a2d8a5c9c5af17252d4602e8b509d931364519449f9d923b7c24f4f0f844e086c5394f0d82320b2a5e4ca8f179208845d64e3d8b9a113c15c85a696ff2b7427384e103722dfa2fac5f51c7a135451f4e698b6e2702436ce6910d93c2e26c84d5126929f65cd8a5514f93c26343872e9e0f03e407d85a69def16bc77b4f039e062e6c1128a7c9e0b13341ed466d83a219b2781c223045a29ca739ce7315fd3c062e485409dff16dc51c4efd867e0e6a634c4df18d13bee2e5854098d311146344ed39da61c6a77cc5b90d9217ba77bc5b90b7626d24f7c6a50d650d661ad835913dd3bd6220844514413bce24c84ab10ed397e2d48e5e8a1717242d385098a12142a778c05506fe3bbe01581f88d931b242384eed8b2e130a775c6bd1d4118062d78600982f305c28d4b419a062d043974df7893237da774c0551b0131ee63d86ba9cb7396c2ec4ebd888a3af42614e298b72111426f8e290be53b9e0a084708cef19dc2f94ee589fa1662601c49b1c9a300a771c58f09852b0e56184f690eb135426c88748a6708042994ebd9d7a11c275fc44509a23afc68e49f19b8a0e7a436c86d13e2126c42b4c0f981e31ca770c6c10e2637fa76fc4a913e937de2d98df69dbb02ec21d4edb889a30823fdc7fb09e93b6675e8c029daf050427b4b2d84022cb2750c6dd0e5a3a8276ac44d0b4d3b4e63684c290db125c254886c9da3045c0fb82c89d9f177c2f285c509693a862dc84d91d413b3622284d10b8135363718d4c9d9713fc2934c6598ca31ca3f8c4ff0fe134362208d0c9d93128c24f4ec78b6a16c44d6449f90be127c4394b4d8b522d3242cc4ab0932129c42c44e38162138a708c07f1c213b162a08ec3884a0e5a3b2c4d909321d92760c4d9191d3afe36886c70b81)) (q (ReplayFast.packedGroup 6 0x2a9c0718ab90ac30f048104483820a06ec8188ab71892120c608856118e140c621181bb1c12030402d807f0812189435484f31576395455a8e2f07a70cf41e941cf88da038c1df8417039e40c4331c52f157d073e32f86630cb631440968129059e000c66b8ab30106359c0d98e09155202fc5568283039e2aba818c7d91ace2aa23b4c011040d086e1df80e300de011c554821b0ed22aba817c0e1017d05960b68164a05b01f413a8ce0a057027c05284090816103455b8abd1582021c7ca8b7d1fee2aba814c41b09d130961a38c248fff33543ff50279f420184554802f03a600dc0168cd51569409655882df1545408e0dc8138a04313cc55d501f83a60774164425f955a2aa4557825f0486407a80cc01d0056077c0ee901901be038c80e501f845223ca80ecabb1572406e2798aa6a0330f045b58397016201ba80bc0cf00c940565579013865e2ac2656c2431959404616f8ab0a01f3274554500d87423122338c2770ce1402e16d8ab0a0130eec03a4b4f80fa2d3a803c223157d4016068819b1ffd400e07190019b421e0e05b8abe82d705ac5568783167d05ae21181bb1c12037c553819702d62a8a7ffc52f044609b47fe800f040e1e0e3c186669ffb09b402e871d1956072c0e8824118ce2ab2701c52f04ca380a7fcc0a5157230c41ee842f1b3a1b6435b4c0d981a2ac23cccab90a5a09b413280b700be0a546a9840d08162b0455e8ff7154e03ac6d08ab316ea2a8c0dc84850f323122132c001001e09927fbc52d035e108c29e8aab157e09b411180b70afa358405f8ab901be291c1d98ffb156e3fe47fb4ffb80fe10246a9479987120e3405b82230a6e14b43cc82cd1f6233243018065005e04e40808f2a9ff30e342118c409fef108c0d78abf016e15f405f80df148e14f4555822304da3edc62484851a923fd6559832b15611e6609f879901fe371a6a4caa31c5a35227f9c22715513e361958ab29c372afc10f8c5d155133161cb8857890a07a62f68abc839f073c0f4449f893e129c42b42eb8a7a1094175839f1f2a3312175c2eb0a7a10942168399198b0d2c2b442eb9c3602cc1c38cc505b60bac2278f8d005a074c6dd4ff18586320c7f5c051023917d62f885af0be90bae1758cc49fcb20c47ddc56f10cd20a62b5882885d7386c17282eb1fd6169a567c4471f751d5e567875696d711e423985a6964711f42418c9294c72dac531814b1645386e70d8f8d803a3d6a70dc28f0a7a3f947ca8e1b042d2bee0a5815102a62bea70dc34701663c6409a82fb1c3533b60658cec9f173e347c54fef8912169a7f6c1350b9a122a58acfed162a0f9c55c4fed87d60f7c55b4feb83be3d6a7f4c30504711f5e06787d71d653f9e0a3812c9fcb3d6c0ef85689fc710947ad853d00560e7a7a2c01f07310e0e02a83829cc3030c73046a58d4a10ba359c3df1d661a9635986a507a53ace1ef89709c0709ec1128d52979306cc083466f8cde10ba5c8c2750c352dde2e185771f1129ae5358b91175a08745474a6b96ee089410f8a6a96ef2de41158a7295a73874538cf9915f929be7818bc882cf06d40b34a6981ba100c78941e383c6159a533c72515ad1fde2208e0309811f3653787f716ee1f3453787f716ee29a23fbca6f045208ac10f8a708f9b088c53347c39e8a1e562bd85828efb0c042f2476981c201ca3a9c4471d651b0621f849308b102de3a1808515fa02da0b8cad302e102de3be87c30fee1f0c05b87690ea61f34731879504920c447c0810902321f842d68b190d821d0c3ca87fd0ada1c8a05bc7c30ea602dc05980ab010605b40e081c909ce13545a4815d0f991f0e05b8025004200640118fe10f8635bc1cf4fe186021e727efc14316252dde112822d04562dda7eec081010a098a7edc44509853f66554851515693f5e04380850ad13f5617d85d69fa7167c1614fd1862a1b8a7e7cc5d067132d607781a50251146665a85189f9b18445c14fcb8c0601827e4c40116413f1e0d18f389f8b033c7aa4fc3895621c27e0c4390b113d3e2be8f4e9f7f15f42c1461781aa185a7dec5cb05f13eee24584ad0f7539962dd831b06263992299c5bf0a652cd65d68b35059e2f527dcc28d193e08440ee82c29f6f11d46244f6585e20bd40db8f250ebe04e2710ce211cd5360e00e8d82813b012c04e4f4d9a2a342c7a4c2b305852e7e06f81c897133d240164b7d884e3d3238ac31b0b6a152c53d87151a0d29ee1008f6494df2df453d8a6e96fb2df4110821d17112df65be8227173d3ece066822d1f352b467d0822715a12bfe26a8afe8d9316e436485f2968710fc2dc8d0309b2123c36447c7867a0f4c3e3836081af010c06b430786360abc1834afd8a0e2bf2567cfb316862b3a7dac5771bc13ece0ba8ace892b28e4443849514593ec613c820896b301f403d8b5895e300dc19e83e715e23b8e0618064961f105c1ce4b0789aa302c6368ee30bdd2b6600f806e82e32aec5838171161d2b3e56c816f159d2d0e0b98b429f5f0b0419c4fa1806a3e827d6c22d00d1296652c8153028e2cc27d5c2211ea53ea610b821305c2324a7d3c03101193e96079812883c3078411f4fa3883e1ee214bc24504d60a5a7d0c22700c13e7e1db8d109f3b00c40314e43855e0c22654c1b90279185e1388ca91c8508de0e78247046e185c6f24f9b84d6) (ReplayFast.packedGroup 6 0x291c16c8b468143082455c806d08122adc2058abd01422aec1e08fb68143082455c806d08162af40d7901a80db082455c806d154e1a541048ab9040607fc23e8a4700da2a9c05087db154502861758aab00ba082455c82030142064c13c8ce119ea0b3c81f820b08da00446048cd30363052455d40a184122ae410182eb155602ec03f807b01422adc5528347036206cc0da8aa315662af481f846d08de0e5c1e08aba88fb01b455382091572080c1758aab157e08945a38dce80db082455c820303fe0bac555819300da06a40d68a47154a2acc03d82791aa60b661128abe8407033c069905a83ff14b41048ab903fe291c3f18aa70ac202ec0568ad9073107fe296820915720bac555805d032602ec0ff8f73073210b419f8ab700fe38bc30d41ff85d62aac13c820303fe2acc38e82d908f93dce1758aab1f962aec8278abf044a3dcc0008fe89f970bac555819307722afc55a822520ca00dc560861f00fa01fc82f8aac9a9713c455347db8372373a34acab30376373a104c209148e0efc1048a470cc302b40394209957e0bac55582250412032c55381ab035206b45518aa515660b3c34a8fcb0cc218e4628800519661824824852d1f611a5610480cd155e412c2bf8ac085b332f4034420985d62aac1128b47157a08240c99063156e01fc83386952096413c560871d1566372467a87db154611ec761802905b22ac23edc279059e1c64102852d0022352c71a471d835a06dc553814715451a568318ab700fe0bac5558225168e2af410481930d2a2b048348cbf1a6e018455a8aa9000a30b4296871d0fb609cc829506985d62aac02e81930c0634f47234f7385d62aac1128b47157a0ed47b95067a0c62adc03f82eb155608945a38abd04120e841de8abb209e3dce034860319e218c46e48ab3036e06cc5518aa508de335c7b9506385d62aac11282090326418c1d083bd076e2ad401b906515823fa469ec26d1a793fa682782eb155601740c98ccf00f62a940d881b31fd14196112827b1c05418e1a382eb1556089405d842d18a614b48318ab5006e0eb4032860319922cfc55690618a0e157c2a0420985d62aac112809f168e2af42078ab704120e841d6906484134184560809f168e2af41048603081e2adc0348065209e00dc1de9065956a418e1f98edc968f0bac5558193037206ec0d78aa3168e2aca830c09f014e0bac55581930826413455e81b903763fa66a48ab28413332431880a705d62aac7f4852d167e081c1048aad0022418455182cf156606b40dd8aa7157a1bfc207846d08de2adc62483bd157541860dc8abd081e417e2af8ab69fd318c4335809f05d62aac0c9905f15663fa455e81b9035e2a8c5a3cb47154d417e0d681b7036606ec5538aa319ae2af437f840f08da3e5455b4fe9813e029c1758aab0326103c55b842d077a35240d88aa50abe2ab40e88fe8a0bb0344066905b954e1f8c523505984e20a72824c06100ce033c1d68ab9203f30b455a4fcb835606a45518ccb154911f60d681b703662a9c7e58aa285d7412417580b9203e084c2e5853915622b0416d82d71566169c2f68abd08fa138282bd00b15650bae1758f5aa0ab0ecc067840b0c3d414e5578e331559302605d80ad0782302403742eb83b60baa828caa904562afa827cabb1c5a054c0d58aa6a097412c0a38aa3036e2acc0dc81e8a09b104c2068411157a2ae455b83bd1f6d412e55381ad156606bc0f450498172407c1084fcb8e3e2a92387c70f1b3b3e6403e8aac9a7b15fc557469580b209ec297871d0d4600147e54667816e02fc7048269051a0a0c5568aab155e074469e82070cce1a546ce504784f608942118417083a2af455c8ab70766033c26e8ffaa08b033c30f5043884a0e7a0eec277158209ac557853d03b94106137827d155e2b04074841b1a9d40767cc8aaca0270f0480e4dcf89e22af26cac0e51ad50f4e20483d28fc72afc03680df0fc62af40d780b7084602fc1478d4f00e60efc2c347e39b2a1f8a615c3bf15b230aa6cac06d203e3d6a3f1cac100da1f8c37bc5ed156501b65558abf01be01b45608d95155e3174039806b15520e84024821f0ded365655f822301be01cc6b283a1077630e655486f79fb21bda036caab157e037c809806d00e635941dd8fd90a56097a3f1cab1051a0b6c3f18c38998b3654096451f87420eb41cc833f156901b621280df010a147c1458ab3017e35ac13c81af03522a8c55e8aa5059e335c0368639196633140e68205043e2afa036c7a71b9e11b455d83c100da007c7614d3d816e14bc69e8ac0998b359455446d9851e2b0405e80b90bda077a06acac1081a03542968269017a11b41c68cc51546016c0d1903f15560a1c5568e4b0aeb1b642ba503f8346016c1678acb19c21cac67a801104152b2e006800f159533161c98cc4a07b065c0cc8aa305d22aca0eec0c101c2291c0728aa7207a2aac05781dd0425077e2748abc83bb03040708a4701d22ae40728aa7207a2aac0ee81df005602c41cf8b6b204140f60a38197043a2c2c81dcab106522aca81cc14715a304dc551424384d6090c5685037852a10a40df8c7101d540d62428abca0670e840608ab91c4a038c1de8aa7148e2aec55f81531f590b960dd8f82820b04140dd828905ca0c9a818c32915610b9672985cb05ca14e42d34c7181be)))) (q (q (ReplayFast.packedGroup 6 0x67c11c8ac1050a0a44145828f155e2acc5568aab20ba0c1402e8b4719f22af42ad8ab70f66103c663423985da14fc557827f05022ab455582390cbe30cc2968b3f1c360b645234c3385da14fc55780fd05062acc07f80bd00520e7c62f81e8847303f455282ed0a7e2abc1418ab304fe2ab41828281155607441398ce5047114fe17680bd020203fc01480270a7e2aac29c839f02660852606c22d157d14fe803905d033e0bb407e8aa500f609cc29f8abd0826303452386630fc62a9c02e905d0c4617e45a78aad051235cc5594c0d833e0bb405e806d0aae0e846cf8abf08f62c561da8aba8aaf419455f453fa0ba09cc014801b004e14fc2068411181a2ae455b852d090a363c7ba8c2507422ad45238abf1bc630e430585f90dea0a646a085568a7f017482e819f01fa2a9403d82730c4617e429f8ab3162a291c3f18d73154d2c560cf80fd154a01ec13982ed017a00a4242839f072e14b41d08d528a7f41747ff8abe833f0bb405e80af01fa2a9401080a5034206540cf8abd154e2acc6d087e31c760a345608a47155e1226555822100da0dfe3338abe85db03f45528029004201b429f8aab06fe02fc06082ed158230cc55b8cc5154e039c6ca8aaf0912068455e8485072e0e847fc8abe89130084036837f017e33145538e2505da2b046ca8aaf081a2c540608489156614fc55580fd154a01ec6928ffc998b0bb4560802100da0dfc05f8029198a104c2068abd1572121421c8d8e9a4b0bb4560853f0cc62aaa662c0fd154a065429f8aab05da2b04331853f155603f4552807b04e60084036837f017e030458a8489198a2aca619c06d09122acc6198133064d30ce1768ac108222c54010806d06fe02fc0608489156614fc55580fd154a09cc014839f0a5a34940ef42ed80da1224559810101fe00a417685a7064e04cc61942ed80da12241768ab29a4b01ec0d08cc59b0a1c62619c50720852c56010837f0a7e19fe55583d78cda2afa176c2ed064d0dfe29f8aab07ae122455980fd154a108c20e8425157a06841bf43d784060f5620b8ab886ff2adc203807b04e6017431286a919c233c470a837f097e108c55e437f880e00a400d83d707aa0cf41ee8ab506fe0e841dd83b9148e2afc58a822500d11226619810101fe371c244466d80da088c1128aaf205e291a244c029186633e46198cc501fa2a9429f8aab005203fc0808d250cfe191c0768abd0cda2adc3d98305155a15742d38489208519b6552805d0abe19b45564d2599f22af42078ab70ab7410c2ad8fee99f31214821467f9866331407e8aa5033e14fc555805d00f6040407f82730052008403686090152101c05f8cf9157a19fc2048ab7090a371c7ca467f805203fc0808c330c1203f4552819f00f609cc29f8aab00ba3314054802100da101c05f8cf9157a19fc55c8d6301c62abc6ae8a4699f3102c55c80e91b8e1eec8198aae998b008403680c1040602fc20d8ab898672b045a3885703d200a46db4c0d81fe03f42098411157a2adc62f8f94968f01b45a385c90b9604f25a3c10101fe141c2d3453fa0222d1a29cc5390a7e169a604c029004e387c29e855b05723c8c8214b47804e0842139c27304d2009c1088273168e2b0413e9056968f09cc1348027054f14f41094273955609b4557806d004209a45a38279156602fc1398aad004e0a9c6334b4795562d1c55c826d155e09e4559827b1582109c55e832d1a952d1e13d8d3d15812c5655d815315622b661958aa690ab06940d081a715462a946068ab28fb701b409c45758a5e411a10ec02700da2b4420682030a5a016c3ed821d1556076c556807d04ee15d4311421d8fb6080c0e5802300da09ec42a807d00fe2ab455b827f03aa1074554902f017e291c072821d154e081c0a38cc90c0634da42ac27b00b6103410181cb19c233d410582cf20751f6e01181a5032e068c55e8aa71566108c71d471d881a104455c8d43156d1a560a3819701da000c66b81651a4919860d18cf100b6080c8168aad0c0600343518279155614f4729461b8346016c101814708fa186c3018cf10c623f9c093846d001a0bac7f18ac08c37080c241c0a100c511f60d1805b040600040018035024e2aa431a8e4f0a7a2b04175c40d04fa338212fc2211ed90736212806d050a1e0c817404184da0734103865f0d36373c21284751f6e39541cb8ab7156a0cec0208abe846b0a1467c421b8196054c03141ff84ee08d20e7cabf039e0d1c19f8ab503fe2ae42028b15074a21520ffc1cf01c62b620e7c4230fc62a9c797839708ea2aec0e78aab09e607fc55c420980da09a413882ea83ff2afc05b806d01c630a46b38f771a9e3b2c7ec825e839f2afc10d81cf1572108c3f18aa700da02dc0ff820904d209b4175d02f155d0826797852d08460e5c23684851546065c1048ab304062d3c57c8aad09062a9210dc1cf15721f8c5538423072e1214551819708da3cbc296806d014e10345608abf03fe082455982911b0a3312104c2cf1b2e3ec20ffc21f04462aa46198aae839f1f8c5538423072e1214551819708da3cbc296806d01c6073c5609003157e2acc05b82cf017e04b41458639155a32cc3d041cf8fc62a9c55181970436073a036c1ff148e01b41d0866083ff01b41048ab901430ecc55f406d84122ae410182eb155601b42058abd0142) (q (ReplayFast.packedGroup 6 0x41620efc0e90469073e3c1806d039e0a146b141cf954e291c55781df15562a9c52381cf080e01b4274853d1646084a0efc1cf00da1bf45ba82cd064e2aca0e7c28f05222aac5ba8ab28257107c6204101a0160842010c12b02022a8c0e78aab059e2acc5588021032e2b62010c101154604ac0e78aab15620b3c559802103630ca4557402184e606c4105852d0042291c1108101154604ac1678ab320ba3ff414e800f153619f20e7c021148e06c409582cd02022a8c02d80271a2a3e641088abf155e2ab4146905d045a2acc0d18e4b0bf23e6a010c20b02560b340808aa3004e008455982cf1556073c108838d0db100860e7810115461f8c55381970362082c010806d07160efc6388ab9157e02fc101829105060a345608aaf1ffe2aaa0e7c01b00e106c60808aa30036077c523827f156606c40e7427f841604ac166810115460b3c5388aaa839f077c5238407041601b40e782199c122bf20e7cc7101c6073c55c840b157906c60d8807083bf04ac16681011546009c10c81df1c5a051c8268ab1154e2b0470f827e8433101c09582cd0042009c0368219015e2afc1168225155e353c5554219842218da0efc1df013e0294203820b0a5a0404551827301da00a403483a1072e11b40948c511ea62aac29e8ac1157e413458a41df80be0294203812b02022a8c07686030c623324094846d03be2ae4204902b156e0a9c5558abf059e089410c8ab315620ca407541df8052101c07680a502022a8c3018631025211b41cb806d077a2aec23781de8433082c296812b02022a8c03682cf167e2acc7048aac8417040455180ed0052082c1cf839908da0b9455c83bd077e291c7168219014a027c0948cbd0f410866014820b07320b9455c83bf148e0edc55a8037077a04047168abf07420e7c2368aa301da00840368557157a0694094821918a203040668609017e2abc0338281044a2aaa2abc2e51572082c0958101154600840368557155e368c0748ab31a9e0b3c55545578052082c1cc82e515720efc5238abf02022a8c010806d20ba08b410c819703462a9c5598e251b42199c56042e58052082c1cc839f02560b340808aa30042155c55e84750ab6291c7168639032e068c5538ab31c762abc1728aad148e080c1d08abf1f5a182c2fc8fb28c7300a4105839f0aae2af423a81010ab6291c716820307320e842368aa304e603b409482191c22314455b8609054e01a431bc2d91555156e014820b073e155c55e847515761f8c80d45578406040455181a50816086452387e31a950866014820b07320e841cf846d02022a8c13980ed043204a463e8c5100023daa10cc12b059a0404551814715622a9c10c827f95560b3c7c64219804e0852105c12b059a0404551827301da006c01380bd0162101c211841d082e109410c8abd156e2ae45608aab034a01fc10182cf15662ac41058c7d04fe01bc1958a47028e2a9a13fcaa3074206c42ab8a468417105c55c820302022a8c02d840708462af40d28273083a2adc03f86a30c0604ac014846d024611bc1cd8abb07720f0455a8f55148d04ae0958423157a04045518407034a105c55c820301da09cc20e8ab700fe1364395412b8036156c1058ab902563a1c523412b84fe2abc1058ab90052156c1cb844f08da0e640808aa301da01b40958475157a06940978c510c6e051c5538e25087613340e44637a0ba14b40808aa304e63eac55585390a7a040c5608aa508262be2095c27f155e4174014855b072e113c62981011576122c716812b18a2182455f83b51f5909fe1058ab90052156c1cc806d01d2355c57e420b8052156c1cc852d072e04045518273040618dc55e847515762b2c523866d025638b41d88aaf0c72314413f8cb30c122aac031800504152b2e3f181cf02922a9a336c0290ab60e5c31b8abd08ea2aec080812b18a238b41d886090f6518de10180290ab60e642968397089e11b40808aa304e603b40d2840b0e5601ec5658aa51556040c29c455b82020e842ad8c510c1219b45238637155609fc55787b31c5a0ee40cfc19f15691ece82e8fad157d1e861de83b71c5a2afc65f8ab4854f10346048ac084ff009c036827f05020a9a31bc66d148e156c62886090c7232cc1d082730cbe18dc557809f04fd19b63f183bf202518de1d0827305b218dc032465f8442097c31bc0050409156e0808aa30ab606940cb8abd154e1f8c523812b0c6d0dfe1bf8ac08257040455180ed08da11d4716812a8c6f01b4274455b8c6e2acc1d08101154609cc0768029004204bc093846d03620e7c523852d1c5a051c1de8aa715722afc71d82032056156a31bc3a102022a8c13980ed0052068c3c5812708da0e7c29681b1148e38b40a383bd154e2ae455f902b040609fc2adc2ed1556120e29e858685db0894132871883631f8c1e081b1154d09fe0808aa300b609cc076802909060a14140828304fe2b045558ab3155a068c03e82ed19c2080c55c855b077a2afc29787a119660efc31c8a471c5a375a2adc397073211b4296878b0c6e1e82241c101154609cc076802100da02fc6a2902f0182039455c8a47154e051c0cb812719a63144000860909050a9e38e82a7158114fe0728aa7157e051c336866485db18d467a812f1af61e8211cca47033f378c55f410184e603b401480fd01fe0404552807b05da) (ReplayFast.packedGroup 6 0x8641de838d053a04fc2e59060843302d40378ac104162acc0178aab04da0104523822120ba3124236903f154611ec2428abb157a069c55f83b51c05082e20b802f0082291c03780b5091100be03780b5155609b40208a47044241740368407005e082c14e8e2d15663824556821d157208a410c8ac1185a2ad401b80610c062afc664852f167d087610e8abd00de02d4555826d20ba01045238221005e082c14e8ab3081a10245608ab7010e368210cc06d080e01bc05a8aab04da41740208a47044200bc105829d04322aca114c21d157a01bc05a8aab04da41740208a47044200bc105829d20022aca10ec06f016a2aac136905d0082291c110802f04160a74559806d0816104c2078ab915822adc1488cd8841701b48268ac104162af4205840f15722adc1de8cd90afa10b2105d04d158200bc55180a500de41740208e5508ea2ad41058ab9077a073c7fb8e348417010452380a500de02d45558409074e2adc1538f94805f0104523806f016a2aac110802100da04dc09c82cd090211ec2428abb157a102c209840f15722b0455b8abf0f060d1c66c83b505162ab46ac8cc90c06097c6f1802f156a3c546988c2c82430b34010806d02422b4205ac21d050e2ab4037905d0082291c55f822d016a19ec55440b5957e074c0378041148e087405e80b50042082c6f18ab500aa0cfc016421d843a2ae403684170f0602fa10ec06f052a2afc274806f08520a54241406f955e01bc55f420395660b3c56841e9806e0e9c3eb41cd85b62a9a0e5d039154d05ae05f8025073101be0208a47016e05ac296806f1556155c1408041148e080c1ea406f82d602dc036852f00de2b020b5c0b70082291c036816b039608941158aab15522ac46a78ccd15662b0421181e8839705ac56080b70082291c03681cd155609ec0e58d57017e2ab411a828300fa2cfc5598cf51992180c10e806904e62a8c71681a3059e4134176421d8082291c1d683b5156a2aec72a904d1b922af20e6c1cd02d62b0405b806d1a9e0a0405b802100da35142118391072a0e2c55c8abd045200bc627820d043908a60208a47050202dc0368d4515720ecc80b860b0dea15642e884ed09722aea0e6c0b70082291c03681cd15560a046a28203157108266498212839b05ac56080b7008201b40e58d57017e2ab411a8283167e2acc66486030082291c28f8041148e01a4032803704e62ad4716833f07720e620e5c0410aea291a0b5c0b700da01be1428620808301bc560816b0082072c55590191e21072e55f806f1582073455781cb155208a410486b70bf2417469c41cb839605aa104c041157e01bc56081cd155e05ac0718ab920ba10941048c7107310a3e81a8aa284130cfc1a38ab5156e0e94759404184122ab40378ac1039a2abc55f853d1556088c29d852d02d6038c55c80b70fc62a9c010903715620a3c554804120410a3e02381d5005a0aec6e2420980de2b040e68aaf157e14f4555822304da14b40b5905d167e33d433e8cad1552072e0238c7100e105ae0378ac1039a2abc2128abf016e1f8c553806d017e09a4147828b05222aac5568ab3044607440b5852d040e33d433e8d7282d71f8c553806f15820a44559819905162ab403e81cd155e2afc1478aab04460174134905d03962ae46b9867d0cf233d43518d590812102c1678ab7157a2a8c1a38cf880df2afc0b5852f155614b403780af2032084a037cabf02d614b40e58ab90a5e2aac3f18aa70ac201bc3ee8f448397038c615416b82d61f8c5538423157a105c2788ab882d72afc05b802102d6072c557822304522aac5548ab1008e074c016834906960aec29c85a7042a17344f841cb82d62afc05b806d01c2353c70d8aaa82d72afc05b806d02d62aac0e58aaf01c2353a0e5ce9901c637020b5c16b157a1bdc2098abf016e1f8c553806d200a2abc141902e82d72afc05b82090fc62a9c0e580a503320654559816b1549072e55f80b704121f8c5538321155e41740e58d730c362acc5518fff081a413455c8abb077e2b2a0e5c05d157e02dc010867d0cf233d46f582070fb22adc0e58aa9068e011c0164321957e02dc03680e11aae40bc556828315660c84167827315450c86010806d064218de6088aa48c371f8c55380211ae62acc6588ab08ab700843ed44e9955e417410981d303b62aa455682290cf5080e0968abd1c9e2aa401a8203083a2adc55f83b304561f5c55a833f09da2aec1dc839b08e63ea4558420389d201b43bb412d80da108c096828109d21dda096c55b15760ec42118aaf04060e7c236848516462a8c71687b30c0618c410a8213059a0a3409681a31565080e2ad8abb0762080c19d833f068e2ad455b84090d65156e2118e55014211d455a839f1f2a00dc0128ab7157e155c557822d0fad155e03684e91a9d0b7e2ab903d059a2abc82e802100da402c2ad8ab105be0b8416b8aa3204e1a54728455b95662ab40418aa5060a1dc22abc147204913a670e80e5154e03a455c82db95620b3416f82db1546186c55942e5844209b482e802100da33c467a80690cbe38b41668136854f10a4110826d20ba14b47fd8ab70f322afa14ecaa30346352213fc5010a5108d611a8a4684e700840368857027108d60658aa720ba4052080c2810201082e036860b0bf202dc05f8d4f051e2abc560905d045a))) (q (q (ReplayFast.packedGroup 6 0x199423a8e2c81ab01bc551802f0082291c55c8e2501d22a9c37e8aae80d30b34052806f154600bc0608041148e01a455480b5157238940748aa7155e051c113812719ba0b7c66b85f903b603547ad8ac081ab00bc05a8ab901d22abc7128aa7082635cc55e8105156502d60208a470816103455e8ac10a7a04b2034c02f015e2afc00281d300de010452382130a7a2b04206904d15722aec71683b50872205a006cac1039e2af2002c1d3005e02bc0208a47042600146068aae800b00bc057806d0e3a14f45604001801a00045558005001f402c0208a47193e4142002c00d00de2a8c0208a47000a01bc551800f043a00bc007806f15460674552800d0042071c71f400f80022aac007806f154600bc0608041148e01646678003006a334c55482cd0169003e010806d00f618da000c00d0082291c0378aa300020016558814715b10006007802f018203545578607001e00bc0608041148e01840348001000901a6017806f1546065c5538e25034a2af40608041148e3d540348ab50762395455d400581aa2abc007806f154600bc06080b10082291c02c86a319c2333c5a8860319ea001423680691b96081a06ad0310019003e01780b1015e02ac1eb400d80de2a8c01780c10082291c55981a3001e2abc0728aa7028e003406a8aaa801b01bc5518041148e00bc0078aaf01ca2a9c0068d0b15521c3c032c041148e342c828400f801a0104523800f044e08840908aa903a62aaa007c02f01820104523805900de2a8c55981a3001e338467a86350d46180c00680b101422ad40328aab059e1c640b2852d00221e2c2368d7c80cb00340208a4700ca00d455480b583a600bc057821080cb00340378aa31566068c0208a4700b200bc060800f0d46180c057802100da333c81c8aa71c4a32740328aa88143010452380370169003e0068ab300de2a8c01780af004201f403f8001001e2ab455b80a1155207547bc8ab5024202d43018cc902ca32745554165859e0812090c02f015e0104523822104222aaa05ac02f01820104523802100da08640308e2503950286006806f15462acc0208a47044e028455582cf0ed502866ce800d80de2a8c55981a3005e03040208a4700420b3405a8aab02ca01f403f800d155a2adc0ed819f156a3de455480a1157238940748aa7155e051c09340a1804201f455681db00fe2adc0178f791552003400082cd00de2a8c0d180c1016201045238121155e049c71680650c0618c43c5846d167101960208a47044e00bc06080a100c9049e0938cbd1f41067e0b2800d00020b340378aa3034600bc0608041148e067c55780e901ca2ae455383a7028e3944031419f82ca01f4556802f01820104523819f0c1617e455f822d0532090460d419f808208e20b2c2cd00de2a8c0d1802f0182010452380590d46338430186550c6a059409081cd033e2aba0b2c06f1546068c0178041148e00840368e25154e1c7c552816519d907360378aa303460104523802f018202ac0108121155e2ac416b82e1024a2aa401a82270142187a092c1d30ffd04860178041148e03940e640b580de2a8c55981a3005e03040208a47016a035616c8b0a816b0b340378aa31566068c01780c1016201045238e2d028e2a9c71280e5155e088405a80d516722ad206ac03704320e9c30f8603001e332410240b580de07ec2e682b105f101be2ad8485157a11ec55d806f09da2ae2037c55b090a2af423d8abb005e039c2778aa6805f0354017842310aa2af2017c0d5016a2aac0378041148e01b41058aa303462acc7048aad005e0484381402f8082291c03780b51556088406a820b1546068c559806d1c122ab401782030c0633246ac81251039082e017855a840700bc1058ab90082291c03780b51556088482e821900d22ad41d08d2e805f080c55980d5005e0104523806f016a2aac110806d04522a8c0ce81a5154a2af40418da106fd08a61058ab908f6121455d84ed1579080e06a81a3034e0a3a06ac20b157200bc03780b5155609b40208a4704424174010806d046a2ab406a8ab5006e0e9c10c861f0c0601fc0078cc9156e081420e82cd1c12080a06ac235155a02141058ab9005e01bc05a8aab04da0104523822120ba0164036833f0452338403f8ab7083a382405f8ab305162b0412f852d01aa4034132425f816a2aac331817a845308d4556808504162ae4037806d0452097c1cc8e09017e0e5c559828b01a9097e0208a4700b201bc82e80b5155609b420e8ab70442108c55e8e4719ed08d61058ab9005e01bc05a8aab04da0104523822120ba016403e8b4f19c214b46788219156a0cfc11487bb0c2e2b02114c041148e01bc05a8aab0442082c55c8cf104322ad41d083b905c9086601b83a7202d082e017806f016a2aac1368041148e088482e805900da105c1058abf016e02fc1458aad00fa08646708b4f19e214b46f1901e8433082c20b806d157e02dc05f8291043108760cb8aa684172afc1058ab71582105c017806f016a2aac1368041148e088482e805900da199c10c8deb0cf2416210ccab3082e01b40d181a71546315c55e420b958200bc03780b5155609b40208a47044241741058ab304323e5421683a1077a2afc14e8e03090a069c55e4219816a01b466c806f052a2b04105829315662aac1368041148e088482e80210a5a) (ReplayFast.packedGroup 6 0x20c73847b389aa28f23d0ca8107011e662d585ad145504b65de8b88820b04b4082436388aa00fc1b1434d869a1fe23c5cf071f011e0e1dc842c8eef2c9c0a68a5c8ee33f7c541476b8b52344a3b4c0851cb11cae03d8cd0836706cc6ed47278e4e22642a188968e4f151c2a888e88e3f3cbc621471d862a256a38cc1b70def06ac19a46ef8a0e2daa372ccfd03211a2e66181908c9f11b442c849b10bd07761ad86ef03b9192e42c887b095227e22c8c59f0b4615022aac555142e15bc4c545558ada15ac4ba44d78ada15ac2aa44d38b6e345a184c6f70e1509b6457856b1165055e0e084ab0b5205745b3826d0c9e192c329870d0c7631b434586e518e617640ab8159191e13e42c785910766033c26b84d3098e0c24186807f07c22e42387c4a1159117562d8854b0ba917f62a785fd1d550b6626a82d8884310841ed429384420a4a37fc149149d1a3e3478e4285b3057416c46fd81862cf237bc6bd159109e65898b6902822cba13ac27904ea2e5a081c10302d11bd618d8d028db70c6c63c46d98ad63a4a244c0e709110bb60ca82ec8d6f06ec81442978b723a9a063c0c7052d1ace0668fac8d5f103470346a984423912328c3bd0ca11a561ef83d28cff030c7ce467d8552098233dc0311dc519e62568e1884bf062412f466d81ba3f22248c0ef0921199e6458e688ccb0ae47924663884e2dfa330c5b918d1197e0a28a648a93153c2a44651882e1c92324c4d913ed190e06c8b208c730edc6c6463781b22eea314c05118fd06760ce8fa48c4309147d3461b8366382230cc3bd1b19185e19f8cba8c2b0d6c2508e208c0f12ac6318c8e851f1c8c75486d5051e1302257c5c5095e17722dfc5bf14f516661558fc08aeb136418d8ce88ac3048c2ab455b9a122d5a2acc4d50ca1155e18d82af1ed114fe2d68e008a3f057476941a78b5a069a274c5a91cd9130e27e85328913106c006448396e22cdc0a38a9084ab0c540458c1504a911f62b78fd088bf14043a482d586de148a146c20102460b52104c2f305ea0a34104445796ca2cac0a38a7287e32e5c1828ba087cb13f40ee43d789aa323a1eac2b11db50f4618d896487230abc2cc4385807a0d7c30c808e86ff35bc422415780b601640ab4357895637fa1aac02f0a8101862478060869331ac19b43479aea15a2190c14f1afd0bb60a6864285cb11dc65442e18b460ae415b82df8cba148a16dc36f0a550b6664582d78e5a1a343678eed06110b3e18a831312c90a9e2d68384853b2a541f18a9285270a4c14e8926803b0074013811c853b0d5c149835512350a4e6cc8356845708ac28a806715c60d8a147c3df07ca1c9a143c0f10c5103ee07d8e8484e737ec291426d8626384c5b3426580963a5212fc0d904af012c04b4243856a04ea11ccf190b4d08d626a8ac2845b15bc2b58982845313dc36d84c0843b135472684c28433009c00d81f88417011c038420786262d32102cc311f69080e2bd862083bb0d6c5e041db8aee3a8a0e7cf5f1ef507362c78e00839717640aa863d0e2506c61588f7b05f63e04199833505e2014422f41a782163802096c4ab0259067e2508fc282cb021c20f8be482c31344601412d8936128c510412789b228c2090c1a9173d04160828873091e21ea082c4a11ccd040643084a110d503e62ce85a505e503ae05c821281ab0aa419940b588ea108c27540a394b2298a050c3150ade0fc2037c3150ade022c357406d8c56043a034c5711ec101961db858080c310fc1ad8456808307cc08d82c8805f168c2cd82f080430b0c16580f90096063c04b84c90239003e20581a70d4500361488e38800f01146dc4005881603241f184bf02c2192432386a90c2a0f44003808e800706cc73e4001800a0b340078aab00de2a8c000802f0006342c55481dd20390016001800f155600040378aa3005e01845598005155a077455481d3020100160308ab3001e2aac006806f154601045238005154e051c01780c1004201b40ed8c11154a32bc01a8aa904ae319a030c02f01d22ae40078aab001a01bc5518041148e001455381470002029c05180c104fa11f456080610c061984581400f9562000413c8ab304da06c2006c02f016202bc055867f000a2a9c000802f01560104523806d001e2acc1379041155e2ae416d8064800b00bc0728003955e00041378ab304d62ab41388ac104da2aac8058c12800301bc01780c10082291c000800500063894815840b016a2af45558475053a3fd2002c0d5155e01045238221000a2aaa001c0010082035401780eb001a2adc553806f1546291c0828aab0006180c3188cc908723124216846d0a5a1da437f400d80de2a8c0208411081e0032001caa7020a2aac0378aa30082291c0a380d5005e03ac55780690182018405087a100062ad46168d110a5a11b47d58c510dfd0416034802f015e403c0378aa30082291c0a380d5155e00bc0608fa1020a090c55641058c1617e406a8aaf00d200bc0608c1320b22b02002c0d5155e00040208a47000a3fca06ac001014a01bc551802f018202c405780ab0082291c07480e515722a9c05a814715562ac41948ab307ae2c2a034c001014a01bc551802f018202c405780ab0082291c1668069155614fc00082cd00d22aac06a840b157a10a4052806f154600bc0608041148e2abc07582212056)) (q (ReplayFast.packedGroup 6 0x3dec0f88377024a083c170c65d04e5083e05b802901ea1fc410782ee824b3dec05b82e10b9a04941c38c20928f15e43dc47f1a0861602109c2131e223ada3edc4a10956206a017c505042600ba331c5d1004e03e405b82e10e9a3d741a8838d020a1fc421e80650ae2198a032c0650e991c7e24c89d68cc737fc5c9870b171a286a092c2fb1f0203d409242dd9d2e098a07cc027016e03e477f8f7b1f02045461040f985f6198c013874901f231847bd8055128d03e6013874901f2198c3ed85230b46166c28289c7064a1c7c16e47db8fb6148c1588c611fe1232e18b83291d72303a3edc5a30fb5198e17d84c9119603e433180271dfa270a4e3c2f104260a9419949c38a56148c2828377005e0c9409c80f51f01232e07c80270e920bec1588ff1024a00a46ee47db8b360492331c66301f2009c05b88cb02661f6c4cdcc210a060f52465c0b7041a0f5429247db816e1e2e295836b1c191c7e2e682fb05623fc409981248cc71744584457d85fe02dc1becf611bf2122406a412585ea049417943779e62393c199420d8a061c7a096c437086202fa092c7db1e6103e62e880270e9a2a0402a84ff0b9602dc07c81251dfe3b14106899a824b04943a68a8100aa361a092c74d1502015427f85cb016e0dac762820d0f1600b207cc74d1502015427f80b701f2049477f84471e5504961c9837c81f31d341bb84bb016e1d34540805506d63c5427f85cb072a1fc471e812d024a291c33184810afa0bd47de80f9017e0ca44e148799196128450e487190f2287c24e887090f312942498878938710dc2c4499d894221ba48ec56b0dc51cbe25588228e1b00ac00f81f88beb006c04c4027923a0c5c4ce8571004e02dc0d8820f1bf2009c2e889c3138a17d4397870d06ad270e2d485430aa2270c48988f5127e16bc1888aa6938b20842a58882923b0bec06a891c9387150c2a8856d11e926764ce8027016e06c41078580933b3d8448ec2fb1ef63e044e183351f2617347ac82ee9237067c2a58543095620822a4c1c5066906c62a4891d0a9227fc48d4027804e06c42e58431086e2674192854113870ac417d8f7b1f260bc22a0c32505f30bec06a402785f20c940d88edd05f6035401341b19bf20be419285cb03610be64e189c50a82172c4e182f9138b02dc7b08f4f05f60bfa4e1cdf9138615062e580b705620bec7bd81cf04323e4c28482f50a8212046e349c38b9637e417cc2b105f63dec0d88f9305ba0bd2013c5cb05f63dec0e78f9303f20e3401340f9826a0c942e58fed1f1e113c26680f905f205a429e81bd065e160a4cec0b718d63efc05f477f8aee1602098c5cb0261083e1928323133104c617882f3041e04c43bf499b88963caa4ccc433087202fa4cbcadb0e59263e162885b1fe10b7615882dd1a5604e2466c11b11990ade2d784d518c9009e01382b71e6525a607b816892af0bec7c842558ade0952466c1150059232e24e849310dd0d562e58283050a0d5245cc571181d216e07a82f49013199479946f9889a142a300c0f70239144e16c899d1396144c46689fd05af0c4c18d8e7509aa057416b451385b228044ce89cb0a26132c4fa4513855e0c6c4fe85ab0b7639d426a84410e5a1be436784fd1cfe144c5014359835a32840e442d986b2180445c880911960b64255885a85b30c6c16c48cb89562112404c3590c02202445ccdff0e161c4c34686e11172255c18d8313181e390c2b8815d1196216c0e0896892af22e46ff87130dc21c24605870b13921e244ab89c71cea388c464c3171a6922e645c88c90fa10b6618982d892973434711816f15911e2618a8eb0872311041c846018f121802483c56b040d0d6626583588f1312ac41b46019336263c6ff870918161c2c2d7899909aa2bfc5568c650ae2265c4a54359893e18043c4831b181e15c41578b0d1bfe1c4c370870918161c2c35e8907099a39d44e189f310b60d640a0845a93870c6c73a8969955a13e44b48997885239ba483c31b1cea27ea3c4c9c9138a241c2a88789099a270a300c99b131e265c6ff870b0c020c5c556894b1a6606fc5554aad86223ac2555c9971bfe1c4c3708e23133118064cb860109aa2662324c4d50c912aa60918f68954f13546744aa58246137c2fd47ab82ba1eaa551cf991e01232e46589fa953731246f04a938b562c022adc4990ab529ee0ae8df693ff152c4ff4a718ada2d32404c8cd09562022526c1ab0279292e5388a4b07c60f7c5754a4b97b20fac576429d853a29341ef83eb149529c65778be307ce2f6a532cf0f1981298e00e82c881b7036c04d455b89a2156a52cce570b1e2d32527c6d91cd5144e1e68fb487230e442898b98923b15442a1891c8f131b643c4464f9aea169a325c64f0c95292608b8f1a948f083477d49f981ea04e214ec29d14911d660fa875893ef38cc2c149f1862a1daa3e2c7c50669260e2dd831b0ced055e189815692eb04247c0494997422a0c1128bd4928f04747c04945823a0b2248fc18b05fd22b62a38b1a90c312642ad4857997a067230ac56b0c2921562b584fd18991ffe0848ac8844f089c53c455386220c4c45545458a8a1ffc520855314051ffe2a685471401151648f89450a8a251a145c5630ad20a2c0f047f9817a0c9a3f1c949062a22b23eec59b1c1d1f6e28281d30a491f661f186fa8faf) (ReplayFast.packedGroup 6 0xed41d483af1529142628385088abb208455c8824883713fc28441d183a219c2149c3010836127c25d821105f60a4c0fb8d871b510a4e1bd85291bfa06c45db8aa117960a4c5fc45298a0e137a284cae90df200b220dc12504220aec254841b1dfe10b43dd8e148973203c15b880a88370bec1088125057612a425c841b0b063c5c2c4855d0e51106e286859b0432160c78b8589083602b409b84e7159d12e617d87c31f0e3c5c2c480ad14cd12a62838752887b122421e83ab07462a7a21eca9907622fda108c4a904220c0426484bb05f6049454084b5087a14a225ac5a30a06083453282c8887b0ffc2c44211860212a47ea82110592132425d82fb056a049421e833715c635c47c78d610b1110f625d8cb11f1e2b742c1421185f612e46bb8c5515c60c0425a84bb093e27241088227057a3f54092851314fe16241b98ca5047e35846298adf091623bc47988f7087a17f225cc3371a4e0c0425a84bb139212a4092858314fe162456e83f518863c8225ac4c9095312a462a87250b1112a617d83370b12160c76e8f34894f17241c98509047109fe25484a71049049613f81250eaa01c403987850036071c070868b066d00be27f802e8913211424483a5074e2a82244ca9d075a2ff2224c4cb099a0dea13fc44904fd0e6e2c1833909120cca13fc125099612d40928749073504962c88125060209fc25c8ad0892f0cfc46642118422217a13fc27f08930cfc324427f824a09fc16083010b2212e43e9864884ff16440928fd504fe0c0426484b9092e192432584490fa60af46e3464b8b0616041528edd1a89137e2bb8fb515462bf213fc4df04fd14164128ac31209137e282852884ff14a42d1850304fd11a62d2844904ff2334164412595b2164409282cb08ca11a413f839b892e15dc54d436d90f6137c44041258b2213241be812500aa3bc40f8836d08d22c1454241258b220e6c25c837d024a1d3438686499b1e3b0c2c0439b8bca0df42c885df0b3e166c16284670a461c343ce839a824b1cfc24b811b03e2192c09286488c9700bc29146498bae2a1224bc77d0362192424b8b008c93192c32484e117fd2a1678c8aca86fb0df417f4859950a144a24bc859092d1cfe39f846a82972ea40a58b2a94ef411430f80c315dd29d653a8a7707562ec253ac3b1074629d2105c20b00e63dec05780ad0556037c56b4591961e2c4c6f68f7b055216442c0877f1c6916464e48d150b212c4e5898b0f8b0616242bb8b0e96270aa41528b2705f60aec5898c9d0b0238c47b78590964f2c9c2bb8e34964f0aa47198f6f0aca168c4e54b239a8e2c6a589cb131c692c6e2b28567010e35d254bc30106710846571821094ff37e46c58f36908b2fe45fa83b3152d16462bf8b1b082e0e742c8884494db0c047e985de90bf34546f98336844f089c53f8a6d04422e1a113cb9d044e2dea1c0c2bd00a60dcc1c0485d80a60e02422cd8f082e0e743a68372906f167c4e54817902e217442f88450e2a20da1bece6306f92c4e761853b1b8929e65898a7896370ffc1bd4b1580a2312c2d386290a0607e2589cbb3074e2ed2123cb7915c2091c5cb4b0d9dde0e02585c3130a3d2c0e6858c9f06652c065fc8aa1074e2c3c5fe4aed8052007c08e4aeb840e0c544134ae3815e02e40e44a8f8626209a544c05300aa0b2a542ca89151e0ecc1d28a84951f2a3c1d38be095b728dc26f8a3c892f12a424b887a95b31d5410582ca95a31d541058f3d059216942354acb919a0b12561c12312752b0605e8cea8ff306ec3fc84ea957f0b0c1628abd80a230d2544cbe915120eb45ed49cd89a227321c8c6bd0721124e2498a4e8f170dac610878a905b1264416427383ea0dc41394abb80a2351a16fc02b0052140c16f4ab99036293c40c4ab783ce256255ac3871e311e663bd85458a4a168c7688f1c84e71d1413985290b4601021aac0c31569083627f820c85030a041aa41b183621512310c0c30c410dae281836a8b1716a43cc422b8b5617da01ac035045507362c581cc956b00f46d8449180661242143c151050d00160d0800490e321c424a42738ef609ca45ecb8113fd1c7645e83130e3922f645e831111412ace189889a8e3f1c7c24984a510952ac6403849d117d222e0828bec8cbb1974445831511d52abe6b28fce95572aac461831512c12aae1888313114d298e5648e2302be3432524c1f113911bde09e8c870ded147e22284df0a3d20ee25084ab1075291e18987aa943712b470b4a0386e214aa500c4351bf126961998335038a31aa2c7cb4d0b1e16d42d88ec7134a3ab44de412789aa049a4d6c5a305660ad416f4913935a24442a18912935b15442a589e892c7239418a8988915326b4454831312c526b618a83111189267625089ac928b12ac4ce4373805600a400f81f912890d9e1b983671e3127fe16182cb022e3c624fdca491e320b124f9c1c5066d0c9e05780ad0162071c193834893970b0c4e582c493af0e2446649cb84323faa4e4c2b314c5271e2c183330b12122419c49c3821639da48bc315112d0b7616e82608e530374131466381ba3a5a32ec3130622222216cc5d105b10dde07a902286d70dac291420f9e0e04720dbc729052d04962818522805f166c2d185a1041203d409c80b9036e00ba07cca4b122d009e331802701f202dc0e782fb1f02))))) (q (q (q (ReplayFast.packedGroup 6 0x2664737432f84da0cbc4c94453927a22544888a7b126d1126639870b0d7a1b04224897f12da154436c44498ada15bc506443d83e20b821c7c38f147a27ac0ae88e6886f3bcc0f384ab105910c62558499103910b627b8b4d081e0704452889b08373b34451440f95d620121ffc96f149e25da1fcc21916450f66519812311010e562d58d228727128c515438f947a28dc4428ebf137d0e062b285670a1a0f6a1bdc9cd139d0de625b888a86e7080c2b2436b898230042208a1c865f26dc68e89b2865316c42da899c85d3163c758856b12b10b3e4178ac910550aee77084db17250a9e1168a0e853b284467f8a0e85271c841538e570dda114a13fc4fd0a3908de11b856b0ada25aa11bc9790ade281a108c56d0ad6227c4ac894d05ae25ba107c56d1f7508362d08fd70895082e2d58e8c83a73c842b141bd8b46049478c41b188821c02081c4b709c2040a092c3d90ad1040e7648bea81b7221c2518a2c81370c54188880680af082c04d874900ae026c06d8f81123e3dec0e7810301b604942e681cf0562026c02b8f8102263dec6b48b1509020bd2081c02303f1036e04d805701b60aa417f80d5031a098c0e28f8281f727fc0f781f313f5036e04d87490492026c02b80db06660ce40e38ac1001a160a06dc09b00ae049406d80fb055606c41628117161a1d6c2898103099a36320d8c0570136092406d82bf0e1a3c6402681b10176167c2d2821901f6049409b83950eb612ec7a541b198d6000c4d2416b8ee22cba07dc4cb0135036e124809b00ae049478682c313fe167c15282ab071e0e4c0b589a51b6a06ec7c785df0975026e02b81250eb6026a051c4d50fed026e02b837d024a028c0e78f810136015c2e682b10992036c55f80fb041d036e15889ca8147015c05180db138d04b62a982cf118d03e64738a3d13d6291c4df40db9fba0922051c09b00ae0aa412480db085a03e416582c504ba028c0d8840481f3036c154809b1d6a03e409681b19b860dac386412d885a12e420240f98552036c2168057058616942cf85a30515036e1548249054a03e402b81250b920e546358719025a0b1406d85a5066a12ec71b848a825b015c1548249024a172407c812d024a172415482a5058616940f08afc825b0afc4e582bf18462c542d380f501f712ec10640f98992026e04d80570eb6049204dc057024a03ec154809b1ef63e040e782b10b9a03e425d8abf1396083410740f98b9a0ac4223875f189614040fc40db837612ec7c7409b899e03ec02b809b017631543e2409b81f6015c0d882a90492026c16285a30146148c02b885881472a2453e409b81f6015c15482a50556092405f8719024a026c19a8e3708ca111c7c78c4309160b0c629870d067e148a04dc115023603ec02b82a9054a0aac12480bf0e323d3409284470362036c19681bb186211947c780a30916142c40b8c53067e04b45ee80f9037a026c14e41bd9072080443441b181f60aac76e81c901f63b7402b87c4825b29d453c40fb80ae0ccc19c81ad039202ac092812d1ef63e040e782b10b9a03ec61a813305d2111c7b2834b0c5103ee2e682f503a603ec6e285391de904b602b833306b20ce207cc27f01f1026e1d583b117b5015e02b84cd0135040e26584bb0879026e02b874900ae112402b809b0602132c25d409b80ae0c0417d84cb0136127c24485128137363402b8fd505f60c9a02bcfd5024a026c02b83ff020613243c5837914920ad426f41038136015c1ff8df900ae026c081805509922c32081c09b00ae040c04d8057025a0fe416485a30b3e169421b410389920e0202bcda9025a0aa402b809b06022c2202bc30105f60a4c096809b07ea015c38681bc80af026c0968329065e3f5418082fb024a084470b82c91392169415a85131e7e10f42018057094e040c0d8849f162e2bdc5ca8b731dbe08dc5e1421186020bec149812d057a026c1fa84c906e606f62bf8de11b8505a60fa8a5a8137103c04d830108c612ea04dc169081e3f54092809b057607dc0f8841b08f237146e181bc82d3103c0b4846306f505a609682a9025a026c092840f04223f5410c870d08f611d40b481bd8f7616020b4c329065e0e5463581690379026e09682a9081e04b4155809b024a11cc218842d060212ec23282c90b460acc79f856888633f54180812509761d14253811b00ad103e7ea8125081e10c425a8497057607dc0f884df883612e62728580892f103c17d8497024912d6218840f1faa0bec0928497057607dc0f8841b1859125e2928a81096910c610881251faa0bec2078431057607c40fb841b0a46160428187ba8863149c76584b4881f04b4218840f05523bc2218c12d08620b242d2859f0b4630c421bc2a9051510c67ea840f06f6360c24b440f84220bec1808293887a144a108c12d01d236320b8c31501163c9a096c2931faa0c0409281710422132457184bb0b1204b41ff8d610356310c291421182e20cac14982111faa0c0417d812508da16242648ae318aa10dc1fa84bb093e32746b08c3b0fae310c20784df0361103e5508bcb17e62edc5fd8bff16762d8c066840f0e0d05c619b829306022c24108829305820aec7ea812502e2113c2c48583086e10c41488d5f179202fa0b8c3010526084416084c9093e0c042c48429080632c40b48a5302e212e221ec43d0912) (q (ReplayFast.packedGroup 6 0x341c38886f30e161aac2d7856b030e15c42bb8e731ab60c5c699825f08d612b4093826589fa14c2113c2a90b063cdc2b88d5b062e34cc0c684ce830f02242c284291b160fbc16483cd0b46158a049caff1d3a0ada010c0f902d2008404984cb128a055e2be867d1e6e232c0c68187031e0da2049c027016e03e4049805702d20aa433e8f371bf208447cc823d1b12099423487cd08d612b4229409381f2009c0b482a90cfa3cdc7b08f991b1215c42bb891b0f9a303c489831b120100867bd802100ae05a44d189271a0e1c2460589d10e2a1bd450a838d1419008601084cb01f205a402b82a90cfa3cdc731821104663e6411e8d8908d2024c2468ef308d60e1c46640939a0e1c24605809302ae3df445982db11bd055e38986e10e161b3c34685e9060e26dc459884104da055a049c911094e12b4113402181f20ba407c8169128a024c79b818d0042232c69942e99e6e3624044867d1f3208cc154816905d20e3c3e68894871f19f47cc82a902d23df43e6891085d305a42f482e9112a22cc1ec88c285d305a4683870b0d1a19341c7830713560ba4420438f82d219344ec84a109120ba608582bd838205f207ccf7b040a03e211bc8f30a8623d207cc2370ba2092426580f884db0adc71183e102de382a11bc169046e09b4174891b16960af42a18329925224c41ad8448857b23cc188891284db05a42a8854b1312285451488830ade129429c8b4a846f16bc11b87db02d209b4683870b05662ab428542b391da293c477426d82d20af447983110a1508de683870b0dd205a42e88237128a144c0cf42379a0e1c2c11b826d0dd20acc4bd8aad13b50ace713894f0e2a256a136cd070e161b64374826d12e62ab44e9426d9c4e09b44ac423782d20acc11b897906520c444ec42b382d216bc683870b0d7a0e3c19482b302122b2429c83e90622278a159c1690b5e0e3c19482c90a72168c15983e90622074c1e68df513c50fa64a9871512c10e3e68387130dc21c2c35e8057074205a41ff82a7159200fc15d82b71bea0fa43e34215871e0852224cdff0e161af422485430aa224fc5cc89308893154c2a58a29173228ea107cfe5041e20a21ffc5d30e161af411b8b99054e15b41ff42098266082221bc5711ecd106e2b784e8881f14042b48375928e3dba1b4c19104b20cda16dc31b1ce908461548f370cfa08ec5908643015a2b5a0b4c2110ef6151416d816904210b6e10882c900ae3cdc2cc82db04ad08462958f7b0422092402b837506d23c6416481131bf61492108cf7b0492174407c82db00ad03e607c8ded04210e3e2b5856d11d9084602b841b042215442a58aab081e16a4371870b00ae0e341ab88828423106c02b838f086e11241c682108893341c38586e900ae0e344548e27113a209c4af84d50c0d10de1c78d070e161a342d7876b085b15ac2b68959129a0c1c38a823315fa25ca1c7c5af15561dac1c783d912a615bc4d143d986360f6220dc65d057a0ba420d854300ae16a41c68913112e240c3d5893e883716a44888901112a1eac49e43d99a0e1c24341870b0d1a356c59484130b5e1c54157830705a208cc0fe8afd07b219c2207c38d13120f662b78a14871f27442b7896085d3135c10a42bd8b5e341c3b5870b042a3ac42b588ec8423137c38a88a881f316341088555025a03e42d5838e81f31c8c37080f9118e214c4f0828d89363b0210ac8f30ade249a108c4c10b1a08441ec82ad042a0a342d782bd0e3a147c26f42bd969a1dac2a18870851b2aac43c8b4a842b16bc2f48237020a31cc38582150ad6135c2b682e9092e25cc136c7151299085663987130dc23f9410a826d1d8226ca10acfe518e61c243418c0b042a1124085828c842b244437a893684230854260858d00ae1694159836713ae16bc235848d04220cbc26f8aab18e61c24361849d18e61c24361841b0e150856260858d00ae16941598367056a04ec1568215085a0af42d782110b22137c555865d115233fc100843703ce2cac20781230e2a25722c8c5af065f1dac5a68ef30aa210c2108c2111de60cba216c5af08d612341978b4b09be2aac32e88a918e6154427e8cff04021c44384871303ce1bcc34186c30dc214cc16885ed08590cbe2d7821118e6129c744870b0fa21b3c197458d898226b402b44c18982133a28fc65d11521db467f871506b62ada260c7450b210f662838afd0f86130207cc0f911ce238c45b88dd0b560c6c74540f99dee03e42d5871b0d060f644da851f13750f66157831b0f560f6416940f981f226fc51e8adb0b1a0c6c0ae868e8b2308142c8449d8b622ac418a8827093a25722d8c5b115d60c544af866112b916c640388bf0cc223022c8c4cf0592173c08d84608b1f23744f082d713691186230864e886310c4412849b1275156e44c892b011623da2a9c92f173224f229cc989062227a2293c4ab1649144e7138f8a8a17244c47c89110b6a242c30a890886531e34194876a89cb282c251886a89bf1f8c1888ab2880708044f242a3815e0a8c14482dd04c6100c2c244c1847e38c44e444b983ce082a20dc5b5040e2ab4402841b114912d610a8dfd1e91129e4ef88c3109e278c0e0855a892f16a452785d3124624a4385843f1dc9122e7488a2a8913213c36c884688f30d6c42a428d91ca236c146880c88cb12ac24c884a88c7) (ReplayFast.packedGroup 6 0x125e0e08860892715c41ea44898b760b447848c78890f0c6c554447f89460e52216c1f502d10d3e18d85be865f021c216834f07b602c405d832e87a30f444aa442d882a1ee46d44071885a12c40398071015a006c09b4479804e03e2235ca87151a12fc530446983aa08fc719879488c712644a144618552098c33e8e6f0ace0fdc3314297891e136421f82971df21cb439886bd0dc23b5c52f445b83ce2412229c54709fa14d2224c47f090e312a21bc5071e81083638587090d9e302c106442d827604f400d80ad00d50fbe5298afb07de197c0a78a5687df2bec37f8a508567167415943d5804e356a104cc8300a207c410483d487c33dec0ec813487b312cc64042098b42140c2e68f15041200b21cace2318ea2b221c8c36f1b510d661a88394833f172c0cf41d986fa3e4a09acf810266247c09a8f7b039e07e46a381d905b20aae155837282670ac42e682f502663e040e78461157d0bbe1778f5906690cbe101858081d716ac48e401d8562007464180eb03de36ea194c6ad18ea0a32179c5b70b7224e2178c4d90b723a3c3d68ce8852716ac149401d85620ba400e82c704323ccc64c8c9705e602e409c42e9856236ec6418117022635a4799401d803a03ae0758f3110b63cca075c2f305e203ac4fc42d985720ce419981c706460b6209ac325026a0bba16dc81906b6206a16cc0bf040639e40f142cf9daa17ca15cc3250a910ace2d085a510110a762d5847884cb265c14b409b81362a3c402419f9d4a03d479941018406118a07cc0690a2203e42a1855109961334102891b065103e603484cb01f2099401081e5020215ac67f819e84cb015c293883b04ca2b9207cc069099601a4266802103ca08142d785d30e161c24374868d0d9e302c14e82b3055203e42b580931422273c38a8924856715b42f4842d05650a76288851b0e9e13ec2c9820d053a293c512419f8ba2015c082838d033d04062e884ab020103e66838709181616bc07c8093149e26a211bc56d0971055e0ae8d0c80d3055c03480570aa2150c2a785110572076c26485af123608dc1978a7085730aa469682d884ff280402b42658ae23a8a0abc05700d2055c683870918161c44379843503b60ae4737857104ca0c4c57f827f1321099657f826511610ae60ab80690992015c0ed84350bd2341c3848c0b0e161b3c35e86e90ba20ae418a82db09aa181c17484fb0b46146c0f282c91f16042416742e9841a110438e42db9a0e01a40ab84c90bd2015c21a81db05720c5415dc31312bd0ae63848c0b0e161b3c37482b915fe15c42c282a505761cdc1e681e28577164c220851b1142079c44842b9914a224c71388e0841b2bfc21b873682af341c3848c0b0e221bcc385806900ae10d475884e903b6055c7378571041a2b9457f827f921e0ae44f2426591c20ae4449420d9a0e1c246058aff1a0e1c4437985af04ca26e20abcd070e161af436787130dc201a4264815700ae10d410688a112ee1354303882a841b341c38986e10e161b3c35e85af0b560834250870f1a1a388c1c8816f1139083668387110de619a438586bd130a23c44528201057215c42c28295045e20bc28b89c282af226c4a78951094204be3878d0d02de388a034c51105b6055c03485430aa20ffc494406982ae00840f280690bd233fc28882db0b56341c38583ff07c101a60ab83ff025e144416d81571a0e1c2460582bb004207bc0f9820d0e161ba40f282a906b20b0407c8069091a12ac235886906a209fa034c2a91a0e1c2460580690126284207cc83901f2268215dc819055212ac0498924825f0ba42888d0700ae055c12082db07b204bc15d806914110aee68387130dc21c2c35e864d0742090425082bb00d221a408581c108b605f427c80c9039719bc6e940698e221bcc27e80690a6504be68387130dc21c2c35e864d107220ec4cf810b191e0a340e08ebb0396116c26e817d09f203cc0978de71ba50f6645788cf0e2a22ea174cd070e261b8431e870b0c9a1ba42d7851100ae0e840108157048217440f282db111e24a449084fd094214742ae835d021607040be815909f203246f88dd282af144416d81570a861544102892882af144410282db05d213a416d856d041e227c0ab860685d300840f285e919fe0f6216dc2db05d215442a18df907fe24fc214882309560ada174c2db0aa2150c1748205065f245c11b42e980ae0b6c2a8854f0a8615ac17485b50aa2150c2e88b4b065e0e34397435981aa0d6417f42db87de0ffc154856b004207946838cff0e12302c16d8f7d13ca03e442842db916a238416d88c487ff15dc7b043ef804207942b584e919fe081445443e1919e3dfc4e943d992e60c54467438f879a08cc2b4437b8b66124a184c3090bb10da601384e885d323ec481838d1cbe23f215cc547098509b60fa8798824b143409242278fba3242098c2b9026108462d58518830f16e42ba4035875a00d20abc18702ae15ac26a896e830f15b40abc4d5054d03e62558092804303e40b48021030e084426581571ec215dc48d421182d215442a18f7b0b523d842b885771226225c49489030ad639920c3c02101f2398c79b867d0552015c7bd823d044e132c2348211030e160c2b88e731ab60c5c699825f08d612b41bd8ae509aa26820c3cf7b0996084433e823d1cc611a402b8f370552))) (q (q (ReplayFast.packedGroup 6 0x2d941968ba114e6016403c8d510326189413a846914d502165d08083010a021c5aa8b97080a0c143db40e7808e29cc5cd8ae1075a0fac30986a70d6a1bec3578245175e2e5c2af83d31749011e57080e7008e01145bc8b11175a145406083eb007a052434e83c106ca11545d4414981222d943098d91024305b40b9812116a902c6206840b175e2df45d540918076024453980b11656050466d8b1081cf00ec03540df87d60e12058c09114e600ec0588b11029e2ea46d58d29175603041e480ac81b31ac457040c1807601ca058c09114e600ec66d4091837e017c0a6815308ae2c445d480f507c22eac048847b1b9a04e40cf80bb073a0ef405640af816e2eb2048c05f037e054c5d4814d1622115c07a82b11b9900ee06c8bab01222d9401d80ad89e22e9a048c2e3016202b40578de901ca2b845cd814901ce184c05680af016237a457080df14e600c401d8ba70182374c3ec809117462e941ee87b881cf068458880ad015e02c46f48ae101be29cc17180e719e219fc0a18151165603fc5d441a181b22eac171817f16aa068415f80ad015e02c46f48ae100f2037c539803101ca2e6c01d8ba701b22eac20580e714aa2de433d8a7704961814138826b0c222ebc5cb87d90abe2e9207fc0ff08f6397206cc0d909c50526120824b048a2de45cb81d7047d036601d8ba708da03645d18149038e29cc7e286030c6211d42428ba9165606cc0ce8ba116aa3f1c58884f302fe2d920e3c03b174e037c2074149838e037c5b28475090a2ea40a48b2a838f29cc070c475090a052a06cc0d9014e39545d481c703c2038406f833083c30b8c2cf85a501ce02c405680af015629cc23f8b651bd238dc5708b9b14de00c45a08241048a07845cb41c7890a39545d483af14e6052c0d940d981b211d45d440d981b20b8c24683af14e6071c0a9814b02a22d941738d7716210ebe17180ab00920cfc78a8ca2838f036453981b3875e11b417180e7016202b40578de915c219fc301863107b22cac0ce8b55038e06ca1ecc2e305ce03fc6d640d9816202bc0558ba101b22b841ec8b6501be38dc5cd826f08ea2ea425c81a3090a2caa25cca730062016403c82e301ce0304351861f0c06295433f8151057e2c421ecc03b07b22e9a06cc03b174e0364207cb6507b311d41dac4f317510b8e1ec8ba905c62b8406c83af88fe2d92171c4c1015602c41d780af09722d9471b8b9b081e29cc1ec8ba901ce00ec5d382e30cfe398430682450d722e5c69f8baf0abe0ed42048ba485c70ebc2078a7307b22ea4056814b02a20b8c58844c1875e00ec5d383dd07c60fac5d28fa3174512e61ec8ba908ff00ec23bc4f3174d103e1ec8ba900762e9c06f83f989e62d921f0cb6507f229ca1ecc3af08ea138c1d7c03b174e02c405680af1756102c2788b6501be37a40728a7315c22e6c1d783b581ce00ec5d380c11a760c8a1d7c0ad015e02c401d8ba7175613c45b28de915c213b45d483e307d62e945d18b390dde1e0a1d6ccf106450e961f08b5486471aa433d40e780762e9c0738ba901d30ebc5d640e780762e9c5d683b3074a29cc5d180df01c739545b280dd89e22eaa063cf3d174500ee07480dd01c62e6c5708a73081e00ec35486fc8077103c1918baf01c629cc0738b6501ba2b8406080ab00760e84063819b175211fc58883ad08ce30b419f8f9f00a614ec29b87a108e60f621d6cba3075a2eb20cdc3b51759031e0cd819708ee2eac5958ba907563dd45d1403b8c0a18440718a7301ce2d9406e8ae101d22e6c057803b162205d45c28de50c422de41208e31172d00ee063803a892b3984122855f172d031e30585f906462ebc07180dd15c203a45cd8a6f0abe031c5cb403b8c0a18440718a7301ba2b840748b9b174a015c1db8a6f17460f9c6ef8af100760904122851116f22aec5cb447f8c1219640ba81c288ef066c0cc819717562e8459584770d6d104e64a8b54881f038c53980e716ca02b40a98457029a2ea46aa8b1087f3115c0a6847706ee2c42191c3f917520c8c5d5847509c50c8e1918ba301d22e6c0718a7300b2037457080e716ca104c0cd87b519e2378c5d643f986462e8c0748b9b04e2038c539805901ba2b84018807901ce2d9406083ab0436180c6238bab0826066c35143e199fa2caa1eccf070c510c8e1db80b1067e314c61685711f110bde68c8306859f009c59442559e2a0bda099c45f081e36a204ec09d13d9036e0e0847e813b04cc51f809d13820abc18d8e750e621b8439686bd09aa221c2fd84cb145a036c58c81411c4506de2dd831b154d04ce474809d13820b5c51f409d826628b44ba8887147e2c6435d8c0b01b60e540df84d51ef602747c0811305f6200419a8317059e266c1f0413392ae02761ec8a191ef602740fa8a410ad616ac17d805713da23a4189880101aa07641928323133239bc2b88133036e28e204ecf7b03ca3e0408482fb07b228644f688e90626263404e808b1486022c2b785eb04aa194c14a8c8502f90f664f688e906260bf452085ab1ef6073c1ec898d07f215b42b8871b147e057458343d985f63dec40084c9145a3e0408482fd03b204cc17f8a3f092a06fc1ca42fd8a020b5402b401d85fa171c02b8e2b0f3a0f6400e44b18b42168c08344a7838213e2252c07d1b490d261a4849d838e02fa24cc4690a49) (ReplayFast.packedGroup 6 0x46204fcb2b013e11b42378bab091a001c2f18104813f006c08c83bf16562e940298ba302320e84003800514e600dc04f80670c0618c40ce860116a9019e539800500ce19fc5378a6b04ba2b8204fc053174600dc08c83a1000a05b41aa8ae1031206145b28b5510ae086a029c01b076e046200dcba701e62ea400d8ba300a605145d584f316ca06bc04f80f51aee3d642e682b11b76112466a8c4f09cd027e0578b2b02322e9c00d8ba301e62ea42798b65013e05145d5842302a611b4620409f87420014053809f081a102421580b1175e2e945cd83bb175a29bc53986b30c1617e424a82990d262b820a9c145175606bc00d8ba3174e0464002803b0776108c5d68a73016e033c05f826915f205fc5aa4151975205262768ba6828b2e9c07984ed1751006e0798ba9174e006c0a48b6519ce05120a7cde70339051601d814916ca06bc5d38a73028a07220a4cba7076a03ce5d3803b01e604a45b2814901ba001c5768475096e1e746db4149800a05245d1816d1b66063c570414987720462079cba7023203cc1dc8ba281e703cc6738a7281e7001401d8059019e3f1430186310c82051461781c91756064c0d581a9035a102c5958b55174206740798ccb0e560c642688162828b00140b68189028904660038ecf023105166d98ae0826332fc5d641198232001c25d41199752001c24f85e11752001c43640ff88da11bc1cb84231755006e2768baa800f015c00d80070bc203fc264811906e22eb45d48ba7000a0e340988c31174a0f8c570825f07f104c6433886b0a8621a208ccba9174e0f2c27984ed16ca2eac0d784cb173d001e07f8ba708a200ec233845d17460464256813107ba001c094ccdb14e5001e0038005019e00dc7e286050c1a1a6c35c835f06ca0cec19e8ba5175a021c7ca8c5b0a2a2ebc5bc8c8d0a7618a208cc0ff174e04a41ee8118825303fc5d384671746001c228800500763d4453980371f8a180c30286310d360d7c009833d174a31247db846d08f62eac26e81291655001e01d83a7000e29ca08cc467174600ec08c41318262119c5d180ff174e001401d84ad10c604661f58ae10232095a098c0ff174e11b409884b30742119c5d18451000a0f045398bad019e00dc7e286050c1a1a6c35c814507be30c45d24145800a21ac1b28c5b0a862ebc2bb88688263119c5d180ff174e1144002803b000e31245398ba5074e00dc7e283df067a2b3430240ff80ae03fc0988ba507422e8c19e8451000a362c570803d07ce0d7c350860d0cfe04e61df8a7280370014270801a8263132461840ff899200ec31c40e789de2d92048caf91655006e43a8baa800b02445b2801b14e600145d48151162200ec0a581ab16a500160028ba7077a015a059c57f1735006e0028ba71ba202445b2801b19ce2c4200dcba9000a2e9c6148ba301222d940a28455165606ac61e84cb099a060c5aa801b174a021c20a8c6b0735006e5d4801b15c20f9c50284ab097e13942f18baa803702445b2818d01222d9401d81c90d6229cc0028ba701222d940d58b2b0286362c5884005800a1ac4002809116ca02cc5888189007630ec002809116ca02cc5888ca504820624539801b174600dc067805900762cac6178bab175a102c0d281c9035206b45aa8ba100f6039c5cd8a6f04de32aa073c25d04b229ac13a9054816729cc00d8ba3074e033c0488b65028605445958ba908f6397479d802916aa02cc6db8f9520862eac5d28baf097e0f7c66f89ef18b502ce0488b6514e6050c59581ab02a22ea423d813d01fe397402b82b3000a0204214803b071604c46e380479c76161a00dc00501222d9401d833f00362c440a1815116562ea40d5847b0772395409e8f3b189237745d58b55174a12fc5d680270766177c4fe401b867e062465281c90356052c1dc84670eb22172002c04717460014595801b016602ec0738a730296050c588805308ce0cfc1dc8b3910ba314c1cc847309fe08e2073c047174600c601d9008803700145958047174602445b2801b1752052c0a28a7316220eec60e401b806202445b28005165600ec0238ba3078e29cc0a18b11065a1f540e4400581222d9400d8f5916222b8479d8b5502e606ac09c80ed008e2e8c00283b9077605245d440059b2631245d580051749006e0488b650356011c5d1803b01ce04dc660801b162211ec5d4815119de29ca073c0e71f0105260a88a7281cf011c5d1803101222d945d680b701ce0d0c1a2875c81cf014c1968254806300ec0238ba3201229cc01880e187662eb2018c0e102da2b8401d80471746402453980311736039c5bc8a551ada348480b40e781c205b4570803b008e2e8c8048a73173601540a48ba5010e0d0419186050c2218840738b96829303840b68ae10076011c5d1900914e600c41f184090109039e0ea89fa81c32eb401d8047174640245398b9b15c203240488b651e0603841d98323111a182c30685f90d7230bc5d5840b085e022c14f40e1808e2e8c1dc8a7301222d945d4814b02a213b45888bab01c23d62042c0c90cde023a023c03b008e0e841d3807314e5011e57083eb06a210a40488b65008e039c0a4832d010905260488b6501620fac06481490482072a0a4c09116ca02c41f580c9029205b43378d90829302445b280b114e60fac064842f0d6a1ae4678867b0122)) (q (ReplayFast.packedGroup 6 0xec20c8e09172e00140408ce30cda3684120816d175e07fc008810c80ab012423b8ba88093343c5d54013800e2c440ba8012808f183435c8eb28037001c588801b008e2d940248ae102ea004c1de80551f6e2eaa02ac04716ca01245708007162205d40098415003600ec1de8055025218cc308806c809330c41fb8ba7008e2d9402480dc80a329cc025c3a10f090126687801a808f006c0248ae1008e0fdc328404780a22e8c043800500762e9c0258a7300b2033c7e28603083a011c05f81650fae06b45d58b551742102c395827d04ea157c5d74047807600140438ba700ea012c20e8f95175a02145958051174629cc7e28cf101722e9c53980cf00b200ec0238ba103463ca40588d57205a2e5a023c291008d02160d5813d1ad61e7404f407580a22e8c00280750c063f140258a7280eb006c318847502522eaa025c0d90093006c0038b11009237440908012809301240288ba30036001453980c308ea2eac0948c510c1204c2024d00d000e006c0288b1100922d540b980131ba229cc5d1803f000a012c1ee811c809304ac5d5804900ab0f3402a8c488093006c0248b2b02562eac0d280071622016c03c8051174600fc01d8ba7002603240b6840b083a31243eb83a1078209a4653806680a3006c03a805115c1012607e8e5c8037006c0448baa80370df40038b111752006c570804907f62e8c22a803f07ee2e9c1d183dd010a2d5407880050076022c04a816d1afe18bc35083650a223754003801b15c201241fd8ba300762c440428b5501e20f741fb8ba7011602540b68005175235fc01f83a308aa18bc350835f0676021c4ff408b800e2c445d480050086022a024c41f1ee2037c5d1801b15c200ec04b816d009206345b24049800e2c445d4808516aa03c40028d7f0c5613cc5d38049037202ba06fc01b00ea2b82042c085174e2ea400d8ae101122eac0b3818107f102260a8808580360214570401b80362d940478bab0826006c5b2808f1756001c588817500262ea405781b9009218ac07340498cae044200dc3cd01be01245d58a731752104c0618007162205cc143808900362e8a06fc0df01830efc06040df80622e8c20e8ba9000e2c445d3801307d605b40b98b55035230f459580df09ce2eaa06fc0c9081611bc0a2408f89de2ea2042c3f7186101b608c843a80ab0ef4024cba9174a05241fa8c30807b004c0228013000e2c4401c8005009619fc38283dd0c0a32e401e8b9b00aa15fc30b8521076e0cfc20b8f47185900f61208055000e2c4401c8005048a2e5c6a381d50a42043478f80ed15ce158a009cba70192001c5888039000a01245d4803d17460e8c22a8d9101be184c009806c807b01245d48ba7000e2c4401c803d174a0f8c20480e9010900f600d803b007a02260038b110072001402583dd186101265d380e1011203240038b11007200141e0847508f62eac595812901de18cc3088cb91b22023c0878ba307ba11440248d86811303845d380c9000e2c4401c8089078231245d283e3011e183c34b8139186e038a09cc3c118922e945d380051746101466f84e11756134443140e1974e001c5888039000a29cc6d98ba301c2012c1f18ba500a301441dc8c4881c32e9c0708a728253001c588800508da11ec65a8b2a80eb00ec1fd8b21010e0d0407d891880a30ee423680071622001400d8fb708f62eac59581a51e723144304867f078e29ca00dc3a10076006c094805080370e8401d8bab003601d409c401b98620e84624846d083a00ec1ee83f307f62e9c57080c90816051459580750035051603c80071622001401d80ef034a31f479c82690c661f5c3088b8316c904e653983a1189211b40038b11006600145aa8c3107ba0fcc1fd8ba700362b840648b2b02e6053c0474129874200ec7db8ba907622e9c1f98f12823b001c5888b5502e629cc061800500762e8c6d98287174e18645d440e7800e2c440b780f1000a2ea46bf80e68233001c58883dd07ee2e0c57041118076336420a8007162219140af81111736355c14183f08223065400280a681e7001414280a7173502be0038b11015e29cc065828701cf309c5d140af800e2cac58880f1000a30a45d18d7f0c4e18c40ce846d1849029e06881c280e70f04039409f8502009c5378824811729cc7e286051972044202fc3a91759014e01b821a80a301d45394045985229ca01ed00914e5006e5d38a73076211ec5d4401598522e8a003c00502320e8400d805317460114003816d002a0f741fb8ae1007a04e4025c67f018636ba00acc310089001e022801b0076001c1fb8256800f00ec0948ae1002a012c08c800500a62e8c00d8007086a36a416d8820809703dc5aa81190742001433f86030c6203d4595819d08da017c00d804514de29ac2bf84371f29005602f8007002a3fac5354015975a2b8408c83a1000a19fc302865b0186014c5d1803d000e04740288b79100614540f681eb011600545794045808a029c5d44045808a012c0dc81ab01ce2eaa025c09f15c2001c022804b0036011420b809f15c206245b284ef18ae2eaa025c04b1869027e5d6803b000e011466d8053023229cc5d18ba5067a0e84002835501860f9c0b68af30a2a2af45bc4045974a014c5d1811907422eb40538ba9013e012c022805115c229cc5bc8a6b0a2a2bc2053c01b077a) (ReplayFast.packedGroup 6 0x15b40214047807e12cc0098273110a15ac264886a808b045408d843d140500fe2598013101e12b443d8881007e16ac021c791110900fe5858852802712b400980270f22132c034880d10ee21044278313138a213c57e823305ee010a009c03f008a12b4009403f891a1764385803f095a011c406884f10ee1b3c68e887c808f255c022c03f095a12340228877107a3d741b885b5002a174c21487130dc2011a022c03f095a12342d985d30e261b840228f5d06e20054214804790ea13d2022c5b30ba61c24605884100871bd4427403f891a17643848c0b099616bc264803f0552024c4268865120e202a01fc511041e026c3b5403d949a321c19b403b93ee3dba01ccf430f1d00d622d89be80670c4c390403186a236a2017c4410419006e1008004802b148c1a587f08027015c7c082fb005e383a008c4b5000900261c68ded0e860822003cda90b324022002c007000a2eaa003c0151746015c1db801102a100160048b6500620f7400a8ba300ae0edc5d3801b174a0f8c5708643009e00140098a730742001c5888033019e018c3028cb902da18dc5aa80f1021e2eb405b840900222ea401d81af084602fc62c8269091e0242018c005002629cc02b83a1000e2c44019801517460edc5d380cf00c6183435c801b12e22e9200ac0570742001c588801314e600cc0048b65000a0054302867f00ce06345704015800e2c440088ba908aa00140098a7300362e9419e805700660e845d6803516f200245b2803b0d3632e41af83dd07ce2b8474b816d030201d46bf401180ae0e840098a7300362e9400283bd07722e9c0088ba2802700c40098ba901822e9c00d8ba5000e2c445d1803f067a0e8c1ef845506be1a6434b8694802700ec03940119f8a033c0234009801202b402b8009077a023a004c01b174a001c5888bab00922ea40048409174e00440098a730066086c3018631002a2e8c1db8d93067e2cac07f8f56802b2eac024801b174a00242048ba708222ebc0088ba9000e2c440098a730066086c30486590c0a1a6c301866b014a101c01d8455067a0d7c1ee83e7079e2b84176808116aa06d43b480bf03be2e5c0798b9b02da1f9474b8b7880272eac024801b174a00242048ba700222ea40038b11077e30a45d18455002606e42428d9b1b1e30fc01487d3175a27d4013813e8027001c5888ba908aa006c5d28005165603bc3c2806d15c100465d4819b14e630a402f8ba2801301245d48009033629cc008801300962b82008c049175200240cd8a73002a01245d4805f001300445d7803d174206640248ba91756006c5d2807f000e2c4401d800914e600cc065821b010e182413782750cb22e6c3b48039036a2b842798b5504b22e9c0b7828719c62e8a004c011175e00f45d0804917522eac00d8ba5000e2c4401d80450012010c137827517361da462e81b516f22d54078816f00aa30a45d68ba30a2a0cf419083630d4218ba004c04917522eac00d8ba5000e2c4402d8009165601445d3801315c2014c5d1845507be020a028c05b165612145d4800716223dd41df8d8f17461f4c22a87ce808b034c068804480872eac0088baf084e00f45d0819900922ea400d8ba500fe001c588803b0c461a8c2fc865500722b84040804300a205b40b7809516aa09040da80bf050a0a6c5cd40518332006c5d2807f0d46195400280a709e601165cd857f174d00e60cc8007162200140ba8013014e02ca008c03d174206640248ba900362e9403f8007162209f40088ba300a22b8401c80c500260214022808780b2021a042c007162201445708175018a00445d1803d174209f40cc804917522eac00d8ba500fe0e840428a7300b233842488d93165502161d08011018d01460088ba300922ea4042805100760ec45d384010c71021601e8ba104fa06640248ba900362e9403f80071622021453980590066032c043cca7043502160088ba300922ea45d5803b09e62e9c20c8401078a10ea029c3bb0f09004601e8ba104fa06640248ba900362e9403f80071622001422a805314e6004402d8009165601b4570804b01060f741ef8d89174e132c1df87ce8107006c5d2833d000e2c4401f800506be1a7c316810f02da05bc7408b5480db0f9c57a401180362e9403f8049175200f45d0819904fa014c5398007162200440258ae1018a0f9c7e6861c8023006c5d2807f00922ea401e8ba1033209f40298a731756004406980c5174e2b841df8a688023006c5d2807f033209f40298a73067a001c5888455007e0014670861d1bd618ac34e8ce50caa0d7c1ee83e715c2010c6c480d702da09040538d7f1736004472081ff172d014e02c83ab0196329c029403d80922ea45d5801b174a001c588803b0376015420c8e09172e00f45d1803f08aa0cf40368a7300b20eac06580530c0a33c434d835f07ce2b840408da1175e12940ca8197074901b60038b1100922ea401e8ba308aa2eac00d8ba5000a00ec0368baf188a3684570808307ce2bd403ac0f116a901b60038b11007a2e8c01f8bab037600ec02a84191c122e5c0df801b174a09dc75c8da3010602045aa81910eae2b8439a83e70e2d00f602a804500922ea40cd80cb000e2c440198bab037600ec02a84191c1201245d4821b0c0a18440368ae102ea023401e824680db181465c86030cd6001c58880330376)))) (q (q (q (ReplayFast.packedGroup 6 0xfc2e880450e960c6c028407980ee018c01f407780f21c2c367868d0dd200fc03b8f7b01f21ea406087c080ef01ec03f80c3007e01dc07c80c10f5101de0f2803f00ee01ec03f807d004e0bec7c081d9026a0bbc18b830b061e17a42ca85970a36131c3f640c78a021e4416a84ce818b031401f4079807e1c2c03c80c5804e015c0e7842d1ef63e040f8807705c203dc2348b5880f300fc21686cf0d1a19cc03d807f00f2030e70587bc80f300fc02b816903ca01e4060878080f301ec03c807d06220c34129824f055e15bc14a8d2d0f35030603d807d1bdd02ce2e58f07069a00b2028c07b00fe382c6828e74807f01443a880510fea01ec03f807900ae382c36b8653007e1fa405987df014a132c3c98767062a07040bc40b380a21fd403d807f1c161b5439886d10d7e135422084a308b204247c087b10db61f2a01fc0510fea01ec03f8e0b0d9e1b7436886c709aa126c222803f0b72058414684710f621d9c0a082fb1f2238143ef40518efa123402b83011c563f8464484b5096605ec0598051018216f4061877500361e92061c4d900f601fc222803f043a3af43cf81411c09014603d874b0e8e014439e40c18f46006c3b940b38ede006c3cb40b189c2049c5f740af9906322404e81d905de0c5c09382ce815b02b407c8957015e03e4031870b015a15b412085110b5200840f28cff1f020bec1588f93016212a40cf40b191521b8a057c4c9015b03e412085111ef63e0417d81e51f2604241588027015a15b42d7806309d2306467f870b0622164c35e871f08b2067c4ed40ad8ada03e40138f7b00ae3e040f28109015a33fc18885270bb2305c38585930d7a11641c689da815b009c2b684e8815705dc3668fda814f27cc1a440a59bf20edc1548fdd0992286c1c388cd0056143c11e809f8aca10842b440979f02111c3ae850d0a1e398c466408f811e289a04ac4fd0a8e08da048c26d009d023e251888081171ac465b82668107376466081370bea0642023c49b0ff500ee02b83a119e5004e009803b008a011c2e185c50b8e176c4288835109613640038201096a2ee43fc82e5166900ee3be8044802700ec022800700ae089c009884f0a8e35e442840479936011201dc0450076213c003854700ae21446bc83bd0efd00ee02280470b8e36a41a88ded1092001c01c803b0bba21442b8848d0a9a09941bf884a808f36a41a88ded109201140038047007621442b8854d06fe212c2478264808b011442588530116023c3b285711c2a0f34041884c811f022c047870b0dd201144278091012e209c04a885101370ac417d8f7b0b9608640ec8f32812f0aa4045808f0e12302c022885308ca024c42640959c4e001a048c0f910a5022e4298027011603e4427408b8122214a022c853008a213c045809180be15dc428854b000d022e048808f0e16022c4238045109e214c2d48749100e11f421688268123023c022884f10a614043c88849005e2132047cd0710a5022e02282fd109d011604584cb1092214c07c80451a0e1c2c35e8f81109a149c3ff408b90a60114683870b0dd21d0440380690562022c42380210ad61e240f288270e9e07bc0f9850910a1022e4038853008a341c38986e10e161b3c35e84c91092149c4a5884c808b150c4288015871a015a003c007099a0112003c08b104a00540038821103203ac385808d80c603e2045cc9b008a005400388210b5617142e384cd103a204c40c856b030e2052022c08b1fc2011440d8803000e2084412806900c61c2c367881502ae207a045c045002a001c410882301162094034854300c613a4384856d181620443ed82a90126207a045c045000e0c04044c5df06fa20da022c057008a0224180882481130114003882105f601a2022c007104202244128069004e0112044c0130bc901162d78015000e20843b5856b0115005600a881b0996200c1898814802b001c2288015008a209404483010bbe167c266857d13950226003882100ae005402288251ade207422882db08a202242478eea808b001c23c8820802b015c0038821002a2094022881906f62074683870b0dd20f941c68822808b205418984cd1005005622885e9000e2084715801d1fc22074409882305e610fc27e881506260abc4018211099a0b6a003c007008a0054715881c808b011440d80071a3e20742ee843f091e166c75085230d7a1b4a022c007044e015a003c739000e02342188057008a19e2046c8251bfe1c2c00388250b5210b42658803102211f4045c4c91031001e41280070fb6209440c808b085a2042045c8250ade2d2c1888814800f022c02b836f086a001c1e5408b872212ea044c81b087e3922043c74d0772015a00ac48d1912015c113801514da0c042eb81e500e607d40f881f70bbe00a44fd859b138e148c14a8351078616042b88ea104ca19cc49088ef02e22242042c10b01b5020e2d9846281033f5c1b9407585220a8a039c1f7087901be255839280db052c539406781560c9a031c0271a0d017e01d8dec80ab37f4602867c802b35bc00a4053806201bc1c780a080a30c6c714404f8a021264099404b9ef60bec64181cf08d20ae416c81131aea0aaa024c4b50035011e2bb8b7715a6160a00ac36f1d0610d400a404393c2214c0918994806b00d44aa403f9db23b32009c4cb002612cc01f80471066) (ReplayFast.packedGroup 6 0x1ac473895701b2040a035c109002e05b4189815d12d22d7c05584e306ee01ac58e814714c1023e4f582af063628dc00b8aa5002501261668049013901de515807711ce01f6042801680ef13343d98555142e01bc515858b1316005c03b831113d501de220828e80d309c413d822e80c32f7c5ec84bf16b5012e49d80f9126d010605284471b0100ce1848016803b0aa400dc093002f015c00b8d6f002e021c0208017003a0c047f084b5009600cc4d88935003600ba025c0171fc2001c41f80df10fd00ce270803311fe26e426c854717dd00ce25a84e1024600cc785801b024d01062708e8910fa28bc00b801d060226dc37b8762802f012c030804101f2144400b8f7b03ca33fc03484cd01b501a617d8f81123e005a030c041009603e40648041009603e4288801700ae01842e582fb071a0ba2030c041009602b44c2404b80ae005c025845f009601843a182df0a02126404f4061885a0102025c9e3127a010400b804b05520ffc2668a3b00421c544db8f8103163eba025c7ef127a010400b804b099a26dc102871514750106030898713ce0c440348a3d1282010403b4061819226ec0208a1300d228f44f3808f144e0184519807d002a0272030c06107da1bd2047c4cb002d01f64f389410082284c0348a3d0ad6005c2a3807d03ca1d3c3738683069e26ec4ab894113ce01045098069147a15ac2a3807d03ca1d3c3738683069e26ec27e8a271f02042404781dc80fb250403e86e70d060d3c7bd89ba80fb01a451e89410a8e0104509801707ca132c5134069802e09b402780168083133400b40338dee2cca00bc0e300ae005c01983010efa12cc4e5859f193500ce00b830106f9005e02b80e300d2010451e88e3128216ac00b8a130ad603ac39086dd0dda02c403e8a2706b622b401940b180d2005c0718a3d1282010403b8986802f01a40718a3d0b56250402b8041002e261c2b681e7012a1c8404e8675016208cc57e40b184a20a54696401780d2238c00b801301ba279a00bc24107ba01a40718a3d0b561fcc4a088e300ae010437186dd00fa289c00985ab0bd6194c2fb86bf0d0e18ec0e084a301a2042c0bb873b0f0e069c0ac8155039a05f40d2835d06a6165c22186fb0c26183c31a80170c821e9c0fe816306360b4203ec0a5016228ca034c0e100ae0e4403482b101c202cc17d84c9139501a603480e701d201f44f140e985fa0382073c06901c20bf449e40e181c200840f280b30b5201041b484e900d20814073893d112623c449280538a02014a073c0690a9628ec071c0c700ad038602b80b3018e036a03ec9b70e2a01f451d40b3885a09042d78041019201a44db89e3127a0abc18d871500ae259c51780a51446128460387d1181e1c2c38484db0d1a1a0c18381d105a1010607180410626243c05989e7003a01fc7f08403132102ce0208313121e038c4f187bf01c217a42d780690aa23e047bd81cf03ca07bc60c8cff09f6279417c80b3062e124c2b1404181c2038c2f487611126237c07388e30b5e01a42a882b11f023dec0e7810903ca07bc60c8cff09f6238428485cb11b2169c72d804111a5039e44980e3003a01fc7f088b104022382071c0e1085a07d4071831314da238a071ca6d13cd038607082bb1149038618883151181037e100807e81bb015c1c880dd147a15b413f898681bb38ac1808fe10992007425a80df01ba26a406889b081bf24d4068892c81bb0abc00d8487005d01d617d805701aa01d418b832507aa26647c240db854e08b42b6896e81b321e424540d786b60a4a068c10b065102c61468012810f32243be80571ade021c53685d700e600a40584087810e35e2058d043077a1602057c1e9150500be057802f1272322403f8301044a024409384e1151902be0178301016100be0578a35005e032e3c88056805f027450f84a11bfe02bc51a8501005e28c2057c09d01f2144417d80af1ef5032617d837c807f00fc6d3400f807e003a062c03f05d5030e01f8624815300fc0544017807e005a060c03f0d01019603284ff0b960e2429e86650e8630846f640a19dd20b22048caaf14d9023647382d713d50106020844a80ff0c047f0801080f3240c49c8123155213642cb86c880ab029476480a509c201540ae8b5f148a02943c882fb065613245b0831b137e26d44d3856b161501560ae801303822d22009c07f0026081404e403387fe0272009c0070a5a00cc7bd80131e6e0aa402a86b10f99004e0468885000e151c009807f10d620cc03c8311053a21ca019c08d110a001c2a3807f10d615ac0f2874f0dda00cc43986e718da302c00980911102343418184d281230234442807f10d6001c2a3856b03ca1d3c375822a806701fc435808d110a15ac2d58013099600cc407408d80ae0234419807f10d637b40f88791012214040e98da910e6203c1e683510b5a0282046c07f00ae07d42cc826d0a562c8479b407f899a015c1c88881101e01fc26480c1108602347bd40c185ae004a046c2b105f617340ec898e80ff2204009880f02ba0c4c43d836d1fb61b5c3488cfb10860bec7c0896909c22d7a03cc8850996203c4198007062a01de10280950139014626d85731ce500fe03b803f011a014403b803f00f201f40bd85d50ef101f6294807b83b60812028c077007e031402883570e79014603b803f183e)) (q (ReplayFast.packedGroup 6 0x132c05284c9095e032c1b380a10591032e25684cb014a13242578e170143004c08480a0819312bc25684cb0b6e029426483511c2e004c08480a10402114a050c0a10109030625780130082027427e84c9014a02b41ac84af095a132c020809d09fa16ac26480a5015a385c08485eb0416194c2a387270143032415e40978196173404b84470142046c6c08f7a8143173404b84470562015c0508a1a8117071424e408197c62f9c25f8b5c80ef0e841b04063874210ba02dc4171b7d0156035831b00a100f61c6809c8007000c02b402d89aa260a001c2a907fe02742cc802d0476016c05d8e530a82000c26580a5002e1384060803d0026018c69987d700aa00fc02980431659018e00980a5062e186c02a808f0086111424d86c880ab029402a801d0ac20082001c003055234b426740038b3200b411d805b0176398c15489f3038a022c6da83390006018c2c4400384b60b0400140638026099c0c783bd07dd016e7318100807300e400a856b001500b602d8541055209840f7805b017602e4131804d0b32398c03b8435024a06f41fe8585005a15a42d080631a6603543eb8d6b0582041a031c00d1b6a34047d7806280ef0ffc04e85b700b602ec05c82a904c6166473182dd031a063c4f980170026022c18b8db507de162424684290ab1018e2588d7480b7166473182030102118473785670a1a133421983da8023016c264806b00220b5c028405b80ee023416b80628003000402d404980020122020c0010081034e000858e80ab000402a40138002004a01ac0010069010e0008042819b00041e8409d80020272064c0010ab5031e0008eae8183000476440b3800204b2058c0010a0902b60008554815700043f540a780021f8204fc0011441024e00089b4811f00044f0408d8002269a042c001113101de00088d080df0004455406b800226ba034c00112f9018e00089d480b300044b2405380022652028c00113b9012e0008954808b0004463403f8002245201cc001125500ce00089808063000449d4027800223da010c00111b9007600088b6802b000449940118002235a005c4a301ad0006005842d001637e400582a9000213340108e6300ae10cc00a8999002207147d74015847615ec1c0401180160004266802100ae10cc15484cb00de25147318999014e0c5c001825b11720e02005c031004e00440008015003a01bc0058993137a0c442a584cd0836268a005c0270002005403785d1001627a42658f970fa2135400b400b804e015c1d08001003a01bc2a585d50e2a1c2c38887130d7a19a437084cd0996149c010801713b207940054031804e004400a801d00de0fa44c44027809e0002008c001009e01aa005c2b7173239ec6fa8e2307be102400e819909e2034c73986a500d2002c01f40018002014c00880210002015c0e780c70e1a351c0fc850f013d006e01480730e190046000806f00ae13241c8894500c61c4c370801110de012c46a401180de015c2648391128a009c0194001800205a42168057072201da000c0110002015c037801b014a3bcc744801d0baa1c4c3708709181600542e88667119213da00dc00104fe133a008c06f002a239400080570022029451a888309b2125a008c06f002a239400085d11f2e37fc38986e11bf210a425388828003005400e806f00021324008854b0035004600084c9002a01bc008801b91ca00c4514401180de00042648011116600c44d5401180de341c38986e10002132400e8715128a004402588c280231744022400180de005400e80010a96262450a89630ade2d2c2558882800300e40378015003a16a4683870b00020804472898908fa2852000c01d0002341c3848c0b0042079468d8295041e12ac00d400180de005468387110cd21c2c00e80211d3637f410c81e5007213a44b180510402004468d8231058201640668001114e20c430384ab09ba0304034831d181d000603785a91fa209344068001028605345628d7115a900e600a85af003a01bc4a989bd134622cc2a5856f13e10056102803900de1744264801501b237fc38586cf1f6a0f3400b8e8906d501d61128a8a806300c400b40339f02042401940539cc601d2018c4a11bfe1c4c370870b0d9e1af4097401d8062032c00e404b87ae005a018c01d00de2444265806f112a015c26485af0ba2001c2558357040e1c4c10a86e101920294146804a803b01bc0298031112a244449784cd094216bc6398709181602145a5801d042902162d78c730e12302c0378311003a23ca018c053006213340b4842d00ed00c621680571122197444484a1006215bc28082d5111d014e037816d00a61974189842d1221014e03780531222242c02b842d09422d2c475856f07222422029c053094237fc38586cf02ae005a03bc32f1e59014e03785a9125e015c0b4842d03ca23bc1c88053124100c60188a5880df03e406480f90a2201ae7bd8f81039e0bec7c9821903f2351c0118b1b0ae204d41ea831705dd016e02d87af0fce155c3e440418026005c03788e700d6015c0468085137e28ac2e68f7b039e0102037c7b3099601dc17d89bf13d60abc18d85bb002e28ac037808e80ef005c03584cb145627ac3fe806f00ee03ec226850d0eba26fc2dd831b055e023e2fd8677028231ec58c406b93d628dc56d808f137e3e0417d81cf0026) (ReplayFast.packedGroup 5 0x10c01a81e70ac200ca005c0010012015c001800b04922c0c00d8011003222f44d68abf002612dc557806d16622a2c5f682250161006600080110012000c02c858b0032009c01882f1062200fa00cc00100162c0c0028011001212dc557807506f100460048104801700240828009000601640088069002a027c005858b05e20c4402840119f020424004800300b21314019808f0622031c29f400b80ae00247c08109001607c4039806501ea084c00984b7155e0de403a806c8017029c26280aa8013000c004800b004600642eb81f91b75002e004800300163dec7c082b11f26173463782f50902312a005c01300ae002c16182cb071a2ad408b801c80170024020800300ae016401c80b313960ab41c6809d001616dc1ee80170362004201cc057099a0e34005c0030026002402081e500720164024806b0096002c02940398006009c01f83110071007601e804900d601f400e403d802a01f404240098006015c1c88ded001209244d68073058a044c267400180020bec0358015000601a47ea8057008a014402a8311008e047c0268041012a00f2026c9ad1bda01cc160838d089e041c04e815b069e2d1467d4047855e0c442dd805905a61a142ff86e30e66162c2f8857100bd011617d806b0026027c2b08050800316b400982fb00ae000c02c806f02160004023801d010a02cc02285eb0bfe0e341a7809c808f004c251806f0212000c2d682fb1faa015c1c6804f002e027402084d5088216dc27e804705921694156859f0b4636f41e6828a808f005c26a84cd00ce015c234801b196e086402383cd07b608a405d841f037e05040418776808f005c26a81090ace0d1c2b885790af6080c0268235011605040a686e5032206d452e400b8622002c046400185f63bdc009806f094616b400180590002011c025805301260c4421f84d90dc63a3c3628ee6808f16b40018059008e00cc0478311036e005a023c4a3087e0a5c2b08123168613642e0827d063e011c36286cb0d8e103435e86cf0c7e1b7c7b180a90c8e298c00b4021803a00842b0804480df015c03d801305f6005c04e85b70946000c26a80a316320e541e686bb037e302c33385ef062e15c419b82a503c5016602c8003015a140424c85251e5a0dd4291405980ae000c17e80410ada0164266803300d2028403740598006029417e8041071a02742db84fd0ada0164066804b004e0abc2f385e9040216fc2448685097a005a052c2fd0006133415882fb139502860688012812f015c3c8838d095e029426580b3095e010404e84fd0b56132405280ad012e03040f280350bd617dc32986eb0de2032454988ad016e))) (q (q (ReplayFast.packedGroup 4 0x1400a81bf0efa38ac37b8009091a2ccc5468221000e048c016890c802b00040018bd305062a5a007c0b9017a139c26a800317a60a245df8fb9000a0a0c5e380090e062a32004c0910001000e0008fe11c563e54004800100ae1df400184b301110026000831706660cd40728019017a38ac0048285054209a47f080150bae015c3be86f70772016c1e0839f14da177c014801f06761c342cf878b01321444162817f002e2c7c03f8a4b08d60184040805d006e01dc06786990d3a003c0628bf08033000418b8335038a3f8400a85d71c56015c3be833301ca02fc20384230772016c1e08a6d0bbe38cc2cf82c502fe062400b80011c56015c00a86f7062e2c7c7f084b500fe09d4525846b0102017406780c30d72018a00acc890001004e4a4800680230b14121816b1aca09e2005c13b1d3e0ad41634003810e0006000809700ae13243c880410b56002c7bd82fb1f220794001809b015a3e4c059809d000a16dc27e8017002214bc26a8d4c802302cc105400b8006015c000801501661e4426480ad008216ac00980110015005626580008023000404b87230dc20a3406980168017000404b8020801302e463b40018002002400582cb0212004400a84c500610046004810500ae000c7bd8249058626b4020800900261bdc25b8b31171e) (ReplayFast.packedGroup 3 0xc5eb852f003a0062006c0090a5a085c001800d000a14b4008400d800214b42ef8ac1002610e42bf8689001a2a5a009c0010bbe166c2128f952086162401580250ad238ec17f8f1e802300547ca83b900b60f045e78bcd015e2f42005c0010012085c0018071190e002c74f80110025007600180b517a9006629680050006016c1e08019003a2f5c2978bd4803b001400f852f003a2dba00fcb71003b0cb42c34019837e00642978a9109060894003401997de13c45f440098012005a00acbd503f6087c1118949171631745e240138006004a007c79d0001002626a8001001e02e405e84e700062f4c1418fb9178e)) (q (ReplayFast.packedGroup 2 0x35bc2f285df190e12cc2cf8ac109d6175c536859906fa2abc05f801b139634040c981ad02da13347828017070611ac03084d5006e2db4563803a80070004004800f042e001402b80031ade0054007800b0006001c017849b00f1002e02b80011ade00042f280090a5a085c006800b002202d400c4011800a) (ReplayFast.packedGroup 0 0x20c040008c890002002402b8003010e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25940 : (runProg 6 (evenMask 217) (s25940,get4 s25940 0) p25940).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h48 h63 h64 h76 h84 h90 h93 h94 h96 h99 h109 h112 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u35 := (R u99 Z1765 99)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have u46 := (R u110 Z2348 110)
  have good : Claims4 f s25940 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4704,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z926,Z5696,Z926,Z926⟩,Z1963,Z3341⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4881 u76 76) u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),(R Z6837 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u99 Z2230 99),Z3550⟩,⟨⟨(R u65 Z428 65),(R Z5096 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z7056,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,(R u121 (R u117 Z2538 117) 121),Z3833⟩,⟨⟨Z680,Z5283,Z680,Z680⟩,⟨Z1762,Z7508,Z1762,Z1762⟩,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),Z4195⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4762 u76 76) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z976,Z5759,Z976,Z976⟩,(R u71 Z2019 71),Z3386⟩,⟨⟨(R u7 Z309 7),Z4927,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u96 Z1210 96),(R Z6879 u116 116),(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R u48 Z2254 48),Z3641⟩,⟨⟨Z499,(R Z5138 u84 84),Z499,Z499⟩,⟨(R Z1574 u32 32),Z7185,(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2596,Z3876⟩,⟨⟨(R u7 Z720 7),(R Z5456 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1818,(R Z7588 u28 28),Z1818,Z1818⟩,(R u121 Z2961 121),Z4332⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4807 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,Z5855,Z1076,Z1076⟩,(R u57 Z2089 57),Z3441⟩,⟨⟨Z334,(R (R Z4971 u93 93) u109 109),Z334,Z334⟩,⟨(R u90 Z1328 90),Z6900,(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R (R Z2316 u46 46) u61 61),Z3713⟩,⟨⟨Z547,(R (R Z5170 u84 84) u109 109),Z547,Z547⟩,⟨(R u65 Z1692 65),Z7296,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2661 u116 116),(R (R Z3996 u76 76) u93 93)⟩,⟨⟨(R u48 Z771 48),Z5501,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R u99 Z1853 99),(R (R Z7650 u28 28) u116 116),(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u57 Z3034 57),(R Z4399 u93 93)⟩⟩,⟨⟨⟨Z162,(R Z4849 u76 76),Z162,Z162⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z6769 u28 28),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R u110 Z2169 110),Z3501⟩,⟨⟨(R u71 Z366 71),(R Z5031 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1376,(R Z6961 u28 28),Z1376,Z1376⟩,(R (R (R Z2448 u109 109) u112 112) u127 127),Z3762⟩,⟨⟨Z621,(R Z5229 u93 93),Z621,Z621⟩,⟨Z1735,Z7367,Z1735,Z1735⟩,(R u117 Z2764 117),(R Z4092 u109 109)⟩,⟨⟨(R u65 Z854 65),(R Z5557 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1927,(R (R Z7746 u28 28) u116 116),Z1927,Z1927⟩,(R (R Z3120 u122 122) u128 128),Z4584⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4739 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z942,Z5712,Z942,Z942⟩,(R u7 Z1981 7),Z3355⟩,⟨⟨Z247,(R Z4904 u84 84),Z247,Z247⟩,⟨(R u71 Z1169 71),(R Z6843 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u99 Z2235 99),Z3579⟩,⟨⟨Z440,(R (R Z5104 u84 84) u93 93),Z440,Z440⟩,⟨(R Z1470 u61 61),Z7070,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u121 Z2547 121),Z3858⟩,⟨⟨Z689,Z5298,Z689,Z689⟩,⟨(R u99 Z1794 99),(R Z7520 u116 116),(R u99 Z1794 99),(R u99 Z1794 99)⟩,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z4216⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4773 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z983,Z5774,Z983,Z983⟩,Z2030,Z3413⟩,⟨⟨(R u7 Z317 7),Z4932,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z6887,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,(R u48 Z2260 48),Z3670⟩,⟨⟨Z515,(R Z5143 u84 84),Z515,Z515⟩,⟨(R u96 Z1637 96),Z7203,(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R (R Z2611 u118 118) u122 122),Z3880⟩,⟨⟨(R u71 Z733 71),(R Z5465 u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1832,(R Z7593 u28 28),Z1832,Z1832⟩,(R u62 (R u57 Z2966 57) 62),Z4347⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4816 u76 76) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1084,Z6723,Z1084,Z1084⟩,(R u121 Z2117 121),Z3449⟩,⟨⟨(R u7 Z338 7),(R Z4994 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z6918,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,(R u126 (R u110 Z2391 110) 126),Z3722⟩,⟨⟨Z553,(R Z5208 u93 93),Z553,Z553⟩,⟨(R u99 (R u65 Z1700 65) 99),Z7304,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,Z2674,(R Z4016 u76 76)⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5526 u93 93),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1862,(R (R Z7695 u28 28) u116 116),Z1862,Z1862⟩,(R u121 Z3058 121),(R Z4413 u93 93)⟩⟩,⟨⟨⟨Z166,(R Z4854 u76 76),Z166,Z166⟩,⟨Z1129,Z6795,Z1129,Z1129⟩,(R u110 Z2180 110),Z3512⟩,⟨⟨(R u71 Z370 71),Z5049,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1384,Z6988,Z1384,Z1384⟩,(R (R Z2452 u112 112) u127 127),Z3776⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5250 u109 109),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1741,(R Z7444 u28 28),Z1741,Z1741⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z4116⟩,⟨⟨(R Z885 u26 26),(R Z5572 u93 93),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1936,(R (R Z7761 u28 28) u116 116),Z1936,Z1936⟩,(R u62 Z3192 62),Z4615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4751 u76 76) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5727 u109 109),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u7 Z1993 7),Z3373⟩,⟨⟨Z270,(R Z4911 u84 84),Z270,Z270⟩,⟨(R u71 Z1175 71),(R Z6847 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2244,Z3596⟩,⟨⟨(R Z464 u26 26),(R (R Z5109 u84 84) u93 93),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u62 Z1509 62),(R Z7097 u28 28),(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2560,Z3862⟩,⟨⟨(R Z699 u94 94),(R (R Z5423 u93 93) u109 109),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u99 Z1803 99),(R (R Z7529 u28 28) u116 116),(R u99 Z1803 99),(R u99 Z1803 99)⟩,(R u57 Z2941 57),Z4235⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4778 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z994 u28 28),(R Z5791 u109 109),(R Z994 u28 28),(R Z994 u28 28)⟩,(R u120 Z2059 120),Z3422⟩,⟨⟨(R u71 Z322 71),(R Z4958 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z6891 u28 28),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,Z2276,Z3689⟩,⟨⟨Z531,(R Z5152 u84 84),Z531,Z531⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z7253 u28 28),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,(R Z2634 u35 35),Z3885⟩,⟨⟨(R u71 Z742 71),(R Z5473 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1836,Z7607,Z1836,Z1836⟩,(R u57 Z3020 57),Z4363⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4821 u76 76) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1098,Z6733,Z1098,Z1098⟩,Z2136,Z3456⟩,⟨⟨(R u7 Z342 7),Z5010,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1363 u28 28),Z6923,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u48 Z2402 48),Z3737⟩,⟨⟨Z561,(R Z5214 u109 109),Z561,Z561⟩,⟨Z1712,(R Z7318 u116 116),Z1712,Z1712⟩,Z2681,(R Z4043 u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z5536 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,(R Z7736 u28 28),Z1893,Z1893⟩,Z3071,Z4495⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z4863 u76 76),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1139 7),Z6807,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2212,Z3525⟩,⟨⟨(R u1 Z392 1),(R (R Z5065 u84 84) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1389,(R (R Z6999 u28 28) u116 116),Z1389,Z1389⟩,(R u48 Z2463 48),Z3787⟩,⟨⟨Z654,Z5262,Z654,Z654⟩,⟨Z1752,(R Z7452 u28 28),Z1752,Z1752⟩,Z2825,(R (R Z4136 u84 84) u93 93)⟩,⟨⟨(R u90 Z899 90),Z5663,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1949 u46 46),(R Z7767 u28 28),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4631 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4757 u76 76) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z969 u67 67),Z5745,(R Z969 u67 67),(R Z969 u67 67)⟩,(R u71 Z2012 71),Z3380⟩,⟨⟨Z296,(R Z4919 u84 84),Z296,Z296⟩,⟨(R Z1205 u56 56),(R Z6861 u116 116),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u48 Z2248 48),Z3632⟩,⟨⟨(R u90 Z485 90),(R Z5128 u84 84),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1564,Z7173,Z1564,Z1564⟩,Z2581,Z3868⟩,⟨⟨(R u7 Z713 7),(R Z5446 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z7569,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R (R u57 Z2948 57) u61 61),(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4802 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1049 u53 53),Z5809,(R Z1049 u53 53),(R Z1049 u53 53)⟩,(R u120 Z2075 120),Z3428⟩,⟨⟨(R u71 Z330 71),(R Z4967 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1277 121),Z6896,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2293 u76 76) u112 112),Z3696⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z5160 u84 84),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z7262,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,(R u99 Z2655 99),(R (R Z3980 u76 76) u84 84)⟩,⟨⟨(R u71 Z749 71),(R Z5483 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 Z1846 99),(R Z7630 u116 116),(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R u63 (R u57 Z3030 57) 63),(R Z4384 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4840 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,(R Z6754 u28 28),Z1105,Z1105⟩,(R Z2159 u46 46),Z3472⟩,⟨⟨(R u71 Z362 71),(R Z5021 u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1370,(R Z6936 u28 28),Z1370,Z1370⟩,(R u63 (R u48 Z2407 48) 63),Z3756⟩,⟨⟨(R Z572 u28 28),(R Z5224 u93 93),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1726,(R Z7341 u116 116),Z1726,Z1726⟩,(R Z2691 u56 56),Z4064⟩,⟨⟨(R u65 Z847 65),(R Z5545 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u117 Z1903 117),(R Z7742 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R (R Z3097 u28 28) u64 64),Z4556⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4871 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),Z6814,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u99 Z2223 99),Z3545⟩,⟨⟨(R u65 Z421 65),(R (R Z5088 u84 84) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1393,Z7037,Z1393,Z1393⟩,(R (R u48 (R Z2480 u46 46) 48) u64 64),Z3823⟩,⟨⟨(R Z676 u46 46),Z5271,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1757,(R Z7491 u28 28),Z1757,Z1757⟩,(R u120 (R u117 Z2854 117) 120),(R Z4167 u84 84)⟩,⟨⟨(R Z913 u84 84),Z5678,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u110 Z1955 110),(R Z7813 u116 116),(R u110 Z1955 110),(R u110 Z1955 110)⟩,Z3326,Z4675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4733 u76 76) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z935,Z5700,Z935,Z935⟩,(R u110 Z1965 110),Z3351⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4889 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),(R Z6839 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u99 Z2232 99),Z3572⟩,⟨⟨(R u65 Z430 65),(R Z5097 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1450,(R Z7058 u28 28),Z1450,Z1450⟩,(R u121 Z2541 121),Z3835⟩,⟨⟨(R u110 Z682 110),(R Z5286 u109 109),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1763,(R Z7510 u116 116),Z1763,Z1763⟩,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),Z4196⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4763 u76 76) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z977,(R Z5762 u109 109),Z977,Z977⟩,(R u99 (R u71 Z2021 71) 99),Z3388⟩,⟨⟨(R u7 Z314 7),Z4928,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u120 Z1212 120),Z6884,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u48 Z2255 48),Z3661⟩,⟨⟨Z503,(R Z5139 u84 84),Z503,Z503⟩,⟨(R u96 Z1584 96),(R Z7192 u28 28),(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z3877⟩,⟨⟨(R u7 Z722 7),Z5458,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1829,(R Z7589 u28 28),Z1829,Z1829⟩,(R u121 Z2962 121),Z4335⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4811 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,(R Z6061 u28 28),Z1077,Z1077⟩,(R u57 Z2093 57),Z3443⟩,⟨⟨(R u7 Z335 7),(R Z4973 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z6901,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,(R (R Z2318 u46 46) u61 61),Z3716⟩,⟨⟨Z548,(R Z5178 u84 84),Z548,Z548⟩,⟨(R u65 Z1694 65),(R Z7297 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2668,(R Z4008 u76 76)⟩,⟨⟨(R Z779 u32 32),(R Z5521 u93 93),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1855,(R Z7683 u116 116),Z1855,Z1855⟩,(R u121 Z3046 121),(R Z4400 u93 93)⟩⟩,⟨⟨⟨Z163,(R Z4850 u76 76),Z163,Z163⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z6783 u28 28),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R u110 Z2173 110),Z3503⟩,⟨⟨(R u71 Z367 71),(R Z5034 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1377,Z6965,Z1377,Z1377⟩,(R (R Z2449 u109 109) u112 112),Z3763⟩,⟨⟨Z625,(R Z5230 u93 93),Z625,Z625⟩,⟨Z1736,(R Z7393 u116 116),Z1736,Z1736⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),Z4100⟩,⟨⟨(R u65 Z856 65),(R (R Z5560 u93 93) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1928,(R Z7754 u28 28),Z1928,Z1928⟩,(R (R Z3121 u116 116) u122 122),(R Z4592 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4743 u76 76) u109 109),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z943,Z5715,Z943,Z943⟩,(R u7 Z1986 7),Z3357⟩,⟨⟨Z267,(R (R Z4907 u84 84) u93 93),Z267,Z267⟩,⟨(R u71 Z1171 71),(R Z6844 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2238,Z3589⟩,⟨⟨Z453,(R (R Z5105 u84 84) u93 93),Z453,Z453⟩,⟨(R Z1471 u61 61),(R Z7072 u28 28),(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R u121 Z2548 121),Z3859⟩,⟨⟨(R u110 Z691 110),Z5301,(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R u99 Z1797 99),(R Z7522 u28 28),(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R u57 Z2933 57),Z4220⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4774 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z986,Z5777,Z986,Z986⟩,(R u48 Z2032 48),Z3415⟩,⟨⟨(R u71 Z318 71),Z4935,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z6888,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,(R u48 Z2261 48),Z3672⟩,⟨⟨Z517,(R Z5146 u84 84),Z517,Z517⟩,⟨(R u96 Z1638 96),(R Z7217 u28 28),(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z3881⟩,⟨⟨(R u71 Z736 71),Z5467,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1833,(R Z7594 u28 28),Z1833,Z1833⟩,(R u62 (R u57 Z2970 57) 62),Z4348⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4817 u76 76) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,Z6725,Z1088,Z1088⟩,(R u121 Z2119 121),Z3451⟩,⟨⟨(R u7 Z339 7),Z4996,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z6919,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,(R u126 (R u110 Z2393 110) 126),Z3724⟩,⟨⟨Z555,Z5210,Z555,Z555⟩,⟨(R u99 (R u65 Z1701 65) 99),Z7307,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,Z2675,(R (R Z4019 u76 76) u109 109)⟩,⟨⟨Z811,(R Z5530 u93 93),Z811,Z811⟩,⟨(R Z1870 u116 116),(R Z7728 u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u121 Z3059 121),(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z4857 u76 76),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R Z6796 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2186 u122 122),Z3517⟩,⟨⟨Z386,(R (R Z5059 u84 84) u93 93),Z386,Z386⟩,⟨Z1385,(R Z6993 u28 28),Z1385,Z1385⟩,(R (R Z2453 u109 109) u127 127),Z3778⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z5258,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1744,(R Z7449 u28 28),Z1744,Z1744⟩,(R u62 Z2789 62),(R Z4131 u84 84)⟩,⟨⟨(R Z888 u26 26),(R Z5575 u93 93),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1937,(R Z7763 u28 28),Z1937,Z1937⟩,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),Z4616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4753 u76 76) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5730 u109 109),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u7 Z1997 7),Z3375⟩,⟨⟨Z287,(R (R Z4913 u84 84) u109 109),Z287,Z287⟩,⟨Z1177,Z6857,Z1177,Z1177⟩,Z2245,Z3609⟩,⟨⟨(R u90 Z472 90),(R (R Z5110 u84 84) u93 93),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u62 Z1510 62),(R Z7128 u28 28),(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2566,Z3863⟩,⟨⟨Z705,(R Z5425 u93 93),Z705,Z705⟩,⟨(R u99 Z1805 99),(R Z7537 u116 116),(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R u57 Z2945 57),Z4247⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4782 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R Z5794 u109 109),Z1023,Z1023⟩,(R u120 Z2062 120),Z3424⟩,⟨⟨(R u71 Z324 71),Z4960,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6892,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2282,Z3690⟩,⟨⟨Z535,(R Z5155 u84 84),Z535,Z535⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z7254 u28 28),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,Z2635,Z3886⟩,⟨⟨(R u71 Z745 71),Z5475,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1837,Z7608,Z1837,Z1837⟩,(R u57 Z3021 57),Z4364⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4824 u76 76) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1101,Z6744,Z1101,Z1101⟩,Z2145,Z3458⟩,⟨⟨(R u7 Z343 7),(R Z5013 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1364 u28 28),Z6928,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u48 Z2403 48),Z3738⟩,⟨⟨Z564,Z5216,Z564,Z564⟩,⟨Z1720,Z7320,Z1720,Z1720⟩,Z2682,(R Z4044 u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z5537 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1894 u53 53),(R Z7738 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R Z3092 u64 64),Z4532⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z4866 u76 76),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R Z6808 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u99 Z2217 99),Z3528⟩,⟨⟨(R u1 Z398 1),(R Z5067 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1390,Z7003,Z1390,Z1390⟩,(R u48 Z2472 48),Z3789⟩,⟨⟨Z657,Z5263,Z657,Z657⟩,⟨Z1753,(R Z7484 u116 116),Z1753,Z1753⟩,(R u63 Z2842 63),(R Z4155 u84 84)⟩,⟨⟨(R u90 Z907 90),(R Z5664 u109 109),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1951,(R Z7792 u116 116),Z1951,Z1951⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4641 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4758 u76 76) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z971,(R Z5753 u109 109),Z971,Z971⟩,(R u71 Z2013 71),Z3382⟩,⟨⟨Z297,Z4922,Z297,Z297⟩,⟨(R (R Z1206 u32 32) u56 56),Z6869,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,(R u48 Z2249 48),Z3633⟩,⟨⟨(R u90 Z486 90),(R Z5132 u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u63 Z1566 63),Z7174,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2582,Z3873⟩,⟨⟨(R u7 Z714 7),Z5448,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z7578 u28 28),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,(R u121 Z2955 121),Z4327⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4803 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u117 Z1053 117),(R Z5823 u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R Z2078 u112 112),Z3434⟩,⟨⟨(R u71 Z331 71),(R Z4968 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 Z1316 90),Z6897,(R u90 Z1316 90),(R u90 Z1316 90)⟩,(R (R Z2294 u76 76) u112 112),Z3707⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z5163 u84 84),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1659,(R Z7288 u116 116),Z1659,Z1659⟩,(R u99 Z2656 99),(R Z3984 u76 76)⟩,⟨⟨(R u71 Z751 71),(R Z5486 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 Z1848 99),Z7634,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4388 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4841 u76 76) u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,Z6760,Z1108,Z1108⟩,(R Z2162 u46 46),Z3489⟩,⟨⟨(R u71 Z363 71),Z5023,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1372,Z6937,Z1372,Z1372⟩,(R u63 (R u48 Z2409 48) 63),Z3758⟩,⟨⟨Z599,(R Z5225 u93 93),Z599,Z599⟩,⟨Z1729,(R Z7354 u28 28),Z1729,Z1729⟩,(R u117 Z2757 117),(R Z4068 u93 93)⟩,⟨⟨(R u65 Z849 65),(R Z5546 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1919 u109 109),(R Z7743 u28 28),(R Z1919 u109 109),(R Z1919 u109 109)⟩,Z3107,Z4568⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4874 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R Z6816 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u99 Z2224 99),Z3546⟩,⟨⟨(R u65 Z422 65),(R Z5090 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z7038,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,Z2507,Z3824⟩,⟨⟨(R Z677 u46 46),Z5272,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1759,Z7497,Z1759,Z1759⟩,(R u120 (R u117 Z2855 117) 120),(R Z4168 u84 84)⟩,⟨⟨Z917,(R Z5681 u109 109),Z917,Z917⟩,⟨Z1957,(R Z7838 u116 116),Z1957,Z1957⟩,Z3333,Z4676⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4734 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z938,(R Z5709 u109 109),Z938,Z938⟩,(R Z1973 u118 118),Z3352⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4892 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),(R Z6840 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u99 Z2233 99),Z3574⟩,⟨⟨(R u65 Z431 65),(R Z5100 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1461,Z7059,Z1461,Z1461⟩,(R u121 Z2542 121),Z3837⟩,⟨⟨Z683,(R Z5287 u109 109),Z683,Z683⟩,⟨Z1764,(R Z7512 u28 28),Z1764,Z1764⟩,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4766 u76 76) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z980,(R Z5763 u109 109),Z980,Z980⟩,(R u99 (R u71 Z2022 71) 99),Z3390⟩,⟨⟨(R u7 Z315 7),(R Z4929 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z6885,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,Z2258,Z3663⟩,⟨⟨Z512,(R (R Z5140 u84 84) u109 109),Z512,Z512⟩,⟨(R u96 Z1585 96),Z7198,(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z3878⟩,⟨⟨(R u7 Z723 7),Z5459,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1830,(R Z7591 u28 28),Z1830,Z1830⟩,(R u121 Z2963 121),(R Z4339 u109 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4814 u76 76) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1079,Z6281,Z1079,Z1079⟩,(R u57 Z2095 57),Z3445⟩,⟨⟨(R u7 Z336 7),(R Z4974 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z6904,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,(R (R Z2319 u46 46) u61 61),Z3718⟩,⟨⟨Z550,(R Z5181 u84 84),Z550,Z550⟩,⟨(R u65 Z1695 65),Z7298,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2669,(R Z4012 u76 76)⟩,⟨⟨(R u96 Z787 96),(R Z5522 u93 93),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1857,(R Z7688 u28 28),Z1857,Z1857⟩,(R u121 Z3047 121),(R Z4403 u93 93)⟩⟩,⟨⟨⟨Z164,(R (R Z4851 u76 76) u109 109),Z164,Z164⟩,⟨(R (R Z1127 u94 94) u118 118),Z6789,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R u110 Z2175 110),Z3505⟩,⟨⟨(R u71 Z368 71),Z5042,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1378,Z6973,Z1378,Z1378⟩,(R (R (R Z2450 u109 109) u112 112) u127 127),Z3764⟩,⟨⟨(R Z646 u93 93),(R Z5233 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1738,(R Z7413 u28 28),Z1738,Z1738⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),Z4103⟩,⟨⟨Z864,(R (R Z5561 u93 93) u109 109),Z864,Z864⟩,⟨Z1930,(R Z7759 u28 28),Z1930,Z1930⟩,(R (R (R Z3123 u116 116) u122 122) u128 128),Z4603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4745 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z958,Z5719,Z958,Z958⟩,(R u7 Z1987 7),Z3359⟩,⟨⟨Z268,(R Z4909 u84 84),Z268,Z268⟩,⟨(R u71 Z1172 71),(R Z6845 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2242,Z3591⟩,⟨⟨(R Z461 u26 26),(R (R Z5106 u84 84) u93 93),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1472 u61 61),Z7073,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u121 (R u117 Z2550 117) 121),Z3860⟩,⟨⟨(R u110 Z693 110),Z5305,(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R u99 Z1799 99),(R Z7523 u28 28),(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u57 Z2936 57),(R Z4224 u109 109)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4775 u76 76),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z989,Z5781,Z989,Z989⟩,(R u48 Z2041 48),Z3417⟩,⟨⟨(R u71 Z320 71),(R Z4952 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1235,Z6889,Z1235,Z1235⟩,Z2270,Z3675⟩,⟨⟨Z518,(R (R Z5149 u84 84) u109 109),Z518,Z518⟩,⟨(R u96 Z1640 96),Z7224,(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2613,Z3882⟩,⟨⟨(R u71 Z739 71),Z5468,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1834,(R (R Z7595 u28 28) u116 116),Z1834,Z1834⟩,(R u62 (R u57 Z2971 57) 62),Z4351⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4818 u76 76) u93 93) u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1090,Z6726,Z1090,Z1090⟩,(R u121 Z2123 121),Z3452⟩,⟨⟨(R u7 Z340 7),Z5000,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,Z6920,Z1341,Z1341⟩,(R u126 (R u110 Z2394 110) 126),Z3733⟩,⟨⟨Z557,Z5211,Z557,Z557⟩,⟨(R u65 Z1703 65),Z7308,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2676,(R (R Z4020 u76 76) u109 109)⟩,⟨⟨(R u1 Z814 1),(R Z5533 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,(R Z7733 u28 28),Z1871,Z1871⟩,(R u121 Z3060 121),(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z4859 u76 76),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u7 Z1135 7),Z6802,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2189,Z3519⟩,⟨⟨Z387,(R Z5062 u84 84),Z387,Z387⟩,⟨Z1386,(R Z6995 u28 28),Z1386,Z1386⟩,(R u48 Z2459 48),Z3780⟩,⟨⟨Z652,Z5259,Z652,Z652⟩,⟨Z1746,(R Z7450 u28 28),Z1746,Z1746⟩,(R u62 Z2790 62),(R Z4132 u84 84)⟩,⟨⟨(R Z890 u26 26),(R Z5579 u93 93),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R Z1946 u46 46),(R (R Z7764 u28 28) u116 116),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u63 Z3231 63),(R Z4627 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4754 u76 76) u84 84) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z967 u67 67) u84 84),Z5738,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u71 Z2007 71),Z3376⟩,⟨⟨Z294,(R Z4915 u84 84),Z294,Z294⟩,⟨Z1182,Z6858,Z1182,Z1182⟩,Z2246,Z3613⟩,⟨⟨(R u90 Z476 90),(R (R Z5113 u84 84) u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u62 Z1520 62),Z7158,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2576,Z3864⟩,⟨⟨(R u7 Z707 7),(R Z5429 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u99 Z1808 99),(R Z7562 u116 116),(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R u57 Z2946 57),Z4248⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4799 u76 76) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1046 u53 53),Z5802,(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R u120 Z2068 120),Z3425⟩,⟨⟨(R u71 Z325 71),Z4961,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6893,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R (R Z2290 u76 76) u112 112),Z3691⟩,⟨⟨Z538,(R (R Z5157 u84 84) u109 109),Z538,Z538⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R Z7255 u28 28) u116 116),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,(R Z2637 u35 35),Z3898⟩,⟨⟨(R u71 Z746 71),Z5479,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1838,Z7623,Z1838,Z1838⟩,(R u57 Z3022 57),(R Z4376 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4838 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1102,Z6748,Z1102,Z1102⟩,Z2151,Z3469⟩,⟨⟨(R u7 Z344 7),Z5015,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1365 u28 28),Z6933,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u63 (R u48 Z2404 48) 63),Z3739⟩,⟨⟨(R Z569 u28 28),Z5220,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1723,(R Z7322 u28 28),Z1723,Z1723⟩,Z2686,(R Z4052 u84 84)⟩,⟨⟨(R u65 Z843 65),(R Z5540 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1895 u53 53),(R (R Z7739 u28 28) u116 116),(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R (R Z3093 u28 28) u64 64),Z4535⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4868 u76 76) u109 109),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),Z6810,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u99 Z2220 99),Z3531⟩,⟨⟨(R u65 Z415 65),(R Z5068 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1391,(R Z7007 u116 116),Z1391,Z1391⟩,(R (R u48 (R Z2475 u46 46) 48) u64 64),Z3799⟩,⟨⟨Z663,Z5266,Z663,Z663⟩,⟨Z1754,Z7489,Z1754,Z1754⟩,(R (R Z2848 u53 53) u56 56),(R (R Z4159 u84 84) u109 109)⟩,⟨⟨(R u90 Z908 90),Z5670,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u110 Z1952 110),Z7808,(R u110 Z1952 110),(R u110 Z1952 110)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4643 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4759 u76 76) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z973,Z5755,Z973,Z973⟩,(R u99 (R u71 Z2016 71) 99),Z3384⟩,⟨⟨Z298,(R Z4923 u93 93),Z298,Z298⟩,⟨(R (R Z1207 u32 32) u56 56),Z6874,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,Z2252,Z3635⟩,⟨⟨(R Z488 u76 76),(R Z5133 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u63 Z1571 63),(R Z7178 u28 28),(R u63 Z1571 63),(R u63 Z1571 63)⟩,Z2584,Z3874⟩,⟨⟨(R u7 Z716 7),Z5452,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z7584,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,(R u121 Z2956 121),Z4328⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4804 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u117 Z1056 117),(R Z5826 u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2083,Z3437⟩,⟨⟨(R u71 Z332 71),(R Z4969 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 Z1317 90),Z6898,(R u90 Z1317 90),(R u90 Z1317 90)⟩,Z2308,Z3708⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z5166 u84 84) u109 109),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R u1 Z1666 1),Z7294,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u99 Z2658 99),(R Z3991 u76 76)⟩,⟨⟨Z754,Z5494,Z754,Z754⟩,⟨(R u99 Z1849 99),Z7639,(R u99 Z1849 99),(R u99 Z1849 99)⟩,(R u57 Z3032 57),(R (R Z4391 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4844 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,Z6761,Z1114,Z1114⟩,Z2166,Z3498⟩,⟨⟨(R u71 Z364 71),Z5027,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1373,Z6942,Z1373,Z1373⟩,(R u63 (R u48 Z2411 48) 63),Z3759⟩,⟨⟨Z609,(R Z5226 u93 93),Z609,Z609⟩,⟨Z1732,(R Z7357 u28 28),Z1732,Z1732⟩,(R u117 Z2758 117),Z4084⟩,⟨⟨(R u65 Z851 65),(R Z5549 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,(R Z7744 u28 28),Z1924,Z1924⟩,(R (R (R Z3118 u116 116) u122 122) u128 128),Z4571⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4877 u76 76) u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),(R Z6829 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u99 Z2226 99),Z3547⟩,⟨⟨(R u65 Z424 65),(R Z5093 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 Z1424 90),Z7049,(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u57 Z2509 57),Z3825⟩,⟨⟨(R Z678 u46 46),Z5275,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1760,(R Z7499 u116 116),Z1760,Z1760⟩,(R u120 Z2858 120),(R Z4172 u84 84)⟩,⟨⟨Z919,(R Z5685 u109 109),Z919,Z919⟩,⟨(R u110 Z1959 110),(R Z7844 u116 116),(R u110 Z1959 110),(R u110 Z1959 110)⟩,Z3337,Z4688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4737 u76 76) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z940,Z5711,Z940,Z940⟩,Z1977,Z3353⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4896 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),(R Z6842 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2234,Z3575⟩,⟨⟨Z436,(R (R Z5103 u84 84) u93 93),Z436,Z436⟩,⟨(R Z1469 u61 61),Z7064,(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R u121 (R u117 Z2544 117) 121),Z3854⟩,⟨⟨(R u110 Z687 110),(R Z5290 u109 109),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R u99 Z1793 99),Z7518,(R u99 Z1793 99),(R u99 Z1793 99)⟩,(R (R u120 (R Z2929 u116 116) 120) u128 128),Z4212⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4770 u76 76) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,(R Z5766 u109 109),Z982,Z982⟩,(R u71 Z2023 71),Z3412⟩,⟨⟨(R u7 Z316 7),Z4931,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u96 Z1222 96),Z6886,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u48 Z2259 48),Z3665⟩,⟨⟨Z514,(R Z5142 u84 84),Z514,Z514⟩,⟨(R (R Z1605 u93 93) u127 127),Z7199,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R (R Z2610 u116 116) u122 122),Z3879⟩,⟨⟨(R u7 Z725 7),Z5462,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1831,(R Z7592 u28 28),Z1831,Z1831⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4340 u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4815 u76 76) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1082,Z6713,Z1082,Z1082⟩,(R u121 Z2112 121),Z3446⟩,⟨⟨(R u7 Z337 7),(R Z4977 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R u90 Z1338 90) u122 122),Z6911,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,(R (R Z2320 u46 46) u61 61),Z3719⟩,⟨⟨Z551,(R Z5185 u84 84),Z551,Z551⟩,⟨(R u99 (R u65 Z1698 65) 99),Z7303,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,Z2670,(R Z4015 u76 76)⟩,⟨⟨(R u96 Z798 96),(R (R Z5524 u93 93) u109 109),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1859,(R Z7694 u28 28),Z1859,Z1859⟩,(R u121 Z3048 121),(R Z4404 u93 93)⟩⟩,⟨⟨⟨Z165,(R Z4853 u76 76),Z165,Z165⟩,⟨(R (R Z1128 u94 94) u118 118),Z6793,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2177,Z3506⟩,⟨⟨(R u71 Z369 71),Z5045,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1379,Z6978,Z1379,Z1379⟩,(R (R (R Z2451 u109 109) u112 112) u127 127),Z3775⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z5247,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1740,Z7425,Z1740,Z1740⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z4115⟩,⟨⟨Z877,(R (R Z5564 u93 93) u109 109),Z877,Z877⟩,⟨Z1931,(R Z7760 u28 28),Z1931,Z1931⟩,(R u62 Z3188 62),Z4613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4749 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z961,(R Z5726 u109 109),Z961,Z961⟩,(R u7 Z1992 7),Z3372⟩,⟨⟨Z269,(R Z4910 u84 84),Z269,Z269⟩,⟨(R u71 Z1174 71),(R (R Z6846 u28 28) u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u48 Z2243 48),Z3595⟩,⟨⟨Z462,(R (R (R Z5107 u84 84) u93 93) u109 109),Z462,Z462⟩,⟨(R Z1473 u61 61),Z7078,(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R u121 (R u117 Z2551 117) 121),Z3861⟩,⟨⟨(R u110 Z696 110),(R Z5419 u93 93),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R u99 Z1802 99),(R Z7527 u28 28),(R u99 Z1802 99),(R u99 Z1802 99)⟩,(R u57 Z2940 57),Z4232⟩⟩,⟨⟨⟨Z35,(R (R Z4776 u76 76) u109 109),Z35,Z35⟩,⟨(R Z992 u28 28),(R Z5790 u109 109),(R Z992 u28 28),(R Z992 u28 28)⟩,(R Z2053 u56 56),Z3420⟩,⟨⟨(R u71 Z321 71),Z4955,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1248 57),Z6890,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2271,Z3677⟩,⟨⟨Z519,(R Z5151 u84 84),Z519,Z519⟩,⟨(R u96 Z1649 96),(R Z7248 u28 28),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2620,Z3883⟩,⟨⟨(R u71 Z740 71),Z5471,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1835,(R Z7596 u28 28),Z1835,Z1835⟩,(R u63 (R u57 Z3019 57) 63),Z4361⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4820 u76 76) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1097,Z6731,Z1097,Z1097⟩,(R u121 Z2125 121),Z3454⟩,⟨⟨(R u7 Z341 7),Z5007,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,(R Z6922 u28 28),Z1358,Z1358⟩,(R (R u110 (R Z2396 u109 109) 110) u112 112),Z3735⟩,⟨⟨Z559,Z5212,Z559,Z559⟩,⟨(R u65 Z1704 65),Z7311,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2680,(R Z4031 u76 76)⟩,⟨⟨(R u1 Z817 1),(R (R Z5534 u93 93) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1873,(R Z7735 u28 28),Z1873,Z1873⟩,(R Z3069 u127 127),Z4473⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4862 u76 76),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1137 7),(R Z6804 u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2196,Z3524⟩,⟨⟨(R u1 Z389 1),(R Z5063 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1388,(R Z6996 u28 28),Z1388,Z1388⟩,(R u48 Z2461 48),Z3782⟩,⟨⟨Z653,(R Z5260 u109 109),Z653,Z653⟩,⟨Z1750,(R (R Z7451 u28 28) u116 116),Z1750,Z1750⟩,(R u62 Z2792 62),(R (R Z4135 u84 84) u93 93)⟩,⟨⟨(R u90 Z895 90),(R Z5655 u109 109),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1948 u46 46),(R (R Z7766 u28 28) u116 116),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4628 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4756 u76 76) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z968 u67 67) u84 84),Z5741,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R u99 (R u71 Z2010 71) 99),Z3378⟩,⟨⟨Z295,(R Z4916 u84 84),Z295,Z295⟩,⟨(R Z1203 u32 32),Z6859,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u48 Z2247 48),Z3620⟩,⟨⟨(R u90 Z483 90),(R Z5127 u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1553,(R Z7168 u116 116),Z1553,Z1553⟩,Z2579,Z3866⟩,⟨⟨(R u7 Z710 7),Z5444,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z7568 u28 28),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,(R u57 Z2947 57),(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4801 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1048 u53 53),Z5805,(R Z1048 u53 53),(R Z1048 u53 53)⟩,(R u120 Z2072 120),Z3427⟩,⟨⟨(R u71 Z326 71),Z4964,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),Z6895,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2291 u76 76) u112 112),Z3694⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z5159 u84 84),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z7256 u28 28),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,(R u99 Z2651 99),(R Z3976 u76 76)⟩,⟨⟨(R u71 Z748 71),(R Z5482 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 Z1845 99),(R Z7628 u116 116),(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u63 (R u57 Z3029 57) 63),(R Z4380 u93 93)⟩⟩,⟨⟨⟨Z87,(R Z4839 u76 76),Z87,Z87⟩,⟨Z1103,Z6749,Z1103,Z1103⟩,(R Z2157 u46 46),Z3471⟩,⟨⟨(R u71 Z361 71),Z5019,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1369,Z6934,Z1369,Z1369⟩,(R u48 Z2405 48),Z3741⟩,⟨⟨(R Z571 u28 28),(R Z5223 u93 93),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1724,Z7334,Z1724,Z1724⟩,(R Z2689 u56 56),Z4056⟩,⟨⟨(R u65 Z845 65),(R Z5542 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1897 u53 53),(R Z7740 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R (R Z3094 u28 28) u64 64),Z4548⟩⟩,⟨⟨⟨Z194,(R Z4870 u76 76),Z194,Z194⟩,⟨(R u7 Z1145 7),Z6813,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2222,Z3533⟩,⟨⟨(R u65 Z418 65),(R Z5071 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1392,(R Z7032 u116 116),Z1392,Z1392⟩,(R (R u48 (R Z2477 u46 46) 48) u64 64),Z3800⟩,⟨⟨(R Z675 u46 46),(R Z5269 u109 109),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1755,Z7490,Z1755,Z1755⟩,(R u120 (R u117 Z2852 117) 120),(R (R Z4160 u84 84) u109 109)⟩,⟨⟨(R u90 Z910 90),(R Z5672 u109 109),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1954,(R Z7810 u116 116),Z1954,Z1954⟩,Z3321,(R Z4644 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4760 u76 76) u84 84) u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z974,Z5756,Z974,Z974⟩,(R u71 Z2018 71),Z3385⟩,⟨⟨(R u7 Z306 7),Z4926,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z6876 u116 116),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,(R u48 Z2253 48),Z3637⟩,⟨⟨Z493,(R Z5136 u84 84),Z493,Z493⟩,⟨(R u63 Z1572 63),Z7179,(R u63 Z1572 63),(R u63 Z1572 63)⟩,Z2585,Z3875⟩,⟨⟨(R u7 Z719 7),Z5454,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z7586 u116 116),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R u121 Z2957 121),Z4331⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4805 u76 76) u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1070 u93 93),(R Z5830 u109 109),(R Z1070 u93 93),(R Z1070 u93 93)⟩,(R u57 Z2086 57),Z3439⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4970 u93 93),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u90 Z1322 90),(R Z6899 u116 116),(R u90 Z1322 90),(R u90 Z1322 90)⟩,Z2310,Z3710⟩,⟨⟨(R Z545 u67 67),(R (R Z5167 u84 84) u109 109),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z7295,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R u99 Z2659 99),(R Z3992 u76 76)⟩,⟨⟨Z758,Z5497,Z758,Z758⟩,⟨(R u99 Z1851 99),(R Z7649 u28 28),(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u57 Z3033 57),(R (R Z4392 u93 93) u109 109)⟩⟩,⟨⟨⟨Z141,(R Z4847 u76 76),Z141,Z141⟩,⟨(R Z1123 u94 94),Z6765,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u110 Z2167 110),Z3500⟩,⟨⟨(R u71 Z365 71),(R Z5030 u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1375,Z6955,Z1375,Z1375⟩,(R u63 Z2413 63),Z3760⟩,⟨⟨Z620,(R (R Z5227 u93 93) u109 109),Z620,Z620⟩,⟨Z1734,(R Z7359 u28 28),Z1734,Z1734⟩,(R u117 Z2761 117),Z4088⟩,⟨⟨(R u65 Z853 65),(R Z5553 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1925,(R Z7745 u28 28),Z1925,Z1925⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),Z4583⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4878 u76 76) u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),Z6835,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2228,Z3548⟩,⟨⟨(R u65 Z427 65),(R (R Z5094 u84 84) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1427 96),Z7055,(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u121 Z2535 121),Z3830⟩,⟨⟨Z679,Z5279,Z679,Z679⟩,⟨Z1761,Z7503,Z1761,Z1761⟩,(R u120 Z2914 120),(R Z4184 u84 84)⟩,⟨⟨Z924,Z5693,Z924,Z924⟩,⟨(R u110 Z1961 110),(R Z7849 u116 116),(R u110 Z1961 110),(R u110 Z1961 110)⟩,Z3339,Z4703⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25940 ok25940)
